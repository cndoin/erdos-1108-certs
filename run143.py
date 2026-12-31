"""Local checks and opt-in replays of the fixed d=143 certificates. See LOCAL-143.zh-CN.md."""
import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import traceback
from contextlib import contextmanager
from datetime import datetime, timezone

ROOT = Path(__file__).resolve().parent
EXP = ROOT / "experiments"
OUT = ROOT / "repro" / "min14-143"
MODES = {
    "check": "Verify archives and export the original 50 cases (default)",
    "audit": "Also run the independent controls and joint-gap checks",
    "raw": "Compare supplied long.csv, six x files and six test files",
    "smoke": "Build the two programs and run the small controls only",
    "replay27": "Replay the original --long calculation through 27H",
    "replay30": "Replay six progressions with the archived 27H prefix",
    "replay": "Replay --long and all six progressions",
}
CPP = ("smoke", "replay27", "replay30", "replay")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def save_json(path, info):
    temp = path.with_suffix(".tmp")
    temp.write_text(json.dumps(info, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    temp.replace(path)


def export_cases(run):
    with (EXP / "min14_square4731_orders.csv").open(encoding="ascii", newline="") as f:
        rows = list(csv.DictReader(f))
    cases = [r for r in rows if r["original_50"] == "1"]
    with (EXP / "min14_cube6500_lists.csv").open(encoding="ascii", newline="") as f:
        original = {r["exponents"].replace(" ", ""): r for r in csv.DictReader(f)}
    require(len(original) == len(cases) and
            set(original) == {r["exponents"] for r in cases}, "Mismatch with the original 50 lists")
    live = [r for r in rows if r["decision"] == "open"]
    canonical = [r for r in cases if r["decision"] == "open"]
    totals = {
        "original_lists": len(cases),
        "canonical_open": len(canonical),
        "canonical_orders": sum(len(r["remaining_orders"].split()) for r in canonical),
        "all_open": len(live),
        "all_orders": sum(len(r["remaining_orders"].split()) for r in live),
    }
    require(tuple(totals.values()) == (50, 24, 144, 46, 285), "Unexpected d=143 totals")
    # Keep long digit strings as labels in Excel. Omit the conditional columns here.
    with (run / "canonical50.csv").open("x", encoding="utf-8-sig", newline="") as f:
        writer = csv.writer(f)
        writer.writerow(["指数结构", "全局状态", "判定依据", "未排除排列数", "按素数递增的未排除排列"])
        new_exclusions = {"222333": "weight15", "23334": "weight15", "3334": "cube_and_prime"}
        new_exclusions.update(dict.fromkeys(("23333", "2336", "239"), "four_cube_factors"))
        for r in cases:
            orders = r["remaining_orders"].split()
            old = original[r["exponents"]]
            require(r["decision"] == new_exclusions.get(r["exponents"], old["decision"]),
                    "Unexpected change of decision")
            label = "(" + old["exponents"].replace(" ", ",") + ")"
            writer.writerow([label, "未排除" if r["decision"] == "open" else "已排除",
                             r["decision"], len(orders), " / ".join(orders)])
    return totals


@contextmanager
def exclusive(directory):
    """An interrupted process cannot leave a stale lock blocking the next run."""
    import fcntl
    with (directory / "replay.lock").open("a+b") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError as exc:
            raise RuntimeError("A C++ run is already active in this checkout.") from exc
        yield lock.fileno()


def stream(command, partial, expected, lock_fd, log, say):
    """Save each line immediately. Require exact bytes AND a successful process exit."""
    lines = expected.splitlines(keepends=True)
    with partial.open("xb") as dst, subprocess.Popen(
            command, cwd=EXP, stdout=subprocess.PIPE, stderr=log, pass_fds=(lock_fd,)) as child:
        try:
            count = 0
            for line in child.stdout:
                dst.write(line)
                dst.flush()
                os.fsync(dst.fileno())
                require(count < len(lines) and lines[count] == line,
                        f"{partial.name} mismatch at line {count + 1}")
                if count:
                    keys = line.split(b",")[:-2]
                    label = ",".join(k.decode("ascii") for k in keys)
                    if partial.name == "long.csv.partial" and int(label) >= 2**44:
                        label = f"{int(label) // 2**44}H"
                    say(f"  {partial.name}  {count}/{len(lines)-1} matched  {label}")
                count += 1
            require(child.wait() == 0, f"{partial.name} exit {child.returncode}")
            require(count == len(lines), f"Truncated output in {partial.name}")
        except BaseException:
            if child.poll() is None:
                child.terminate()
            raise


def cached_stage(name, command, expected, cache, run, fd, log, say):
    # Publish data and success record together only after the program exits.
    target = cache / name
    record = {"name": name, "sources": cache.name, "sha256": digest(expected), "exit": 0}
    if target.exists():
        require((target / "data").read_bytes() == expected and
                json.loads((target / "done.json").read_text(encoding="utf-8")) == record,
                f"Cache mismatch. Preserve and inspect {target} before rerunning.")
        action = "reused"
    else:
        say(f"START {name}")
        partial = run / (name + ".partial")
        stream(command, partial, expected, fd, log, say)
        staging = run / (name + ".stage")
        staging.mkdir()
        partial.rename(staging / "data")
        save_json(staging / "done.json", record)
        staging.rename(target)
        action = "computed"
    shutil.copyfile(target / "data", run / name)
    require((run / name).read_bytes() == expected, f"Copy mismatch in {name}")
    say(f"{action.upper()} {name}")
    return action


def native(mode, run, fd, log, say, info):
    import min14_six143 as six
    compiler = shutil.which("g++")
    require(compiler, "Missing g++. See LOCAL-143.zh-CN.md for build-essential and libgmp-dev.")
    sources = ["min14_factorial143.cpp", "min14_six143.cpp"]
    key = digest(b"\0".join((EXP / s).read_bytes() for s in sources))
    cache = OUT / "completed" / key
    cache.mkdir(parents=True, exist_ok=True)
    info["cpp_sources_sha256"] = key
    stages = info["large_stages"]
    with tempfile.TemporaryDirectory(dir=run) as temp:
        fac, sixbin = Path(temp) / "fac", Path(temp) / "six"
        for src, binary in zip(sources, (fac, sixbin)):
            say(f"BUILD {src}")
            subprocess.run([compiler, "-std=c++17", "-O3", "-march=native", src,
                            "-lgmpxx", "-lgmp", "-o", binary], cwd=EXP, check=True,
                           stdout=log, stderr=subprocess.STDOUT)
        say("TEST factorial and all six small progressions")
        control = run / "test-factorial.csv"
        with control.open("xb") as dst:
            subprocess.run([fac, "--test"], stdout=dst, stderr=log, check=True)
        six.verify_rows(control, six.SMALL[:-1] + tuple(j * 512**2 for j in (2, 3, 4)))
        archived = six.PROGRESS.read_bytes().splitlines(keepends=True)
        pieces = []
        for t, steps, s in six.PLAN:
            suffix = f"{t}.{s}"
            command = [sixbin, str(t), str(steps), str(s)]
            small = run / ("test" + suffix)
            with small.open("xb") as dst:
                subprocess.run(command + ["--test"], stdout=dst, stderr=log, check=True)
            controls = six.part(six.records(small), t, steps, s, small=True)
            prefix = f"{t},{s},".encode()
            lines = [r for r in archived[1:] if r.startswith(prefix)]
            require(len(lines) == steps + 3 and int(lines[0].split(b",")[3]) == controls[2**16],
                    f"Bad controls for {suffix}")
            pieces.append(("x" + suffix, command, archived[0] + b"".join(lines)))
        say("PASS C++ controls")
        long_path = None
        if mode in ("replay27", "replay"):
            name = "long.csv"
            stages[name] = cached_stage(name, [fac, "--long"], six.ARCHIVE.read_bytes(),
                                        cache, run, fd, log, say)
            long_path = run / name
            six.original(long_path)
        if mode in ("replay30", "replay"):
            for name, command, data in pieces:
                stages[name] = cached_stage(name, command, data, cache, run, fd, log, say)
            six.check(long_path, run)
            say("PASS 30H reconstruction" + (" using archived 27H" if long_path is None else ""))


def execute(args, run, log, info):
    def say(message):
        print(datetime.now(timezone.utc).isoformat(timespec="seconds"), message, file=log, flush=True)
        print(message, flush=True)

    def check_script(name, *paths):
        say("CHECK " + name)
        subprocess.run([sys.executable, "-B", "-X", "utf8", "-S", "-O", name, *paths],
                       cwd=EXP, stdout=log, stderr=subprocess.STDOUT, check=True)

    say("MODE " + args.mode + " | " + MODES[args.mode])
    if args.mode == "raw":
        check_script("min14_six143.py", args.input / "long.csv", args.input)
    else:
        check_script("min14_six143.py")
    check_script("min14_six143_orders.py")
    check_script("min14_exact143.py")
    check_script("min14_fourcube143.py")
    check_script("min14_odd143.py")
    check_script("min14_square4731.py")
    if args.mode == "audit":
        for script in ("min14_square4731_tests.py", "min14_odd143_tests.py",
                       "min14_fourcube143_tests.py",
                       "min14_weight143_tests.py", "min14_d142.py", "min14_six143_tests.py",
                       "min14_jointgap143.py", "min14_jointgap143_tests.py"):
            check_script(script)
    if args.mode in CPP:
        require(sys.platform.startswith("linux"), "Use 64-bit Linux or WSL2 for the GMP programs.")
        with exclusive(OUT) as fd:
            native(args.mode, run, fd, log, say, info)
    info["counts"] = export_cases(run)
    stages = ("six", "cubetail", "wheel", "ratio", "peak", "weight", "exact", "fourcube", "odd")
    info["archives_sha256"] = {f.name: digest(f.read_bytes()) for stage in stages
                               for f in sorted(EXP.glob(f"min14_{stage}143*.csv"))}
    info["archives_sha256"].update({f.name: digest(f.read_bytes())
                                     for f in EXP.glob("min14_square4731*.csv")})
    say("PASS " + args.mode + " | d=143 OPEN | 24/50 canonical lists, 144 orders | 46 lists, 285 orders overall")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter,
                                     epilog="\n".join(f"{k:10} {v}" for k,v in MODES.items()))
    parser.add_argument("mode", nargs="?", default="check", choices=MODES)
    parser.add_argument("--input", type=Path, help="raw mode only, directory with all 13 files")
    args = parser.parse_args()
    if sys.version_info < (3, 11) or sys.maxsize <= 2**32:
        parser.error("Use 64-bit Python 3.11 or newer.")
    if (args.mode == "raw") != (args.input is not None):
        parser.error("Only raw mode takes and requires --input DIR.")
    if args.input is not None:
        args.input = args.input.resolve()
    OUT.mkdir(parents=True, exist_ok=True)
    start = datetime.now(timezone.utc)
    run = Path(tempfile.mkdtemp(prefix=start.strftime("%Y%m%dT%H%M%SZ-") + args.mode + "-", dir=OUT))
    print("Output:", run, flush=True)
    info = {"mode": args.mode, "started_utc": start.isoformat(), "python": sys.version.split()[0],
            "status": "running", "d143": "open", "large_stages": {}}
    info["launcher_sha256"] = digest(Path(__file__).read_bytes())
    if (ROOT / ".git").exists() and shutil.which("git"):
        result = subprocess.run(["git", "rev-parse", "--verify", "HEAD"], cwd=ROOT,
                                capture_output=True, check=False)
        if result.returncode == 0:
            info["checkout_head"] = result.stdout.decode("ascii").strip()
    save_json(run / "summary.json", info)
    with (run / "run.log").open("x", encoding="utf-8") as log:
        try:
            execute(args, run, log, info)
            info["status"] = "passed"
        except (Exception, KeyboardInterrupt) as exc:
            traceback.print_exc(file=log)
            info["status"] = "interrupted" if isinstance(exc, KeyboardInterrupt) else "failed"
            print("STOP:", info["status"], str(exc), "\nLog:", run / "run.log", file=sys.stderr)
            return 130 if isinstance(exc, KeyboardInterrupt) else 1
        finally:
            info["finished_utc"] = datetime.now(timezone.utc).isoformat()
            save_json(run / "summary.json", info)
    return 0


if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(EXP))
    sys.exit(main())
