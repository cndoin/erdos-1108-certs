"""Compile the pinned source closure of the two external height inequalities."""
from argparse import ArgumentParser
from collections import defaultdict
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
from subprocess import check_output, run
import json
import os
import re

PIN = "0364b3e06d1c3b91010358658966a9ae79491f15"
LEAN = "5045d0056413266e57c625dcd7c365b10e377c52"
TARGETS = {
    "OAI.NumberTheory.Vojta.Main": "OAI.NumberTheory.Vojta.truncated_height_inequality",
    "OAI.NumberTheory.Vojta.Unbounded.SharpHigherAbc":
        "OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc",
}
IMPORT = re.compile(r"^(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.]+)", re.M)
AXIOMS = re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]")


def output(cwd, *cmd):
    return check_output(cmd, cwd=cwd, text=True, encoding="utf8").strip()


def check_repo(path, pin):
    if output(path, "git", "rev-parse", "HEAD") != pin:
        raise ValueError(f"expected {pin} at {path}")
    if output(path, "git", "status", "--porcelain"):
        raise ValueError(f"expected clean sources at {path}")


def manifest(path):
    data = json.loads((path / "lake-manifest.json").read_text(encoding="utf8"))
    return {p["name"]: p.get("rev") for p in data["packages"]}


def validate(repo, mathlib, lean):
    check_repo(repo, PIN)
    pins = manifest(repo / "lean")
    check_repo(mathlib, pins["mathlib"])
    paths = [mathlib]
    for name, rev in manifest(mathlib).items():
        if not rev or pins[name] != rev:
            raise ValueError(f"manifest mismatch for {name}")
        path = mathlib / ".lake/packages" / name
        check_repo(path, rev)
        paths.append(path)
    version = output(repo, str(lean), "--version")
    print(version, flush=True)
    if "version 4.34.1," not in version or LEAN not in version:
        raise ValueError("wrong Lean version")
    return [str(path / ".lake/build/lib/lean") for path in paths]


def rel(key):
    return Path(*key.split("."))


def graph(src):
    deps = {}

    def visit(key):
        if key in deps:
            return
        text = (src / rel(key).with_suffix(".lean")).read_text(encoding="utf8")
        imports = set(IMPORT.findall(text))
        if any(m.split(".")[0] not in {"OAI", "Mathlib", "Lean"} for m in imports):
            raise ValueError(f"unexpected external import in {key}")
        deps[key] = {m for m in imports if m.startswith("OAI.")}
        for child in sorted(deps[key]):
            visit(child)

    for target in TARGETS:
        visit(target)
    print(f"{len(deps)} OAI modules at {PIN}", flush=True)
    paths = Path(__file__).with_name("height-paths.txt").read_text(encoding="utf8").splitlines()
    listed = {f"/lean/{rel(k).as_posix()}.lean" for k in deps}
    listed.update({"/lean/lakefile.lean", "/lean/lean-toolchain", "/lean/lake-manifest.json"})
    if len(deps) != 1507 or sorted(paths) != sorted(listed):
        raise ValueError("unexpected dependency closure")
    return deps


def audit(report):
    entries = AXIOMS.findall(report)
    if len(entries) != len(TARGETS) or {k for k, _ in entries} != set(TARGETS.values()):
        raise ValueError(report)
    for key, data in entries:
        if {x.strip() for x in data.split(",")} != {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError(f"unexpected axioms for {key}: {data}")
    print(report.strip())


def artifacts_ready(path):
    """All module outputs of the pinned Lean version, including IR signatures."""
    for suffix in (".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig"):
        try:
            with path.with_suffix(suffix).open("rb") as stream:
                if stream.read(6) != b"olean\x02":
                    return False
        except FileNotFoundError:
            return False
    return True


def build(src, out, lean, paths, deps, jobs, resume):
    lib, logs = out / "lib", out / "logs"
    signature = json.dumps([PIN, LEAN, str(src), str(lean), paths])
    marker = out / "replay.json"
    if resume:
        if marker.read_text(encoding="utf8") != signature:
            raise ValueError("mismatched working directory")
    else:
        out.mkdir(parents=True)
        lib.mkdir()
        logs.mkdir()
        marker.write_text(signature, encoding="utf8")
    report_path = out / "height-axioms.txt"
    report_path.unlink(missing_ok=True)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(lib)] + paths),
               LEAN_NUM_THREADS="2")

    def compile_one(key):
        path = rel(key).with_suffix(".lean")
        dest = lib / path.with_suffix(".olean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        token = logs / f"{key}.ok"
        digest = sha256((src / path).read_bytes()).hexdigest()
        if resume and token.exists() and token.read_text() == digest and artifacts_ready(dest):
            return
        token.unlink(missing_ok=True)
        process = run([str(lean), "-s65536", "-j2", "-DautoImplicit=false",
                       "-o", str(dest), str(path)], cwd=src, env=env, capture_output=True)
        log = (process.stdout + process.stderr).decode("utf8", errors="replace")
        (logs / f"{key}.txt").write_text(log, encoding="utf8")
        if process.returncode or "sorryAx" in log or not artifacts_ready(dest):
            raise ValueError(f"{key} failed ({process.returncode})\n{log[-3000:]}")
        token.write_text(digest)

    parents = defaultdict(set)
    for key, children in deps.items():
        for child in children:
            parents[child].add(key)

    @lru_cache(None)
    def depth(key):
        return 1 + max((depth(k) for k in parents[key]), default=0)

    pending, active, done = set(deps), {}, set()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while pending or active:
            ready = sorted((k for k in pending if deps[k] <= done),
                           key=lambda k: (-depth(k), k))
            for key in ready[:jobs-len(active)]:
                pending.remove(key)
                active[pool.submit(compile_one, key)] = key
            if not active:
                raise ValueError("cycle in import graph")
            for task in wait(active, return_when=FIRST_COMPLETED)[0]:
                key = active.pop(task)
                task.result()
                done.add(key)
                print(f"{len(done)}/{len(deps)} {key}", flush=True)
    test = out / "HeightCheck.lean"
    test.write_text("".join(f"import {k}\n" for k in TARGETS) +
                    "".join(f"#print axioms {k}\n" for k in TARGETS.values()), encoding="utf8")
    result = run([str(lean), "-s65536", "-j2", test.name], cwd=out, env=env,
                 capture_output=True, text=True, encoding="utf8")
    report = result.stdout + result.stderr
    (out / "height-check.log").write_text(report, encoding="utf8")
    if result.returncode:
        raise ValueError(f"height check failed ({result.returncode})\n{report[-3000:]}")
    audit(report)
    report_path.write_text(report, encoding="utf8")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path, help="openai/math checkout")
    parser.add_argument("mathlib", type=Path, help="matching Mathlib with cache")
    parser.add_argument("output", type=Path, help="new directory outside the checkouts")
    parser.add_argument("--lean", type=Path, required=True, help="path to Lean binary")
    parser.add_argument("-j", "--jobs", type=int, default=3)
    parser.add_argument("--plan", action="store_true")
    parser.add_argument("--resume", action="store_true", help="reuse your own interrupted build")
    args = parser.parse_args()
    repo, mathlib, out, lean = (p.resolve() for p in
                               (args.repo, args.mathlib, args.output, args.lean))
    if args.jobs < 1 or any(p == out or p in out.parents for p in (repo, mathlib)):
        parser.error("use a positive job count and an output directory outside the sources")
    paths = validate(repo, mathlib, lean)
    deps = graph(repo / "lean")
    if not args.plan:
        build(repo / "lean", out, lean, paths, deps, args.jobs, args.resume)


if __name__ == "__main__":
    main()
