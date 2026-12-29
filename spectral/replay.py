"""Rebuild the pinned upstream proof and the Erdős 1108 spectral extension.

No pre-built Brocard, OAI or shift modules are used. The only external
object files on LEAN_PATH are the packages in the pinned Lake manifest.
Run with --plan to validate the graph and generate the finite data only.
"""
from argparse import ArgumentParser
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from functools import lru_cache
from pathlib import Path
from subprocess import check_output, run
import json
import os
import re

from generate import SHIFTS, generate

HERE = Path(__file__).resolve().parent
PIN = "064826230832ae3fdbad50cc0b242df1a528839b"
IMPORT = re.compile(r"^(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.]+)", re.M)
AXIOMS = re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def output(cwd, *args):
    return check_output(args, cwd=cwd, text=True, encoding="utf8").strip()


def validate(src, packages):
    if output(src, "git", "rev-parse", "HEAD") != PIN:
        raise ValueError(f"expected upstream revision {PIN}")
    if output(src, "git", "status", "--porcelain"):
        raise ValueError("use a clean upstream checkout")
    manifest = json.loads((src / "lake-manifest.json").read_text(encoding="utf8"))
    paths = []
    for dep in manifest["packages"]:
        folder = packages / dep["name"]
        if output(folder, "git", "rev-parse", "HEAD") != dep["rev"]:
            raise ValueError(f"wrong dependency revision for {folder}")
        paths.append(str(folder / ".lake/build/lib/lean"))
    exe = Path(output(src, "lean", "--print-prefix")) / "bin" / (
        "lean.exe" if os.name == "nt" else "lean")
    version = output(src, str(exe), "--version")
    if "version 4.36.0," not in version:
        raise ValueError(version)
    print(version, flush=True)
    return exe, paths


def graph(src, generated):
    files = {}
    for path in src.glob("*.lean"):
        files[path.stem] = src, path
    for sub in ("OAI", "BrocardKernel"):
        for path in (src / sub).rglob("*.lean"):
            key = ".".join(path.relative_to(src).with_suffix("").parts)
            files[key] = src, path
    upstream = set(files)
    for root in (HERE, generated):
        for path in root.glob("*.lean"):
            if path.stem in files:
                raise ValueError(f"duplicate module {path.stem}")
            files[path.stem] = root, path
    deps = {}

    def visit(key):
        if key in deps:
            return
        text = files[key][1].read_text(encoding="utf8")
        deps[key] = set(IMPORT.findall(text)) & files.keys()
        for child in deps[key]:
            visit(child)

    visit("Results")
    if upstream - deps.keys() != {"Challenge"} or "Challenge" in deps:
        raise ValueError("unexpected upstream graph")
    if files.keys() - deps.keys() != {"Challenge"}:
        raise ValueError("incomplete local proof graph")
    print(f"{len(deps)} modules including {len(upstream)-1} upstream", flush=True)
    return files, deps


def audit(report):
    expected = set(re.findall(r"^#print axioms (\S+)", (HERE / "Results.lean").read_text(
        encoding="utf8"), re.M))
    entries = AXIOMS.findall(report)
    if not expected or expected != {name for name, _ in entries} or "sorryAx" in report:
        raise ValueError("missing or unexpected audit results")
    for name, raw in entries:
        found = {item.strip() for item in raw.split(",")}
        if not found <= STANDARD:
            raise ValueError(f"unexpected axioms for {name}: {found}")
    print(report.strip())
    print(f"PASS: {len(entries)} axiom checks")


def build(exe, paths, out, files, deps, jobs):
    lib = out / "lib"
    lib.mkdir()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(lib)] + paths),
               LEAN_NUM_THREADS="2")

    def compile_one(key):
        root, path = files[key]
        rel = path.relative_to(root)
        dest = lib / rel.with_suffix(".olean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        process = run([str(exe), "-s65536", "-j2", "-DautoImplicit=false",
                       "-o", str(dest), str(rel)], cwd=root, env=env, capture_output=True)
        log = (process.stdout + process.stderr).decode("utf8", errors="replace")
        (out / f"{key}.txt").write_text(log, encoding="utf8")
        if process.returncode or "sorryAx" in log:
            raise ValueError(f"{key} failed\n{log[-3000:]}")

    @lru_cache(None)
    def depth(key):
        return 1 + max((depth(k) for k in deps if key in deps[k]), default=0)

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
    audit((out / "Results.txt").read_text(encoding="utf8"))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path)
    parser.add_argument("output", type=Path, help="new, nonexisting work directory")
    parser.add_argument("-j", "--jobs", type=int, default=2)
    parser.add_argument("--packages", type=Path, help="reuse matching Mathlib package cache")
    parser.add_argument("--plan", action="store_true")
    args = parser.parse_args()
    src, out = args.upstream.resolve(), args.output.resolve()
    if args.jobs <= 0 or out == src or src in out.parents:
        parser.error("use positive job count and an output path outside upstream")
    exe, paths = validate(src, (args.packages or src / ".lake/packages").resolve())
    out.mkdir(parents=True, exist_ok=False)
    generated = out / "generated"
    generated.mkdir()
    for c in SHIFTS:
        generate(src, generated, c)
    files, deps = graph(src, generated)
    if not args.plan:
        build(exe, paths, out, files, deps, args.jobs)


if __name__ == "__main__":
    main()
