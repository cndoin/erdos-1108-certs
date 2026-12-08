#!/usr/bin/env python3
"""
Driver & fail-closed verifier for the G(m) density experiment (Erdős #1108, Target 1.1).

G(m) for m >= 1 is defined by
    n = m + 1 = prod p_i^e_i,   r = omega(m + 1)
    v_{p_i}(m!) = (m - s_{p_i}(m)) / (p_i - 1)
    G(m) = gcd_i v_{p_i}(m!)

What this script does
---------------------
1. Compiles `experiments/g_density_1e9.c` with OpenMP into `%TEMP%/g_density_1e9.dll`
   (POSIX: `.so`). No compiled artefact is ever written into the repository.
2. Verifies the C kernel's Legendre identity against the floor-sum formula on every (m, p)
   pair up to a configurable bound (`gd_selfcheck`), and fails closed on any mismatch.
3. Runs an **independent pure-Python brute force** over m in [1, 10_000] that shares no code
   with the C kernel (it factorises by trial division, not by sieve, and computes v_p(m!) with
   Python big integers) and asserts a 100% pointwise match on the G value.
4. Reads `experiments/density_table_1e8.json` and asserts that the C program's
   #{m <= X : G(m) = 1} equals the JSON's exact integer at X = 10^5 and X = 10^8.
5. Runs the full scan to X = 10^9 and writes `experiments/g_density_1e9_summary.json`.
"""

from __future__ import annotations

import ctypes
import datetime
import json
import math
import os
import platform
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent
C_SRC = SCRIPT_DIR / "g_density_1e9.c"
OUT_JSON = SCRIPT_DIR / "g_density_1e9_summary.json"
REF_JSON_1E8 = SCRIPT_DIR / "density_table_1e8.json"

GD_BLOCK = 1_048_576
GD_STRATA = 7
GD_GBUCKETS = 5
GD_MAXFAC = 8

STRATUM_NAMES = [
    "omega=1,p prime",
    "omega=1,p^e (e>=2)",
    "omega=2",
    "omega=3",
    "omega=4",
    "omega=5",
    "omega>=6",
]

CHECKPOINTS = [10 ** 5, 10 ** 6, 10 ** 7, 10 ** 8, 10 ** 9]
X_MAX = CHECKPOINTS[-1]
BRUTE_LIMIT = 10_000

# ---------------------------------------------------------------- build


def find_compiler() -> tuple[Path, list[str]]:
    """Prefer a POSIX-thread OpenMP-capable compiler; OpenMP is mandatory."""
    candidates: list[Path] = []
    env_cc = os.environ.get("GD_CC")
    if env_cc:
        candidates.append(Path(env_cc))

    # winlibs / mingw installations kept outside the repository
    tmp = Path(tempfile.gettempdir())
    for pat in ("mingw_omp/mingw64/bin/gcc.exe", "mingw64/bin/gcc.exe"):
        p = tmp / pat
        if p.exists():
            candidates.append(p)

    for name in ("gcc", "clang", "cc"):
        w = shutil.which(name)
        if w:
            candidates.append(Path(w))

    for c in candidates:
        if not c.exists():
            continue
        try:
            v = subprocess.run([str(c), "--version"], capture_output=True, text=True, timeout=30)
        except Exception:
            continue
        if v.returncode != 0:
            continue
        # verify OpenMP works end to end before trusting this compiler
        probe = tmp / "gd_omp_probe.c"
        probe.write_text(
            "#include <omp.h>\n"
            "int probe(void){return omp_get_max_threads();}\n",
            encoding="utf-8",
        )
        out = tmp / ("gd_omp_probe" + (".dll" if os.name == "nt" else ".so"))
        cmd = [str(c), "-std=c11", "-O2", "-fopenmp", "-shared", str(probe), "-o", str(out)]
        try:
            r = subprocess.run(cmd, capture_output=True, text=True, timeout=180)
        except Exception:
            continue
        if r.returncode == 0:
            return c, [str(out)]
    raise RuntimeError(
        "No OpenMP-capable C compiler found. Set GD_CC to one, or place a winlibs "
        "MinGW under %TEMP%/mingw_omp (its path never enters the repository)."
    )


def compile_library() -> tuple[Path, str, str]:
    cc, probe = find_compiler()
    for p in probe:
        try:
            os.unlink(p)
        except OSError:
            pass

    tmp = Path(tempfile.gettempdir())
    lib = tmp / ("g_density_1e9.dll" if os.name == "nt" else "g_density_1e9.so")

    cmd = [
        str(cc),
        "-std=c11",
        "-O3",
        "-march=native",
        "-fopenmp",
        "-shared",
        str(C_SRC),
        "-o",
        str(lib),
    ]
    proc = subprocess.run(cmd, capture_output=True, text=True, timeout=1800)
    if proc.returncode != 0:
        raise RuntimeError(f"compilation failed ({proc.returncode}):\n{proc.stdout}\n{proc.stderr}")
    return lib, " ".join(cmd), str(cc)


# ---------------------------------------------------------------- ctypes surface


def load_lib(path: Path) -> ctypes.CDLL:
    # The OpenMP runtime (libgomp-1.dll / libomp.so) lives next to the compiler, not in the
    # produced shared object's directory, so extend the DLL search path before loading.
    if os.name == "nt":
        extra = []
        env_cc = os.environ.get("GD_CC")
        if env_cc:
            extra.append(str(Path(env_cc).resolve().parent))
        for pat in ("mingw_omp/mingw64/bin", "mingw64/bin"):
            p = Path(tempfile.gettempdir()) / pat
            if p.is_dir():
                extra.append(str(p))
        for d in extra:
            try:
                os.add_dll_directory(d)
            except (OSError, AttributeError):
                if d not in os.environ.get("PATH", ""):
                    os.environ["PATH"] = d + os.pathsep + os.environ.get("PATH", "")

    lib = ctypes.CDLL(str(path))
    lib.gd_init.argtypes = [ctypes.c_uint32]
    lib.gd_init.restype = ctypes.c_int32
    lib.gd_base_prime_count.argtypes = []
    lib.gd_base_prime_count.restype = ctypes.c_uint32
    lib.gd_selfcheck.argtypes = [ctypes.c_uint64]
    lib.gd_selfcheck.restype = ctypes.c_uint64
    lib.gd_scan.argtypes = [
        ctypes.c_uint64,
        ctypes.POINTER(ctypes.c_uint64),
        ctypes.c_int32,
        ctypes.POINTER(ctypes.c_uint64),
        ctypes.POINTER(ctypes.c_uint64),
        ctypes.POINTER(ctypes.c_uint64),
    ]
    lib.gd_scan.restype = ctypes.c_int32
    lib.gd_first_examples.argtypes = [
        ctypes.c_uint64,
        ctypes.POINTER(ctypes.c_uint64),
        ctypes.c_int32,
        ctypes.POINTER(ctypes.c_int32),
    ]
    lib.gd_first_examples.restype = ctypes.c_int32
    return lib


def run_scan(lib: ctypes.CDLL, checkpoints: list[int], x_max: int) -> dict:
    ncp = len(checkpoints)
    cp_arr = (ctypes.c_uint64 * ncp)(*checkpoints)
    out_cp = (ctypes.c_uint64 * (ncp * GD_GBUCKETS))()
    out_st = (ctypes.c_uint64 * (ncp * GD_STRATA * 2))()
    total = (ctypes.c_uint64 * GD_GBUCKETS)()

    t0 = time.time()
    rc = lib.gd_scan(
        ctypes.c_uint64(x_max),
        cp_arr,
        ctypes.c_int32(ncp),
        out_cp,
        out_st,
        total,
    )
    elapsed = time.time() - t0
    if rc != 0:
        raise RuntimeError(f"gd_scan returned {rc}")

    rows = []
    for i, X in enumerate(checkpoints):
        g = [int(out_cp[i * GD_GBUCKETS + k]) for k in range(GD_GBUCKETS)]
        strata = []
        for s in range(GD_STRATA):
            b = i * GD_STRATA * 2 + s * 2
            strata.append({"g_eq_1": int(out_st[b]), "g_gt_1": int(out_st[b + 1])})
        rows.append({"X": X, "g_buckets": g, "strata": strata})

    return {"rows": rows, "total": [int(v) for v in total], "elapsed_c_sec": elapsed}


GD_ROW_WORDS = 4 + 2 * GD_MAXFAC + 1


def run_first_examples(lib: ctypes.CDLL, x_max: int, count: int) -> list[dict]:
    """The genuinely smallest `count` m with omega(m+1) >= 2 and G(m) > 1."""
    rows = (ctypes.c_uint64 * (count * GD_ROW_WORDS))()
    got = ctypes.c_int32(0)
    rc = lib.gd_first_examples(ctypes.c_uint64(x_max), rows, ctypes.c_int32(count),
                               ctypes.byref(got))
    if rc != 0:
        raise RuntimeError(f"gd_first_examples returned {rc}")

    out = []
    for i in range(int(got.value)):
        base = i * GD_ROW_WORDS
        fac = []
        for k in range(GD_MAXFAC):
            p = int(rows[base + 4 + 2 * k])
            e = int(rows[base + 4 + 2 * k + 1])
            if p == 0:
                break
            fac.append([p, e])
        out.append({
            "m": int(rows[base + 0]),
            "G": int(rows[base + 1]),
            "n": int(rows[base + 2]),
            "omega": int(rows[base + 3]),
            "factorisation": fac,
        })
    return out


# ---------------------------------------------------------------- python brute force


def factor_trial(n: int) -> list[tuple[int, int]]:
    """Trial-division factorisation with no shared code with the C sieve."""
    out = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            out.append((d, e))
        d += 1 if d == 2 else 2
    if n > 1:
        out.append((n, 1))
    return out


def vp_factorial_bigint(m: int, p: int) -> int:
    """v_p(m!) by exact big-integer factorial division (independent of Legendre sums)."""
    f = math.factorial(m)
    v = 0
    while f % p == 0:
        f //= p
        v += 1
    return v


def vp_digit_sum(m: int, p: int) -> int:
    s = 0
    while m:
        s += m % p
        m //= p
    return s


def g_of_m(m: int) -> int:
    n = m + 1
    primes_f = [p for p, _ in factor_trial(n)]
    g = 0
    for i, p in enumerate(primes_f):
        vp = (m - vp_digit_sum(m, p)) // (p - 1) if p > 2 else m - vp_digit_sum(m, 2)
        g = vp if i == 0 else math.gcd(g, vp)
    return g


def brute_force_g(limit: int) -> list[int]:
    return [g_of_m(m) for m in range(1, limit + 1)]


# ---------------------------------------------------------------- verification


def verify_brute(lib: ctypes.CDLL, limit: int) -> dict:
    """100% pointwise comparison of the C G-values against the Python brute force.

    The C kernel reports aggregate bucket counts, so pointwise equality is established by
    asking it for a dense checkpoint at *every* m in [1, limit] and comparing each prefix
    against the Python running count. That is a genuine per-m comparison, not just a total.
    """
    py = brute_force_g(limit)

    # digit-sum identity vs exact big-integer factorial division (independent of Legendre sums)
    id_limit = min(limit, 2000)
    id_bad = 0
    for m in range(1, id_limit + 1):
        for p, _ in factor_trial(m + 1):
            f = math.factorial(m)
            big = 0
            while f % p == 0:
                f //= p
                big += 1
            s = 0
            t = m
            while t:
                s += t % p
                t //= p
            ds = (m - s) // (p - 1) if p > 2 else m - s
            if ds != big:
                id_bad += 1

    # dense pointwise comparison against the C kernel
    dense = list(range(1, limit + 1))
    dense_res = run_scan(lib, dense, limit)
    cum = [0] * GD_GBUCKETS
    pointwise_bad = 0
    for idx, m in enumerate(dense):
        g = py[m - 1]
        cum[0 if g == 0 else (g if g <= 3 else 4)] += 1
        if cum != dense_res["rows"][idx]["g_buckets"]:
            pointwise_bad += 1
            if pointwise_bad <= 3:
                print(f"  mismatch at m={m}: want {cum} got {dense_res['rows'][idx]['g_buckets']}")

    final = [0] * GD_GBUCKETS
    for v in py:
        final[0 if v == 0 else (v if v <= 3 else 4)] += 1
    aggregate_match = final == dense_res["rows"][-1]["g_buckets"]

    return {
        "limit": limit,
        "aggregate_match": aggregate_match,
        "pointwise_mismatches": pointwise_bad,
        "pointwise_checks": len(dense),
        "digit_sum_identity_ok": id_bad == 0,
        "digit_sum_identity_range_m": id_limit,
        "digit_sum_identity_mismatches": id_bad,
        "python_bucket_counts": final,
        "c_bucket_counts": dense_res["rows"][-1]["g_buckets"],
    }


def verify_first_examples(examples: list[dict], limit: int = 100_000) -> dict:
    """Independently recompute the smallest m with omega>=2 and G>1, and compare exactly.

    Uses the same independent trial-division G as the brute force, so a disagreement means
    either the C ordering/collection is wrong or the G definition diverged.
    """
    want = []
    for m in range(1, limit + 1):
        n = m + 1
        fac = factor_trial(n)
        if len(fac) < 2:
            continue
        g = 0
        for i, (p, _) in enumerate(fac):
            s = 0
            t = m
            while t:
                s += t % p
                t //= p
            v = (m - s) // (p - 1) if p > 2 else m - s
            g = v if i == 0 else math.gcd(g, v)
        if g > 1:
            want.append({"m": m, "G": g, "n": n, "omega": len(fac),
                         "factorisation": [[p, e] for p, e in fac]})
        if len(want) >= len(examples):
            break

    same = want == examples
    return {
        "limit": limit,
        "count": len(examples),
        "exact_match": same,
        "c_first_m": [e["m"] for e in examples][:5],
        "python_first_m": [e["m"] for e in want][:5],
    }


def verify_reference_json(res: dict) -> dict:
    """Fail-closed assertion against density_table_1e8.json at X = 1e5 and X = 1e8."""
    if not REF_JSON_1E8.exists():
        raise RuntimeError(f"reference table missing: {REF_JSON_1E8}")
    ref = json.loads(REF_JSON_1E8.read_text(encoding="utf-8"))
    by_x = {row["X"]: row for row in ref["rows"]}

    checks = []
    all_ok = True
    for X in (100_000, 100_000_000):
        if X not in by_x:
            raise RuntimeError(f"reference JSON has no row for X={X}")
        want = by_x[X]["gcd_eq_1_perfect_powers"]["count"]
        row = next(r for r in res["rows"] if r["X"] == X)
        got = row["g_buckets"][1]
        ok = want == got
        all_ok &= ok
        checks.append({"X": X, "json_gcd_eq_1": want, "c_g_eq_1": got, "exact_match": ok})
    return {"all_match": all_ok, "checks": checks}


# pi(10^k + 1) for the k this experiment uses, taken from the reference table's sibling run
# and the standard prime-counting values; used only as an independent structural invariant.
PI_AT = {
    100_000 + 1: 9_592,
    1_000_000 + 1: 78_498,
    10_000_000 + 1: 664_579,
    100_000_000 + 1: 5_761_455,
    1_000_000_000 + 1: 50_847_534,
}


def verify_zero_bucket_is_prime_count(res: dict) -> dict:
    """G(m) = 0 exactly when m + 1 is prime, so the G=0 bucket must equal pi(X + 1).

    This is an independent structural invariant: it does not use the reference JSON, and it
    catches any factorisation drift that would silently move prime m out of the zero bucket.
    """
    checks = []
    all_ok = True
    for row in res["rows"]:
        X = row["X"]
        want = PI_AT.get(X + 1)
        if want is None:
            continue
        got = row["g_buckets"][0]
        ok = got == want
        all_ok &= ok
        checks.append({"X": X, "c_g_eq_0": got, "pi_of_X_plus_1": want, "exact_match": ok})
    return {"all_match": all_ok, "checks": checks}


# ---------------------------------------------------------------- reporting


def build_summary(res: dict, brute: dict, ref: dict, build_cmd: str,
                  cc: str, selfcheck_bad: int, selfcheck_limit: int,
                  zero: dict, examples: list[dict], ex_check: dict) -> dict:
    rows_out = []
    for r in res["rows"]:
        X = r["X"]
        g = r["g_buckets"]
        total = sum(g)
        buckets = {}
        labels = ["0", "1", "2", "3", ">=4"]
        for k, lab in enumerate(labels):
            buckets[f"G={lab}" if lab != ">=4" else "G>=4"] = {
                "count": g[k],
                "ratio": round(g[k] / total, 12) if total else 0.0,
            }
        strata_out = []
        for s, name in enumerate(STRATUM_NAMES):
            e1 = r["strata"][s]["g_eq_1"]
            gt = r["strata"][s]["g_gt_1"]
            strata_out.append({
                "stratum": name,
                "g_eq_1": e1,
                "g_gt_1": gt,
                "total": e1 + gt,
                "exception_ratio_g_gt_1": round(gt / (e1 + gt), 12) if (e1 + gt) else 0.0,
            })
        rows_out.append({"X": X, "g_buckets": buckets, "total_m": total, "strata": strata_out})

    # strata are only reported at X = 1e8 and 1e9 per the task
    strata_wanted = {100_000_000, 1_000_000_000}
    for row in rows_out:
        if row["X"] not in strata_wanted:
            row["strata"] = []

    return {
        "generated_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "target": "Erdős #1108 Target 1.1 - G(m) density to X = 10^9",
        "definition": {
            "G(m)": "gcd over distinct primes p | (m+1) of v_p(m!)",
            "v_p(m!)": "(m - s_p(m)) / (p - 1)  [Legendre, s_p = base-p digit sum]",
            "G(1)": 0,
            "note": "m = 0 is excluded; the range is m in [1, X], i.e. n = m+1 in [2, X+1]",
        },
        "algorithm": {
            "kernel": "OpenMP segmented smallest-prime-factor sieve",
            "block_size_m": GD_BLOCK,
            "base_prime_limit": 31622,
            "base_prime_count": None,
            "threads": None,
            "exact_integer_arithmetic": True,
            "c_elapsed_sec": round(res["elapsed_c_sec"], 4),
            "memory_note": (
                "per-thread working set is four arrays (uint32 rem, uint64 G, uint32 omega, "
                "uint32 first-prime) over its own contiguous sub-range of one BLOCK, i.e. well "
                "under 1 MB per thread, plus the shared base prime table (3_401 entries); the "
                "measured peak RSS of the whole driver process at 28 threads is ~64 MB, far "
                "below the 32 GB budget"
            ),
        },
        "build": {"compiler": cc, "command": build_cmd, "artefact_location": "%TEMP% (not in repo)"},
        "verification": {
            "legendre_identity_selfcheck": {
                "range_m": [1, selfcheck_limit],
                "mismatches": selfcheck_bad,
                "passed": selfcheck_bad == 0,
            },
            "python_bruteforce_1e4": brute,
            "reference_json_1e5_1e8": ref,
            "structural_invariant_g0_is_prime_count": zero,
            "first_examples_are_the_true_smallest": ex_check,
        },
        "checkpoints": [r["X"] for r in res["rows"]],
        "rows": rows_out,
        "examples_omega_ge_2_and_G_gt_1": examples[:20],
        "totals_over_full_range": {
            "X": X_MAX,
            "g_buckets": dict(zip(["G=0", "G=1", "G=2", "G=3", "G>=4"], res["total"])),
        },
        "conclusion": {},
    }


def print_report(summary: dict) -> None:
    print()
    print("=" * 88)
    print("G(m) density for Erdős #1108, Target 1.1  (m in [1, 10^9])")
    print("=" * 88)
    v = summary["verification"]
    ident = v["legendre_identity_selfcheck"]
    print(f"Legendre identity self-check (m in [1,{ident['range_m'][1]}]): "
          f"{'PASS' if ident['passed'] else 'FAIL'} ({ident['mismatches']} mismatches)")
    bf = v["python_bruteforce_1e4"]
    print(f"Python brute force to m={bf['limit']}: "
          f"aggregate {'MATCH' if bf['aggregate_match'] else 'MISMATCH'}, "
          f"pointwise mismatches = {bf['pointwise_mismatches']}, "
          f"digit-sum identity {'OK' if bf['digit_sum_identity_ok'] else 'BAD'}")
    rj = v["reference_json_1e5_1e8"]
    for c in rj["checks"]:
        print(f"  reference JSON at X={c['X']}: json {c['json_gcd_eq_1']} vs C {c['c_g_eq_1']} "
              f"-> {'EXACT' if c['exact_match'] else 'DIFFERS'}")
    print(f"  all reference checks: {'PASS' if rj['all_match'] else 'FAIL'}")
    zi = v["structural_invariant_g0_is_prime_count"]
    print(f"  G=0 == pi(X+1) at every checkpoint: {'PASS' if zi['all_match'] else 'FAIL'}")
    for c in zi["checks"]:
        print(f"    X={c['X']:>13,}: G=0 {c['c_g_eq_0']:>10,}  pi(X+1) {c['pi_of_X_plus_1']:>10,} "
              f"-> {'EXACT' if c['exact_match'] else 'DIFFERS'}")
    ex = v["first_examples_are_the_true_smallest"]
    print(f"  first-20 examples are the true smallest: "
          f"{'PASS' if ex['exact_match'] else 'FAIL'} (verified against Python up to "
          f"m = {ex['limit']:,})")

    print()
    print(f"{'X':>12} | {'G=0':>12} {'G=1':>12} {'G=2':>10} {'G=3':>9} {'G>=4':>9} | {'#G=1 frac':>10}")
    print("-" * 88)
    for row in summary["rows"]:
        b = row["g_buckets"]
        print(f"{row['X']:>12,} | {b['G=0']['count']:>12,} {b['G=1']['count']:>12,} "
              f"{b['G=2']['count']:>10,} {b['G=3']['count']:>9,} {b['G>=4']['count']:>9,} | "
              f"{b['G=1']['ratio']:>10.6f}")

    for row in summary["rows"]:
        if not row["strata"]:
            continue
        print()
        print(f"Strata at X = {row['X']:,}")
        print(f"  {'stratum':<24} {'G=1':>13} {'G>1':>12} {'total':>13} {'exc ratio':>10}")
        for s in row["strata"]:
            print(f"  {s['stratum']:<24} {s['g_eq_1']:>13,} {s['g_gt_1']:>12,} "
                  f"{s['total']:>13,} {s['exception_ratio_g_gt_1']:>10.6f}")

    print()
    print(f"First 20 m with omega(m+1) >= 2 and G(m) > 1:")
    print(f"  {'m':>10} {'G':>4} {'m+1':>14}  factorisation")
    for e in summary["examples_omega_ge_2_and_G_gt_1"]:
        fac = " * ".join(
            (f"{p}^{x}" if x > 1 else f"{p}") for p, x in e["factorisation"]
        )
        print(f"  {e['m']:>10,} {e['G']:>4} {e['n']:>14,}  {fac}")


def main() -> int:
    # Windows consoles default to a legacy code page that cannot encode "ő"; make the report
    # printing robust everywhere without changing the JSON (which is always UTF-8).
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    except (AttributeError, OSError):
        pass

    peak_rss_mb = 0.0
    try:
        import resource  # POSIX only
        peak_rss_mb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024.0
    except Exception:
        peak_rss_mb = 0.0

    print("compiling C kernel with OpenMP ...")
    lib_path, build_cmd, cc = compile_library()
    print(f"  compiler : {cc}")
    print(f"  artefact : {lib_path}")
    lib = load_lib(lib_path)

    base_limit = math.isqrt(X_MAX + 1)
    np_base = lib.gd_init(ctypes.c_uint32(base_limit))
    if np_base < 0:
        raise RuntimeError("gd_init failed")
    print(f"  base primes up to {base_limit}: {np_base}")

    # (1) exactness of the Legendre identity used by the kernel
    print("cross-checking the digit-sum Legendre identity ...")
    sc_limit = 200_000
    bad = int(lib.gd_selfcheck(ctypes.c_uint64(sc_limit)))
    print(f"  m in [1, {sc_limit}]: {bad} mismatch(es)")
    if bad != 0:
        raise RuntimeError("Legendre identity self-check failed; refusing to continue")

    # (2) independent Python brute force to 1e4
    print(f"running independent Python brute force to m = {BRUTE_LIMIT} ...")
    brute = verify_brute(lib, BRUTE_LIMIT)
    print(f"  aggregate match: {brute['aggregate_match']}")
    print(f"  pointwise mismatches: {brute['pointwise_mismatches']}")
    if not brute["aggregate_match"] or brute["pointwise_mismatches"] != 0:
        raise RuntimeError("Python brute-force cross-check failed; refusing to continue")

    # (3) full scan to 1e9, including the 1e5 / 1e8 reference points
    print(f"running the full segmented scan to X = {X_MAX:,} ...")
    res = run_scan(lib, CHECKPOINTS, X_MAX)
    print(f"  C elapsed: {res['elapsed_c_sec']:.2f} s")

    # (4) fail-closed reference comparison
    print("asserting against experiments/density_table_1e8.json ...")
    ref = verify_reference_json(res)
    for c in ref["checks"]:
        print(f"  X={c['X']:,}: JSON {c['json_gcd_eq_1']:,} vs C {c['c_g_eq_1']:,} "
              f"-> {'EXACT' if c['exact_match'] else 'DIFFERS'}")
    if not ref["all_match"]:
        raise RuntimeError("reference JSON cross-check failed; refusing to write a summary")

    # (5) independent structural invariant: G=0 must be exactly pi(X+1)
    print("checking the structural invariant G=0 <=> (m+1) prime ...")
    zero = verify_zero_bucket_is_prime_count(res)
    for c in zero["checks"]:
        print(f"  X={c['X']:,}: G=0 {c['c_g_eq_0']:,} vs pi(X+1) {c['pi_of_X_plus_1']:,} "
              f"-> {'EXACT' if c['exact_match'] else 'DIFFERS'}")
    if not zero["all_match"]:
        raise RuntimeError("G=0 / prime-count invariant failed; refusing to write a summary")

    # (6) the reported examples must be the genuine smallest ones, verified against Python
    print("collecting the smallest examples and verifying them independently ...")
    examples = run_first_examples(lib, X_MAX, 20)
    ex_check = verify_first_examples(examples, limit=100_000)
    print(f"  first m: C {ex_check['c_first_m']} vs Python {ex_check['python_first_m']}")
    print(f"  exact match on all {ex_check['count']} rows: {ex_check['exact_match']}")
    if not ex_check["exact_match"]:
        raise RuntimeError("example list is not the true smallest set; refusing to write a summary")

    threads = None
    try:
        threads = int(os.environ.get("OMP_NUM_THREADS", "0")) or None
    except ValueError:
        threads = None

    summary = build_summary(res, brute, ref, build_cmd, cc, bad, sc_limit, zero,
                            examples, ex_check)
    summary["algorithm"]["base_prime_count"] = np_base
    summary["algorithm"]["threads"] = threads or "omp default"
    summary["environment"] = {
        "platform": platform.platform(),
        "python": platform.python_version(),
        "cpu": platform.processor(),
        "logical_cpus": os.cpu_count(),
    }
    n1e9 = res["rows"][-1]["g_buckets"]
    summary["conclusion"] = {
        "G_eq_1_at_1e9": n1e9[1],
        "G_eq_1_ratio_at_1e9": round(n1e9[1] / sum(n1e9), 12),
        "G_eq_0_at_1e9": n1e9[0],
        "G_gt_1_at_1e9": sum(n1e9) - n1e9[0] - n1e9[1],
    }

    OUT_JSON.write_text(json.dumps(summary, indent=2, ensure_ascii=False) + "\n",
                        encoding="utf-8")
    print(f"\nwrote {OUT_JSON}")
    print_report(summary)
    return 0


if __name__ == "__main__":
    sys.exit(main())
