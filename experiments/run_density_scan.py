#!/usr/bin/env python3
"""
Driver & Independent Brute-Force Verifier for Erdős #1108 Density Experiments (Paper v2, up to X = 10^8).

1. Compiles `experiments/density_scan.c` into `%TEMP%/density_scan.dll` (or `.so` on POSIX)
   so zero compiled binaries are placed in the Git repository.
2. Runs an independent pure-Python brute-force Legendre verifier (zero SPF sieve) for
   X = 1,000 and X = 10,000 and asserts 100% exact equality across all 7 metrics.
3. Runs the exact C SPF scanner up to X = 10^8 across all 9 checkpoints:
     {10^3, 10^4, 10^5, 3*10^5, 10^6, 3*10^6, 10^7, 3*10^7, 10^8}
4. Cross-verifies overlap against `density_table_1e7.json` if present, writes
   `experiments/density_table_1e8.json`, and prints a formatted Markdown table.
"""
import ctypes
import datetime
import json
import math
import os
import shutil
import subprocess
import tempfile
import time
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
C_SRC = SCRIPT_DIR / "density_scan.c"
OUT_JSON_1E8 = SCRIPT_DIR / "density_table_1e8.json"
REF_JSON_1E7 = SCRIPT_DIR / "density_table_1e7.json"

NUM_METRICS = 7
CHECKPOINTS = [
    1_000,
    10_000,
    100_000,
    300_000,
    1_000_000,
    3_000_000,
    10_000_000,
    30_000_000,
    100_000_000,
]
THEORY = {
    "F2": 0.5 * math.log(2.0),
    "F3": (2.0 / 3.0) * math.log(2.0),
    "F5": (4.0 / 5.0) * math.log(2.0),
    "two_adic_odd": 0.25,
}


def compile_temp_lib() -> tuple[Path, str]:
    tmp_dir = Path(tempfile.gettempdir())
    lib_path = tmp_dir / ("density_scan_v2.dll" if os.name == "nt" else "density_scan_v2.so")

    if os.name == "nt":
        home = Path.home()
        tc_candidates = [
            home / ".lean4" / "toolchain" / "lean-4.36.0-windows",
            home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0",
        ]
        clang_exe = None
        tc_dir = None
        for tc in tc_candidates:
            c = tc / "bin" / "clang.exe"
            if c.exists():
                clang_exe = c
                tc_dir = tc
                break
        if clang_exe is not None and tc_dir is not None:
            cmd = [
                str(clang_exe),
                "-std=c11",
                "-O3",
                "-march=native",
                "-shared",
                f"-I{tc_dir / 'include' / 'clang'}",
                f"-L{tc_dir / 'lib'}",
                str(C_SRC),
                "-o",
                str(lib_path),
            ]
        else:
            cc = shutil.which("clang") or shutil.which("gcc")
            if not cc:
                raise RuntimeError("No C compiler found to compile density_scan.c")
            cmd = [cc, "-std=c11", "-O3", "-march=native", "-shared", str(C_SRC), "-o", str(lib_path)]
    else:
        cc = shutil.which("clang") or shutil.which("gcc") or shutil.which("cc")
        if not cc:
            raise RuntimeError("No C compiler found to compile density_scan.c")
        cmd = [cc, "-std=c11", "-O3", "-march=native", "-fPIC", "-shared", str(C_SRC), "-o", str(lib_path)]

    proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
    if proc.returncode != 0:
        raise RuntimeError(f"Compilation failed ({proc.returncode}):\n{proc.stdout}\n{proc.stderr}")
    return lib_path, " ".join(cmd)


def prime_count_upper_bound(n: int) -> int:
    """Guaranteed upper bound on pi(n) (Rosser & Schoenfeld 1962: pi(n) < 1.25506 * n / ln(n) for n >= 17)."""
    if n < 1000:
        return n + 16
    return int(1.3 * n / math.log(n)) + 1024


def run_c_scan(lib_path: Path, checkpoints: list[int]) -> dict[int, list[int]]:
    lib = ctypes.CDLL(str(lib_path))
    lib.run_density_scan.argtypes = [
        ctypes.c_uint32,
        ctypes.POINTER(ctypes.c_uint32),
        ctypes.POINTER(ctypes.c_uint32),
        ctypes.POINTER(ctypes.c_uint32),
        ctypes.c_int32,
        ctypes.POINTER(ctypes.c_uint64),
    ]
    lib.run_density_scan.restype = ctypes.c_int32

    max_x = checkpoints[-1]
    limit = max_x + 1
    spf = (ctypes.c_uint32 * (limit + 1))()
    primes = (ctypes.c_uint32 * prime_count_upper_bound(limit))()
    cp_arr = (ctypes.c_uint32 * len(checkpoints))(*checkpoints)
    out = (ctypes.c_uint64 * (len(checkpoints) * NUM_METRICS))()

    rc = lib.run_density_scan(max_x, spf, primes, cp_arr, len(checkpoints), out)
    if rc != 0:
        raise RuntimeError(f"C density scan failed with rc={rc}")

    res = {}
    for i, x in enumerate(checkpoints):
        res[x] = [int(out[i * NUM_METRICS + j]) for j in range(NUM_METRICS)]
    return res


def brute_force_legendre_scan(max_x: int, checkpoints: list[int]) -> dict[int, list[int]]:
    """Completely independent brute-force verifier (no SPF sieve) checking all 7 metrics."""
    def distinct_prime_factors(n: int) -> list[int]:
        ps = []
        d = 2
        x = n
        while d * d <= x:
            if x % d == 0:
                ps.append(d)
                while x % d == 0:
                    x //= d
            d += 1 if d == 2 else 2
        if x > 1:
            ps.append(x)
        return ps

    def legendre_vp(m: int, p: int) -> int:
        s = 0
        q = m // p
        while q > 0:
            s += q
            q //= p
        return s

    cp_set = set(checkpoints)
    c_f2 = c_f3 = c_f5 = c_odd_vp = c_gcd1 = c_2adic = c_f2_u_e2 = 0
    out = {}

    for m in range(1, max_x + 1):
        M = m + 1
        ps = distinct_prime_factors(M)
        in_f2 = any((M // p) < p and ((M // p - 1) % 2 != 0) for p in ps)
        in_f3 = any((M // p) < p and ((M // p - 1) % 3 != 0) for p in ps)
        in_f5 = any((M // p) < p and ((M // p - 1) % 5 != 0) for p in ps)
        if in_f2:
            c_f2 += 1
        if in_f3:
            c_f3 += 1
        if in_f5:
            c_f5 += 1

        vps = [legendre_vp(m, p) for p in ps]
        if any((v & 1) == 1 for v in vps):
            c_odd_vp += 1
        g = 0
        for v in vps:
            g = math.gcd(g, v)
        if g == 1:
            c_gcd1 += 1
        in_e2 = (M % 2 == 0) and ((legendre_vp(m, 2) & 1) == 1)
        if in_e2:
            c_2adic += 1
        if in_f2 or in_e2:
            c_f2_u_e2 += 1

        if m in cp_set:
            out[m] = [c_f2, c_f3, c_f5, c_odd_vp, c_gcd1, c_2adic, c_f2_u_e2]

    return out


def main() -> None:
    t0 = time.time()
    lib_path, _ = compile_temp_lib()
    t_compile = time.time() - t0
    print(f"Compiled temp library: {lib_path} ({t_compile:.2f}s)", flush=True)

    # Step 1: Independent brute-force cross-check up to X = 10,000 across all 7 metrics
    t_bf0 = time.time()
    bf_cps = [1_000, 10_000]
    bf_res = brute_force_legendre_scan(10_000, bf_cps)
    c_small = run_c_scan(lib_path, bf_cps)
    for x in bf_cps:
        if bf_res[x] != c_small[x]:
            raise RuntimeError(f"MISMATCH at X={x}: brute_force={bf_res[x]} vs C_SPF={c_small[x]}")
    t_bf = time.time() - t_bf0
    print(f"[PASS] Independent brute-force Legendre check (X=1,000 & X=10,000): 7/7 metrics 100% exact match ({t_bf:.2f}s)", flush=True)

    # Step 2: Full exact scan to X = 10^8
    t_scan0 = time.time()
    c_res = run_c_scan(lib_path, CHECKPOINTS)
    t_scan = time.time() - t_scan0
    print(f"[DONE] Exact C SPF scan to X=100,000,000 completed in {t_scan:.3f}s", flush=True)

    # Cross-check overlap at X = 1,000 and X = 10,000
    for x in bf_cps:
        if c_res[x] != bf_res[x]:
            raise RuntimeError(f"Full-run overlap mismatch at X={x}")

    # Cross-check overlap with existing density_table_1e7.json (all 7 checkpoints, first 6 metrics)
    if REF_JSON_1E7.exists():
        ref1e7 = json.loads(REF_JSON_1E7.read_text(encoding="utf-8"))
        for r_old in ref1e7["rows"]:
            x = r_old["X"]
            got = c_res[x]
            expected6 = [
                r_old["F2"]["count"],
                r_old["F3"]["count"],
                r_old["F5"]["count"],
                r_old["any_odd_vp_squares"]["count"],
                r_old["gcd_eq_1_perfect_powers"]["count"],
                r_old["two_adic_odd"]["count"],
            ]
            if got[:6] != expected6:
                raise RuntimeError(f"Regression mismatch vs density_table_1e7.json at X={x}: {got[:6]} != {expected6}")
        print("[PASS] 100% exact consistency across all 7 overlapping checkpoints with density_table_1e7.json", flush=True)

    rows = []
    for x in CHECKPOINTS:
        c_f2, c_f3, c_f5, c_odd_vp, c_gcd1, c_2adic, c_f2_u_e2 = c_res[x]
        r_f2 = c_f2 / x
        r_f3 = c_f3 / x
        r_f5 = c_f5 / x
        r_odd_vp = c_odd_vp / x
        r_gcd1 = c_gcd1 / x
        r_2adic = c_2adic / x
        r_f2_u_e2 = c_f2_u_e2 / x
        rows.append({
            "X": x,
            "F2": {"count": c_f2, "ratio": round(r_f2, 6), "diff_from_theory": round(r_f2 - THEORY["F2"], 6)},
            "F3": {"count": c_f3, "ratio": round(r_f3, 6), "diff_from_theory": round(r_f3 - THEORY["F3"], 6)},
            "F5": {"count": c_f5, "ratio": round(r_f5, 6), "diff_from_theory": round(r_f5 - THEORY["F5"], 6)},
            "any_odd_vp_squares": {"count": c_odd_vp, "ratio": round(r_odd_vp, 6)},
            "gcd_eq_1_perfect_powers": {"count": c_gcd1, "ratio": round(r_gcd1, 6)},
            "two_adic_odd": {"count": c_2adic, "ratio": round(r_2adic, 6), "diff_from_quarter": round(r_2adic - 0.25, 6)},
            "F2_union_E2": {"count": c_f2_u_e2, "ratio": round(r_f2_u_e2, 6)},
        })

    payload = {
        "generated_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "max_x": CHECKPOINTS[-1],
        "checkpoints": CHECKPOINTS,
        "num_metrics": NUM_METRICS,
        "exact_integer_arithmetic": True,
        "brute_force_verified_up_to": 10_000,
        "brute_force_exact_match": True,
        "c_scan_elapsed_sec": round(t_scan, 4),
        "theoretical_limits": {
            "F2_half_ln2": round(THEORY["F2"], 6),
            "F3_two_thirds_ln2": round(THEORY["F3"], 6),
            "F5_four_fifths_ln2": round(THEORY["F5"], 6),
            "two_adic_odd_quarter": 0.25,
        },
        "rows": rows,
    }
    OUT_JSON_1E8.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    print(f"Saved: {OUT_JSON_1E8}\n")

    print("| $X$ | $\\mathcal{F}_2$ (diff vs $\\frac{1}{2}\\ln 2$) | $\\mathcal{F}_3$ (diff vs $\\frac{2}{3}\\ln 2$) | $\\mathcal{F}_5$ (diff vs $\\frac{4}{5}\\ln 2$) | $\\mathcal{E}_2$ ($p=2$ 奇 $v_2$) | $\\mathcal{F}_2 \\cup \\mathcal{E}_2$ | 全部平方锁定 | $G(m)=1$ (全幂锁定) |")
    print("|---:|---:|---:|---:|---:|---:|---:|---:|")
    for r in rows:
        print(
            f"| {r['X']:,} "
            f"| {r['F2']['count']:,} ({r['F2']['ratio']:.6f}, {r['F2']['diff_from_theory']:+.6f}) "
            f"| {r['F3']['count']:,} ({r['F3']['ratio']:.6f}, {r['F3']['diff_from_theory']:+.6f}) "
            f"| {r['F5']['count']:,} ({r['F5']['ratio']:.6f}, {r['F5']['diff_from_theory']:+.6f}) "
            f"| {r['two_adic_odd']['count']:,} ({r['two_adic_odd']['ratio']:.6f}) "
            f"| {r['F2_union_E2']['count']:,} ({r['F2_union_E2']['ratio']:.6f}) "
            f"| {r['any_odd_vp_squares']['count']:,} ({r['any_odd_vp_squares']['ratio']:.6f}) "
            f"| {r['gcd_eq_1_perfect_powers']['count']:,} ({r['gcd_eq_1_perfect_powers']['ratio']:.6f}) |"
        )


if __name__ == "__main__":
    main()
