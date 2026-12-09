#!/usr/bin/env python3
"""
Stage 2 (Congruence Stripping) runner and independent brute-force verifier.
1. Compiles `experiments/congruence_strip_scan.c` to a temporary shared library.
2. Cross-checks all 10 counters identically against an independent pure-Python
   brute-force oracle up to X = 10,000 (0 mismatches required).
3. Runs the full deterministic scan up to X = 10^8 (or `--max-x`) and writes
   exact counts + comparison ratios against X / (2 ln X) and X / ln X to JSON.

Fail-closed (zero bare `assert`, safe under `python -O`).
"""

import argparse
import ctypes
import json
import math
import os
import pathlib
import platform
import shutil
import subprocess
import sys
import tempfile
import time


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


def compile_c_lib(c_path: pathlib.Path, tmp_dir: pathlib.Path) -> pathlib.Path:
    is_win = platform.system() == "Windows"
    ext = ".dll" if is_win else ".so"
    out_lib = tmp_dir / f"congruence_strip_scan{ext}"
    if is_win:
        gcc = shutil.which("gcc")
        gcc_temp = pathlib.Path(tempfile.gettempdir()) / "mingw_omp" / "mingw64" / "bin" / "gcc.exe"
        if gcc:
            cmd = [gcc, "-std=c11", "-O3", "-march=native", "-shared", "-static-libgcc", str(c_path), "-o", str(out_lib)]
        elif gcc_temp.exists():
            cmd = [str(gcc_temp), "-std=c11", "-O3", "-march=native", "-shared", "-static-libgcc", str(c_path), "-o", str(out_lib)]
        else:
            tc = pathlib.Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0"
            clang = tc / "bin" / "clang.exe"
            require(clang.exists(), "No C compiler (gcc/clang) found on Windows")
            cmd = [
                str(clang), "-std=c11", "-O3", "-shared",
                "--sysroot", str(tc),
                "-isystem", str(tc / "include"),
                "-isystem", str(tc / "include" / "clang"),
                "-B", str(tc / "lib"), "-L", str(tc / "lib"),
                str(c_path), "-o", str(out_lib),
            ]
    else:
        cc = shutil.which("gcc") or shutil.which("clang")
        require(cc is not None, "No C compiler (gcc/clang) found in PATH")
        cmd = [cc, "-std=c11", "-O3", "-march=native", "-fPIC", "-shared", str(c_path), "-o", str(out_lib)]
    res = subprocess.run(cmd, capture_output=True, text=True)
    require(res.returncode == 0, f"C compilation failed: {res.stderr}")
    return out_lib


def vp_fact(m: int, p: int) -> int:
    s = 0
    q = m // p
    while q:
        s += q
        q //= p
    return s


def prime_factors(n: int) -> list[int]:
    pfs = []
    d = 2
    t = n
    while d * d <= t:
        if t % d == 0:
            pfs.append(d)
            while t % d == 0:
                t //= d
        d += 1 if d == 2 else 2
    if t > 1:
        pfs.append(t)
    return pfs


def unit_mod_p_py(m: int, p: int, v: int) -> int:
    """Exact Gauss-Wilson/Anton unit: ((-1)^v * prod_j d_j!) mod p."""
    prod = 1
    t = m
    while t > 0:
        d = t % p
        t //= p
        if d == p - 1:
            prod = (-prod) % p
        elif d >= 2:
            for i in range(2, d + 1):
                prod = (prod * i) % p
    if v & 1:
        prod = (-prod) % p
    return prod


def brute_force_counts_py(max_x: int) -> list[int]:
    """Independent pure-Python reference oracle for all 10 Stage 2 counters."""
    c_prime_total = 0
    c_prime_mod4_3 = 0
    c_prime_sq_surv = 0
    c_sq_val_locked = 0
    c_sq_quot_only = 0
    c_sq_comp_unexcl = 0
    c_all_g1 = 0
    c_all_quot_extra = 0

    for m in range(1, max_x + 1):
        M = m + 1
        pfs = prime_factors(M)
        if len(pfs) == 1 and pfs[0] == M:
            c_prime_total += 1
            if M % 4 == 3:
                c_prime_mod4_3 += 1
            else:
                c_prime_sq_surv += 1
        else:
            vals = [vp_fact(m, p) for p in pfs]
            any_odd = any(v % 2 == 1 for v in vals)
            g = 0
            for v in vals:
                g = math.gcd(g, v)
            if any_odd:
                c_sq_val_locked += 1
            else:
                sq_killed = False
                for p, v in zip(pfs, vals):
                    if p == 2:
                        continue
                    u = unit_mod_p_py(m, p, v)
                    if pow(u, (p - 1) // 2, p) != 1:
                        sq_killed = True
                        break
                if sq_killed:
                    c_sq_quot_only += 1
                else:
                    c_sq_comp_unexcl += 1

            if g == 1:
                c_all_g1 += 1
            else:
                q_list = prime_factors(g)
                all_q_killed = True
                for q in q_list:
                    q_killed = False
                    for p, v in zip(pfs, vals):
                        if p == 2 or (p - 1) % q != 0:
                            continue
                        u = unit_mod_p_py(m, p, v)
                        if pow(u, (p - 1) // q, p) != 1:
                            q_killed = True
                            break
                    if not q_killed:
                        all_q_killed = False
                        break
                if all_q_killed:
                    c_all_quot_extra += 1

    return [
        c_prime_total,
        c_prime_mod4_3,
        c_prime_sq_surv,
        c_sq_val_locked,
        c_sq_quot_only,
        c_sq_comp_unexcl,
        c_prime_sq_surv + c_sq_comp_unexcl,
        c_all_g1,
        c_all_quot_extra,
        max_x - c_all_g1 - c_all_quot_extra,
    ]


def run_c_scan(lib_path: pathlib.Path, checkpoints: list[int]) -> list[list[int]]:
    lib = ctypes.CDLL(str(lib_path))
    lib.run_congruence_strip_scan.argtypes = [
        ctypes.c_uint32,
        ctypes.POINTER(ctypes.c_uint32),
        ctypes.c_int32,
        ctypes.POINTER(ctypes.c_uint64),
    ]
    lib.run_congruence_strip_scan.restype = ctypes.c_int32

    max_x = checkpoints[-1]
    cp_arr = (ctypes.c_uint32 * len(checkpoints))(*checkpoints)
    out = (ctypes.c_uint64 * (len(checkpoints) * 10))()
    rc = lib.run_congruence_strip_scan(max_x, cp_arr, len(checkpoints), out)
    require(rc == 0, f"C scanner returned error code {rc}")

    rows = []
    for i in range(len(checkpoints)):
        rows.append([int(out[i * 10 + j]) for j in range(10)])
    return rows


def main() -> int:
    parser = argparse.ArgumentParser(description="Run Stage 2 congruence-stripping scan up to X = 10^8.")
    parser.add_argument("--max-x", type=int, default=100_000_000, help="Maximum X to scan (default: 100,000,000).")
    parser.add_argument(
        "--json-out",
        default=str(pathlib.Path(__file__).resolve().parent / "congruence_strip_1e8.json"),
        help="Output JSON path.",
    )
    args = parser.parse_args()

    c_path = pathlib.Path(__file__).resolve().parent / "congruence_strip_scan.c"
    require(c_path.exists(), f"Missing C source: {c_path}")

    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as td:
        lib_path = compile_c_lib(c_path, pathlib.Path(td))

        # 1. Independent brute-force cross-check at X = 5,000 and X = 10,000
        bf_cps = [5000, 10000]
        c_bf = run_c_scan(lib_path, bf_cps)
        for idx, x_chk in enumerate(bf_cps):
            py_bf = brute_force_counts_py(x_chk)
            require(
                c_bf[idx] == py_bf,
                f"C vs Python brute-force mismatch at X={x_chk}: c={c_bf[idx]} vs py={py_bf}",
            )
        print("OK: C11 congruence_strip_scan.c matches independent pure-Python oracle 10/10 at X=5,000 and X=10,000.")

        # 2. Full scan up to args.max_x
        base_cps = [1000, 10000, 100000, 1000000, 10000000, 20000000, 50000000, 100000000]
        cps = [x for x in base_cps if x <= args.max_x]
        if not cps or cps[-1] != args.max_x:
            cps.append(args.max_x)

        t0 = time.perf_counter()
        rows_raw = run_c_scan(lib_path, cps)
        elapsed = time.perf_counter() - t0

    keys = [
        "prime_total",
        "prime_mod4_eq3_wilson",
        "prime_sq_survivor",
        "sq_val_locked",
        "sq_quotient_only_killed",
        "sq_comp_unexcluded",
        "U_sq_total",
        "all_k_G_eq_1",
        "all_k_quotient_extra_killed",
        "U_all_total",
    ]
    rows_out = []
    for X, vals in zip(cps, rows_raw):
        d = dict(zip(keys, vals))
        require(d["prime_total"] == d["prime_mod4_eq3_wilson"] + d["prime_sq_survivor"], "Prime split mismatch")
        require(
            d["prime_total"] + d["sq_val_locked"] + d["sq_quotient_only_killed"] + d["sq_comp_unexcluded"] == X,
            "Square partition mismatch",
        )
        require(d["U_sq_total"] == d["prime_sq_survivor"] + d["sq_comp_unexcluded"], "U_sq_total mismatch")
        half_x_over_lnx = X / (2.0 * math.log(X))
        x_over_lnx = X / math.log(X)
        d["X"] = X
        d["U_sq_fraction"] = round(d["U_sq_total"] / X, 6)
        d["U_sq_over_X_div_2lnX"] = round(d["U_sq_total"] / half_x_over_lnx, 4)
        d["sq_comp_unexcluded_fraction"] = round(d["sq_comp_unexcluded"] / X, 6)
        d["U_all_fraction"] = round(d["U_all_total"] / X, 6)
        d["U_all_over_X_div_lnX"] = round(d["U_all_total"] / x_over_lnx, 4)
        rows_out.append(d)

    summary = {
        "description": (
            "Stage 2 congruence-stripping exact counts up to max_x, combining valuation locking, "
            "Wilson obstruction (m = p - 1), and Gauss-Wilson / Anton quotient obstructions "
            "(F(S)/p^{v_p(m!)} mod p). Honest boundary: numerical scarcity of U does NOT prove "
            "|U cap [1, X]| = O(X / ln X), which requires a quantitative Stage 3 rate on Conjecture 4.1."
        ),
        "max_x": args.max_x,
        "elapsed_seconds": round(elapsed, 3),
        "brute_force_cross_check_passed_up_to": 10000,
        "rows": rows_out,
    }
    out_path = pathlib.Path(args.json_out)
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"OK: Stage 2 scan up to X={args.max_x:,} finished in {elapsed:.3f}s -> {out_path}")
    for r in rows_out:
        print(
            f"  X={r['X']:10,d}: U_sq={r['U_sq_total']:9,d} ({r['U_sq_fraction']:.5f}, "
            f"U_sq/(X/2lnX)={r['U_sq_over_X_div_2lnX']:6.3f}, comp_surv={r['sq_comp_unexcluded']:8,d}, "
            f"quot_killed={r['sq_quotient_only_killed']:8,d}) | "
            f"U_all={r['U_all_total']:9,d} ({r['U_all_fraction']:.5f}, U_all/(X/lnX)={r['U_all_over_X_div_lnX']:6.3f})"
        )
    return 0


if __name__ == "__main__":
    sys.exit(main())
