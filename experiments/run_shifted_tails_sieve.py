#!/usr/bin/env python3
"""
Deterministic sieve for 8 + n! = y^3 (n >= 4) and 144 + n! = y^2 (n >= 6).

Compiles `experiments/shifted_tails_sieve.c` into `%TEMP%` (zero binaries in Git),
verifies every witness prime deterministically by exact trial division, cross-checks
exact big-integer cube/square roots up to n = 200 in pure Python, and writes a JSON
summary. The default upper cutoff is 1,000,000.
"""
from __future__ import annotations

import argparse
import ctypes
import json
import math
import os
import shutil
import subprocess
import tempfile
import time
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
C_SRC = SCRIPT_DIR / "shifted_tails_sieve.c"
OUT_JSON = SCRIPT_DIR / "shifted_tails_1e6_summary.json"
MAX_N = 1_000_000
MAX_PRIMES = 80


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"M2 VERIFICATION FAILED: {msg}")


def is_prime_trial(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    lim = math.isqrt(n)
    d = 5
    while d <= lim:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def is_exact_cube(n: int) -> bool:
    lo, hi = 0, 1 << ((n.bit_length() + 2) // 3 + 1)
    while lo < hi:
        mid = (lo + hi) // 2
        if mid * mid * mid < n:
            lo = mid + 1
        else:
            hi = mid
    return lo * lo * lo == n


def compile_temp_lib() -> Path:
    tmp_dir = Path(tempfile.gettempdir())
    lib_path = tmp_dir / ("shifted_tails_sieve.dll" if os.name == "nt" else "shifted_tails_sieve.so")
    if os.name == "nt":
        gcc_temp = tmp_dir / "mingw_omp" / "mingw64" / "bin" / "gcc.exe"
        if gcc_temp.exists():
            cmd = [str(gcc_temp), "-std=c11", "-O3", "-march=native", "-shared", "-static-libgcc", str(C_SRC), "-o", str(lib_path)]
        else:
            tc = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0"
            clang = tc / "bin" / "clang.exe"
            cmd = [
                str(clang), "-std=c11", "-O3", "-shared",
                "--sysroot", str(tc),
                "-isystem", str(tc / "include"),
                "-isystem", str(tc / "include" / "clang"),
                "-B", str(tc / "lib"), "-L", str(tc / "lib"),
                str(C_SRC), "-o", str(lib_path),
            ]
    else:
        cc = shutil.which("gcc") or shutil.which("clang")
        require(cc is not None, "No C compiler found")
        cmd = [cc, "-std=c11", "-O3", "-march=native", "-fPIC", "-shared", str(C_SRC), "-o", str(lib_path)]
    subprocess.run(cmd, check=True)
    return lib_path


def main() -> None:
    parser = argparse.ArgumentParser(description="Milestone 2 deterministic shifted-tails sieve")
    parser.add_argument("--max-n", type=int, default=MAX_N, help="Inclusive upper cutoff")
    parser.add_argument("--json-out", type=Path, help="Output JSON summary path")
    args = parser.parse_args()
    max_n = args.max_n
    if not 10 <= max_n < 2**32 - 1:
        parser.error("--max-n must be at least 10 and below the uint32_t sentinel")
    if args.json_out is None and max_n != MAX_N:
        parser.error("--json-out is required when changing the default cutoff")
    out_json = args.json_out if args.json_out is not None else OUT_JSON
    t0 = time.perf_counter()
    lib_path = compile_temp_lib()
    lib = ctypes.CDLL(str(lib_path))
    lib.run_shifted_tails_sieve.argtypes = [
        ctypes.c_uint32,
        ctypes.c_int,
        ctypes.POINTER(ctypes.c_uint32),
        ctypes.POINTER(ctypes.c_uint32),
        ctypes.POINTER(ctypes.c_uint64),
        ctypes.POINTER(ctypes.c_int),
        ctypes.POINTER(ctypes.c_uint32),
        ctypes.POINTER(ctypes.c_uint32),
    ]
    lib.run_shifted_tails_sieve.restype = ctypes.c_int

    w_cube = (ctypes.c_uint32 * (max_n + 1))()
    w_sq = (ctypes.c_uint32 * (max_n + 1))()
    primes_arr = (ctypes.c_uint64 * MAX_PRIMES)()
    used_cnt = ctypes.c_int(0)
    surv_cube = ctypes.c_uint32(0)
    surv_sq = ctypes.c_uint32(0)

    t_sieve0 = time.perf_counter()
    rc = lib.run_shifted_tails_sieve(
        max_n, MAX_PRIMES, w_cube, w_sq, primes_arr,
        ctypes.byref(used_cnt), ctypes.byref(surv_cube), ctypes.byref(surv_sq),
    )
    t_sieve = time.perf_counter() - t_sieve0
    require(rc == 0, f"C sieve failed with rc={rc}")

    primes_used = [int(primes_arr[i]) for i in range(used_cnt.value)]
    for p in primes_used:
        require(p > max_n and p % 6 == 1 and is_prime_trial(p), f"Invalid witness prime p={p}")

    cube_survivors = [n for n in range(4, max_n + 1) if w_cube[n] == 0]
    sq_survivors = [n for n in range(6, max_n + 1) if w_sq[n] == 0]
    require(len(cube_survivors) == surv_cube.value and len(sq_survivors) == surv_sq.value, "Survivor count mismatch")
    require(cube_survivors == [], f"Unexpected cube survivors: {cube_survivors}")
    require(sq_survivors == [7], f"Unexpected square survivors: {sq_survivors}")
    require(144 + math.factorial(7) == 5184 == 72 * 72, "n=7 exact square check failed")

    # Independent pure-Python exact big-integer & witness verification for n <= 200
    fact = 1
    crosscheck_max = min(200, max_n)
    for n in range(1, crosscheck_max + 1):
        fact *= n
        if n >= 4:
            require(not is_exact_cube(8 + fact), f"Big-int cube found at n={n}")
            p = int(w_cube[n])
            r = (8 + fact) % p
            require(r != 0 and pow(r, (p - 1) // 3, p) != 1, f"Cube witness p={p} failed at n={n}")
        if n >= 6:
            sq = math.isqrt(144 + fact)
            is_sq = (sq * sq == 144 + fact)
            require(is_sq == (n == 7), f"Big-int square mismatch at n={n}")
            if n != 7:
                p = int(w_sq[n])
                r = (144 + fact) % p
                require(r != 0 and pow(r, (p - 1) // 2, p) != 1, f"Square witness p={p} failed at n={n}")

    summary = {
        "schema": "erdos1108.shifted_tails_sieve.v1",
        "max_n": max_n,
        "primes_used_count": len(primes_used),
        "witness_primes": primes_used,
        "sieve_elapsed_sec": round(t_sieve, 4),
        "total_elapsed_sec": round(time.perf_counter() - t0, 4),
        "eight_add_fact_cubes": {
            "range": [4, max_n],
            "solutions": cube_survivors,
            "verified_by_exact_mod_witness": True,
        },
        "oneFourFour_add_fact_squares": {
            "range": [6, max_n],
            "solutions": sq_survivors,
            "solution_values": {"7": "5184 = 72^2"},
            "verified_by_exact_mod_witness": True,
        },
        f"python_bigint_crosscheck_n_le_{crosscheck_max}": "PASS (0 mismatches)",
    }
    out_json.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"OK: Milestone 2 sieve to n={max_n:,} passed in {t_sieve:.3f}s using {len(primes_used)} primes.")
    print(f"    8 + n! = y^3 solutions in [4, {max_n:,}]:   {cube_survivors}")
    print(f"    144 + n! = y^2 solutions in [6, {max_n:,}]: {sq_survivors} (5184 = 72^2)")


if __name__ == "__main__":
    main()
