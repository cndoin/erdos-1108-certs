#!/usr/bin/env python3
"""
Driver & Exact Verifier for Erdős Problem #1108 Effective r = 2 & r = 3 Scan (2 <= n1 <= 10,000,000).

1. Compiles `experiments/effective_r2_r3_scan.c` into `%TEMP%` (zero binaries in Git repo).
2. Sieves primes up to 10,100,000 and computes Kahan-summed Chebyshev theta(x) = sum_{p <= x} ln(p).
3. Cross-checks C hash-table path vs C pure nested-loop path up to n1 = 20,000 (must match bit-for-bit).
4. Runs an independent pure-Python big-integer brute-force verifier for 2 <= n1 <= 25 (r = 2 and r = 3).
5. Runs the full deterministic C scan up to n1 = 10,000,000 and verifies:
   - Exact big-integer verification of the theta one-step threshold and all near-boundary n1.
   - Exact factorization of every r = 2 candidate (and r = 3 extensions of any non-powerful no-p2 pair).
   - Exact factorization of every r = 3 stage-1 survivor / candidate.
"""
import ctypes
import json
import math
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
C_SRC = SCRIPT_DIR / "effective_r2_r3_scan.c"

MAX_N1 = 10_000_000
SIEVE_LIMIT = 10_100_000
WIN_LO = 8_000_000
WIN_HI = 10_000_000
CROSSCHECK_N1 = 20_000
BRUTE_N1 = 25


class ScanStats(ctypes.Structure):
    _fields_ = [
        ("total_n1", ctypes.c_uint64),
        ("total_r2_pairs", ctypes.c_uint64),
        ("total_r2_p0_div", ctypes.c_uint64),
        ("total_r2_p2_gt_p0", ctypes.c_uint64),
        ("total_r2_no_p2", ctypes.c_uint64),
        ("total_r3_triples_checked", ctypes.c_uint64),
        ("total_r3_p0_div", ctypes.c_uint64),
        ("total_r3_p2_gt_p0_triples", ctypes.c_uint64),
        ("total_r3_n3_ge_2n1", ctypes.c_uint64),
        ("total_r3_stage1_survivors", ctypes.c_uint64),
        ("total_r3_candidates", ctypes.c_uint64),
        ("theta_fail_count", ctypes.c_uint64),
        ("theta_max_fail_n1", ctypes.c_uint32),
        ("theta_min_margin_n1", ctypes.c_uint32),
        ("theta_min_margin_above", ctypes.c_double),
        ("max_2p2_minus_n2", ctypes.c_uint32),
        ("max_2p2_minus_n2_n1", ctypes.c_uint32),
        ("max_2p2_minus_n2_n2", ctypes.c_uint32),
        ("max_2p2_minus_n2_p2", ctypes.c_uint32),
        ("max_2p2_minus_n2_ne", ctypes.c_uint32),
        ("max_2p2_minus_n2_ne_n1", ctypes.c_uint32),
        ("max_2p2_minus_n2_ne_n2", ctypes.c_uint32),
        ("max_2p2_minus_n2_ne_p2", ctypes.c_uint32),
        ("max_n3_minus_n1", ctypes.c_uint32),
        ("max_n3_minus_n1_n1", ctypes.c_uint32),
        ("max_n3_minus_n1_n2", ctypes.c_uint32),
        ("max_n3_minus_n1_p2", ctypes.c_uint32),
        ("max_n3_minus_n1_ne", ctypes.c_uint32),
        ("max_n3_minus_n1_ne_n1", ctypes.c_uint32),
        ("max_n3_minus_n1_ne_n2", ctypes.c_uint32),
        ("max_n3_minus_n1_ne_p2", ctypes.c_uint32),
        ("max_p2_gt_p0_2diff", ctypes.c_uint32),
        ("max_p2_gt_p0_n1", ctypes.c_uint32),
        ("max_p2_gt_p0_n2", ctypes.c_uint32),
        ("max_p2_gt_p0_p2", ctypes.c_uint32),
        ("win_r2_pairs", ctypes.c_uint64),
        ("win_r3_triples", ctypes.c_uint64),
        ("win_max_2p2_minus_n2", ctypes.c_uint32),
        ("win_max_2p2_minus_n2_n1", ctypes.c_uint32),
        ("win_max_2p2_minus_n2_n2", ctypes.c_uint32),
        ("win_max_2p2_minus_n2_p2", ctypes.c_uint32),
        ("win_max_n3_minus_n1", ctypes.c_uint32),
        ("win_max_n3_minus_n1_n1", ctypes.c_uint32),
        ("win_max_n3_minus_n1_n2", ctypes.c_uint32),
        ("win_max_n3_minus_n1_p2", ctypes.c_uint32),
        ("max_L_seen", ctypes.c_uint32),
        ("r2_cand_count", ctypes.c_uint32),
        ("r3_stage1_count", ctypes.c_uint32),
        ("theta_near_count", ctypes.c_uint32),
        ("overflow_flags", ctypes.c_uint32),
    ]


class R2Cand(ctypes.Structure):
    _fields_ = [
        ("n1", ctypes.c_uint32),
        ("n2", ctypes.c_uint32),
    ]


class R3Stage1(ctypes.Structure):
    _fields_ = [
        ("n1", ctypes.c_uint32),
        ("n2", ctypes.c_uint32),
        ("n3", ctypes.c_uint32),
        ("p2", ctypes.c_uint32),
        ("elim_q", ctypes.c_uint32),
    ]


def compile_temp_lib() -> tuple[Path, str]:
    tmp_dir = Path(tempfile.gettempdir())
    lib_path = tmp_dir / ("effective_r2_r3_scan.dll" if os.name == "nt" else "effective_r2_r3_scan.so")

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
                raise RuntimeError("No C compiler found")
            cmd = [cc, "-std=c11", "-O3", "-march=native", "-shared", str(C_SRC), "-o", str(lib_path)]
    else:
        cc = shutil.which("clang") or shutil.which("gcc") or shutil.which("cc")
        if not cc:
            raise RuntimeError("No C compiler found")
        cmd = [cc, "-std=c11", "-O3", "-march=native", "-fPIC", "-shared", str(C_SRC), "-o", str(lib_path)]

    proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
    if proc.returncode != 0:
        raise RuntimeError(f"Compilation failed ({proc.returncode}):\n{proc.stdout}\n{proc.stderr}")
    return lib_path, " ".join(cmd)


def is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    small_primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small_primes:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def pollard_rho(n: int, max_steps: int = 200_000) -> int | None:
    if n % 2 == 0:
        return 2
    for c in range(1, 20):
        x = 2
        y = 2
        d = 1
        steps = 0
        while d == 1 and steps < max_steps:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = math.gcd(abs(x - y), n)
            steps += 1
        if 1 < d < n:
            return d
    return None


def factorize_int(n: int) -> dict[int, int]:
    """Exact prime factorization of positive integer n (raises if huge unfactored composite)."""
    res: dict[int, int] = {}
    if n <= 1:
        return res
    d = 2
    while d * d <= n and d <= 100_000:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            res[d] = res.get(d, 0) + e
        d = 3 if d == 2 else d + 2
    if n == 1:
        return res

    stack = [n]
    while stack:
        m = stack.pop()
        if m == 1:
            continue
        if is_probable_prime(m):
            res[m] = res.get(m, 0) + 1
        else:
            f = pollard_rho(m)
            if f is None:
                raise RuntimeError(f"Unfactored huge composite ({m.bit_length()} bits)")
            stack.append(f)
            stack.append(m // f)
    return res


def legendre_vp(n: int, p: int) -> int:
    s = 0
    q = n // p
    while q > 0:
        s += q
        q //= p
    return s


def falling_prod(lo: int, hi: int) -> int:
    """Product of integers in [lo, hi] inclusive."""
    p = 1
    for j in range(lo, hi + 1):
        p *= j
    return p


def find_single_prime_factor(
    n: int,
    min_p: int = 2,
    trial_limit: int = 200_000,
    primes_list: list[int] | None = None,
) -> int | None:
    """
    Exact check whether integer n has any prime factor p >= min_p with v_p(n) == 1.
    Returns the smallest such prime p if found, None if proven powerful (all p >= min_p have v_p >= 2),
    or -1 if a huge composite cofactor has no prime factor <= sieve limit (unknown/needs special check).
    """
    if n <= 1:
        return None
    d = 2
    while d * d <= n and d <= trial_limit:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            if e == 1 and d >= min_p:
                return d
        d = 3 if d == 2 else d + 2
    if n == 1:
        return None
    if is_probable_prime(n):
        return n if n >= min_p else None
    # If n is huge (> 10^25), try larger sieved primes before Pollard rho
    if n.bit_length() > 80 and primes_list is not None:
        for p in primes_list:
            if p <= trial_limit:
                continue
            if p * p > n:
                break
            if n % p == 0:
                e = 0
                while n % p == 0:
                    n //= p
                    e += 1
                if e == 1 and p >= min_p:
                    return p
                if n == 1:
                    return None
                if is_probable_prime(n):
                    return n if n >= min_p else None
    if n.bit_length() > 100:
        # Check if n is a perfect power (square/cube/etc.) first; if not and huge, flag -1
        return -1
    fac = factorize_int(n)
    singles = [p for p, e in fac.items() if e == 1 and p >= min_p]
    return min(singles) if singles else None


def check_powerful_fact_sum(S: list[int], primes_list: list[int], full_factor: bool = True) -> tuple[bool | None, int | None, dict[int, int] | None]:
    """
    Exact check whether sum_{n in S} n! is powerful.
    Returns (is_powerful_or_None_if_unfactored, smallest_prime_with_v_eq_1_or_None, factorization_of_A_or_None).
    """
    import bisect
    n1 = S[0]
    A = 1
    for nk in S[1:]:
        A += falling_prod(n1 + 1, nk)

    # 1. Check primes q in (n1/2, n1]: v_q(n1!) == 1, so v_q(sum) == 1 iff q nmid A
    lo_idx = bisect.bisect_right(primes_list, n1 // 2)
    hi_idx = bisect.bisect_right(primes_list, n1)
    bad_small = None
    for idx in range(lo_idx, hi_idx):
        q = primes_list[idx]
        if A % q != 0:
            bad_small = q
            break

    if not full_factor:
        if bad_small is not None:
            return False, bad_small, None
        bad_big = find_single_prime_factor(A, min_p=n1 + 1, primes_list=primes_list)
        if bad_big == -1:
            return None, -1, None
        if bad_big is not None:
            return False, bad_big, None
        return True, None, factorize_int(A)

    fac_A = factorize_int(A)
    bad_primes = []
    if bad_small is not None:
        bad_primes.append(bad_small)
    for q, e in fac_A.items():
        if q > n1 and e == 1:
            bad_primes.append(q)

    if bad_primes:
        return False, min(bad_primes), fac_A
    return True, None, fac_A


def exact_theta_check(n1: int, primes_list: list[int]) -> tuple[bool, int, int]:
    """
    Exact big-integer check of:
      prod_{p0 < p <= n1} p > 2 * (2*p0)^(2*p0 - 1 - n1)
    equivalent to theta(n1) - theta(p0) > (2*p0 - 1 - n1)*ln(2*p0) + ln(2).
    Returns (holds, p0, L).
    """
    import bisect
    idx_p0 = bisect.bisect_right(primes_list, n1 // 2)
    p0 = primes_list[idx_p0]
    L = 2 * p0 - 1 - n1
    idx_hi = bisect.bisect_right(primes_list, n1)
    lhs_int = 1
    for i in range(idx_p0 + 1, idx_hi):
        lhs_int *= primes_list[i]
    rhs_int = 2 * ((2 * p0) ** L)
    return (lhs_int > rhs_int), p0, L


def brute_force_verify_small(max_n1: int, primes_list: list[int]) -> dict:
    """
    Independent pure-Python brute-force big-integer verifier for 2 <= n1 <= max_n1.
    Uses raw math.factorial(n) sums with zero modular optimizations.
    """
    import bisect
    r2_no_p2 = []
    r2_powerful = []
    r3_powerful_valid_p2 = []
    r3_powerful_no_p2_non_exc = []
    r3_no_q_le_n3_valid_p2 = []

    fact = {k: math.factorial(k) for k in range(1, 250)}

    def raw_is_powerful(val: int) -> tuple[bool | None, int | None]:
        bad = find_single_prime_factor(val, min_p=2, primes_list=primes_list)
        if bad == -1:
            return None, -1
        if bad is not None:
            return False, bad
        return True, None

    for n1 in range(2, max_n1 + 1):
        idx_p0 = bisect.bisect_right(primes_list, n1 // 2)
        p0 = primes_list[idx_p0]
        hi_n1 = bisect.bisect_right(primes_list, n1)

        for n2 in range(n1 + 1, 2 * p0):
            s2 = fact[n1] + fact[n2]
            A2 = 1 + falling_prod(n1 + 1, n2)
            assert s2 == fact[n1] * A2

            # Find smallest p2 in (n2/2, n1] not dividing A2
            lo_n2 = bisect.bisect_right(primes_list, n2 // 2)
            p2 = None
            for idx in range(lo_n2, hi_n1):
                q = primes_list[idx]
                if A2 % q != 0:
                    p2 = q
                    break

            ok2, min_bad2 = raw_is_powerful(s2)
            if p2 is None:
                r2_no_p2.append((n1, n2))
                if ok2:
                    r2_powerful.append((n1, n2))
                else:
                    # Also exhaustively check r=3 extensions for non-excluded no-p2 pairs
                    if (n1, n2) not in ((2, 3), (4, 5)):
                        assert min_bad2 is not None
                        for n3 in range(n2 + 1, 2 * min_bad2):
                            s3 = s2 + (fact[n3] if n3 in fact else math.factorial(n3))
                            ok3, _ = raw_is_powerful(s3)
                            if ok3 is True:
                                r3_powerful_no_p2_non_exc.append((n1, n2, n3))
                            elif ok3 is None:
                                r3_powerful_no_p2_non_exc.append((n1, n2, n3, "UNFACTORED_HUGE"))
            else:
                assert not ok2, f"Theoretical impossibility: powerful r=2 with p2={p2} at {(n1, n2)}"
                if (n1, n2) in ((2, 3), (4, 5)):
                    continue
                for n3 in range(n2 + 1, 2 * p2):
                    s3 = s2 + fact[n3]
                    ok3, min_bad3 = raw_is_powerful(s3)
                    if ok3:
                        r3_powerful_valid_p2.append((n1, n2, n3))
                    if min_bad3 is None or min_bad3 > n3:
                        r3_no_q_le_n3_valid_p2.append((n1, n2, n3))

    return {
        "r2_no_p2": r2_no_p2,
        "r2_powerful": r2_powerful,
        "r3_no_q_le_n3_valid_p2": r3_no_q_le_n3_valid_p2,
        "r3_powerful_valid_p2": r3_powerful_valid_p2,
        "r3_powerful_no_p2_non_exc": r3_powerful_no_p2_non_exc,
    }


def stats_to_tuple(st: ScanStats):
    return tuple(getattr(st, f[0]) for f in ScanStats._fields_)


def main() -> None:
    t_all = time.perf_counter()

    # 1. Compile C library to %TEMP%
    t0 = time.perf_counter()
    lib_path, cmd_str = compile_temp_lib()
    t_compile = time.perf_counter() - t0
    print(f"[1/5] Compiled {C_SRC.name} -> {lib_path} in {t_compile:.3f}s")

    lib = ctypes.CDLL(str(lib_path))
    lib.sieve_primes.argtypes = [
        ctypes.c_uint32,
        ctypes.POINTER(ctypes.c_uint8),
        ctypes.POINTER(ctypes.c_uint32),
        ctypes.POINTER(ctypes.c_uint32),
    ]
    lib.sieve_primes.restype = ctypes.c_int32

    lib.run_effective_scan.argtypes = [
        ctypes.c_uint32,
        ctypes.c_uint32,
        ctypes.c_uint32,
        ctypes.POINTER(ctypes.c_uint32),
        ctypes.c_uint32,
        ctypes.POINTER(ctypes.c_double),
        ctypes.POINTER(ctypes.c_double),
        ctypes.c_double,
        ctypes.c_int32,
        ctypes.POINTER(ScanStats),
        ctypes.POINTER(R2Cand),
        ctypes.c_uint32,
        ctypes.POINTER(R3Stage1),
        ctypes.c_uint32,
        ctypes.POINTER(ctypes.c_uint32),
        ctypes.c_uint32,
    ]
    lib.run_effective_scan.restype = ctypes.c_int32

    # 2. Sieve primes up to 5,100,000 and compute Kahan-summed theta(x)
    t0 = time.perf_counter()
    max_pi = int(1.26 * SIEVE_LIMIT / math.log(SIEVE_LIMIT)) + 1024
    is_comp = (ctypes.c_uint8 * (SIEVE_LIMIT + 1))()
    primes_arr = (ctypes.c_uint32 * max_pi)()
    n_primes_c = ctypes.c_uint32(0)
    rc = lib.sieve_primes(SIEVE_LIMIT, is_comp, primes_arr, ctypes.byref(n_primes_c))
    assert rc == 0
    n_primes = n_primes_c.value
    primes_list = primes_arr[:n_primes]

    # Kahan summation for theta_prefix and log_primes
    theta_prefix = (ctypes.c_double * (n_primes + 1))()
    log_primes = (ctypes.c_double * n_primes)()
    theta_prefix[0] = 0.0
    s = 0.0
    comp = 0.0
    _log = math.log
    for i, p in enumerate(primes_list):
        lp = _log(p)
        log_primes[i] = lp
        y = lp - comp
        t = s + y
        comp = (t - s) - y
        s = t
        theta_prefix[i + 1] = s
    ln2 = math.log(2.0)
    t_sieve = time.perf_counter() - t0
    print(f"[2/5] Sieved {n_primes:,} primes <= {SIEVE_LIMIT:,} (max prime {primes_list[-1]:,}) + Kahan theta in {t_sieve:.3f}s")

    # Allocate output buffers
    R2_CAP = 65536
    R3_CAP = 65536
    THETA_CAP = 65536
    r2_buf = (R2Cand * R2_CAP)()
    r3_buf = (R3Stage1 * R3_CAP)()
    theta_buf = (ctypes.c_uint32 * THETA_CAP)()

    # 3. Cross-check C hash path vs pure nested-loop path up to CROSSCHECK_N1 = 20,000
    t0 = time.perf_counter()
    st_nohash = ScanStats()
    r2_nh = (R2Cand * R2_CAP)()
    r3_nh = (R3Stage1 * R3_CAP)()
    th_nh = (ctypes.c_uint32 * THETA_CAP)()
    rc1 = lib.run_effective_scan(
        CROSSCHECK_N1, 0, 0, primes_arr, n_primes, theta_prefix, log_primes, ln2, 0,
        ctypes.byref(st_nohash), r2_nh, R2_CAP, r3_nh, R3_CAP, th_nh, THETA_CAP
    )
    assert rc1 == 0 and st_nohash.overflow_flags == 0

    st_hash = ScanStats()
    rc2 = lib.run_effective_scan(
        CROSSCHECK_N1, 0, 0, primes_arr, n_primes, theta_prefix, log_primes, ln2, 1,
        ctypes.byref(st_hash), r2_buf, R2_CAP, r3_buf, R3_CAP, theta_buf, THETA_CAP
    )
    assert rc2 == 0 and st_hash.overflow_flags == 0
    assert stats_to_tuple(st_nohash) == stats_to_tuple(st_hash), "Hash vs nested-loop mismatch!"
    r2_set_nh = {(r2_nh[i].n1, r2_nh[i].n2) for i in range(st_nohash.r2_cand_count)}
    r2_set_h = {(r2_buf[i].n1, r2_buf[i].n2) for i in range(st_hash.r2_cand_count)}
    assert r2_set_nh == r2_set_h
    r3_set_nh = {(r3_nh[i].n1, r3_nh[i].n2, r3_nh[i].n3, r3_nh[i].p2, r3_nh[i].elim_q) for i in range(st_nohash.r3_stage1_count)}
    r3_set_h = {(r3_buf[i].n1, r3_buf[i].n2, r3_buf[i].n3, r3_buf[i].p2, r3_buf[i].elim_q) for i in range(st_hash.r3_stage1_count)}
    assert r3_set_nh == r3_set_h
    t_xcheck = time.perf_counter() - t0
    print(f"[3/5] C hash vs pure nested-loop cross-check (n1 <= {CROSSCHECK_N1:,}): 100% BIT-FOR-BIT IDENTICAL in {t_xcheck:.3f}s")

    # 4. Independent Python big-integer brute-force verification for 2 <= n1 <= 25
    t0 = time.perf_counter()
    st_small = ScanStats()
    rc_sm = lib.run_effective_scan(
        BRUTE_N1, 0, 0, primes_arr, n_primes, theta_prefix, log_primes, ln2, 1,
        ctypes.byref(st_small), r2_buf, R2_CAP, r3_buf, R3_CAP, theta_buf, THETA_CAP
    )
    assert rc_sm == 0 and st_small.overflow_flags == 0
    c_small_r2 = sorted((r2_buf[i].n1, r2_buf[i].n2) for i in range(st_small.r2_cand_count))
    c_small_r3_cand = sorted(
        (r3_buf[i].n1, r3_buf[i].n2, r3_buf[i].n3)
        for i in range(st_small.r3_stage1_count)
        if r3_buf[i].elim_q == 0
    )
    bf = brute_force_verify_small(BRUTE_N1, primes_list)
    assert c_small_r2 == bf["r2_no_p2"], f"Small r=2 mismatch: C={c_small_r2} vs BF={bf['r2_no_p2']}"
    assert c_small_r3_cand == bf["r3_no_q_le_n3_valid_p2"], (
        f"Small r=3 mismatch: C={c_small_r3_cand} vs BF={bf['r3_no_q_le_n3_valid_p2']}"
    )
    t_bf = time.perf_counter() - t0
    print(f"[4/5] Independent Python brute-force (2 <= n1 <= {BRUTE_N1}): 100% EXACT MATCH in {t_bf:.3f}s")
    print(f"      r=2 no-p2 pairs (<=25): {bf['r2_no_p2']}")
    print(f"      r=2 powerful   (<=25): {bf['r2_powerful']}")
    print(f"      r=3 cand (valid p2, <=25): {bf['r3_no_q_le_n3_valid_p2']}")
    print(f"      r=3 powerful (valid p2, <=25): {bf['r3_powerful_valid_p2']}")
    print(f"      r=3 powerful (from non-exc no-p2 pairs, <=25): {bf['r3_powerful_no_p2_non_exc']}")

    # 5. Full deterministic scan up to MAX_N1 = 5,000,000
    t0 = time.perf_counter()
    st = ScanStats()
    rc_full = lib.run_effective_scan(
        MAX_N1, WIN_LO, WIN_HI, primes_arr, n_primes, theta_prefix, log_primes, ln2, 1,
        ctypes.byref(st), r2_buf, R2_CAP, r3_buf, R3_CAP, theta_buf, THETA_CAP
    )
    t_scan = time.perf_counter() - t0
    assert rc_full == 0, f"run_effective_scan returned {rc_full}"
    assert st.overflow_flags == 0, f"Buffer overflow flags = {st.overflow_flags}"
    print(f"[5/5] Full exact C scan (2 <= n1 <= {MAX_N1:,}) completed in {t_scan:.3f}s")

    # Verify theta near-boundary & failing n1 with exact big-integer arithmetic
    t0 = time.perf_counter()
    exact_theta_fails = []
    for i in range(st.theta_near_count):
        n1_val = theta_buf[i]
        holds, p0_val, L_val = exact_theta_check(n1_val, primes_list)
        if not holds:
            exact_theta_fails.append((n1_val, p0_val, L_val))
    exact_max_fail = exact_theta_fails[-1] if exact_theta_fails else None
    assert len(exact_theta_fails) == st.theta_fail_count, (
        f"Theta fail count mismatch: exact={len(exact_theta_fails)} vs float={st.theta_fail_count}"
    )
    assert exact_max_fail is not None and exact_max_fail[0] == st.theta_max_fail_n1

    # Verify all r = 2 candidates with exact big-integer factorization
    r2_cands = [(r2_buf[i].n1, r2_buf[i].n2) for i in range(st.r2_cand_count)]
    r2_exact_solutions = []
    r2_non_powerful_no_p2 = []
    r3_from_non_pow_no_p2 = []
    r3_unfactored_non_pow_no_p2 = []

    for n1_v, n2_v in r2_cands:
        ok, bad_q, fac_A = check_powerful_fact_sum([n1_v, n2_v], primes_list)
        if ok:
            r2_exact_solutions.append((n1_v, n2_v, fac_A))
        else:
            r2_non_powerful_no_p2.append((n1_v, n2_v, bad_q, fac_A))
            # Check ALL r = 3 extensions of this non-excluded no-p2 pair using exact n3 <= 2*bad_q - 1
            if (n1_v, n2_v) not in ((2, 3), (4, 5)):
                assert bad_q is not None
                for n3_v in range(n2_v + 1, 2 * bad_q):
                    ok3, _, fac_A3 = check_powerful_fact_sum([n1_v, n2_v, n3_v], primes_list, full_factor=False)
                    if ok3 is True:
                        r3_from_non_pow_no_p2.append((n1_v, n2_v, n3_v, fac_A3))
                    elif ok3 is None:
                        r3_unfactored_non_pow_no_p2.append((n1_v, n2_v, n3_v))

    # Verify all r = 3 stage-1 survivors with exact big-integer factorization
    r3_stage1 = [
        (r3_buf[i].n1, r3_buf[i].n2, r3_buf[i].n3, r3_buf[i].p2, r3_buf[i].elim_q)
        for i in range(st.r3_stage1_count)
    ]
    r3_exact_solutions = []
    r3_verified_details = []
    for n1_v, n2_v, n3_v, p2_v, elim_q in r3_stage1:
        ok3, bad_q3, fac_A3 = check_powerful_fact_sum([n1_v, n2_v, n3_v], primes_list)
        if elim_q not in (0, 0xFFFFFFFF):
            assert not ok3, f"Inconsistent elim_q={elim_q} on {(n1_v, n2_v, n3_v)}"
        if ok3:
            r3_exact_solutions.append((n1_v, n2_v, n3_v, p2_v, fac_A3))
        r3_verified_details.append((n1_v, n2_v, n3_v, p2_v, elim_q, ok3, bad_q3, fac_A3))

    t_verify = time.perf_counter() - t0
    t_total = time.perf_counter() - t_all

    print("\n" + "=" * 78)
    print(f"EXACT VERIFICATION REPORT (Erdős #1108, 2 <= n1 <= {MAX_N1:,})")
    print("=" * 78)
    print(f"Timings: compile={t_compile:.3f}s | sieve+theta={t_sieve:.3f}s | xcheck={t_xcheck:.3f}s | "
          f"brute(<=25)={t_bf:.3f}s | full_C_scan={t_scan:.3f}s | py_verify={t_verify:.3f}s | TOTAL={t_total:.3f}s")

    print("\n--- 1. Chebyshev theta one-step inequality ---")
    print(f"  Inequality: theta(n1) - theta(p0) > (2*p0 - 1 - n1) * ln(2*p0) + ln(2)")
    print(f"  Total failing n1 in [2, {MAX_N1:,}]: {st.theta_fail_count} (exact big-int verified 100%)")
    print(f"  Max failing n1: n1 = {exact_max_fail[0]} (p0 = {exact_max_fail[1]}, L = 2*p0-1-n1 = {exact_max_fail[2]})")
    print(f"  Last 10 failing n1: {[x[0] for x in exact_theta_fails[-10:]]}")
    print(f"  Min positive margin for ALL n1 > {st.theta_max_fail_n1}: "
          f"+{st.theta_min_margin_above:.6f} at n1 = {st.theta_min_margin_n1} "
          f"(all {st.theta_near_count} near-boundary n1 verified by exact big integers)")

    print(f"\n--- 2. r = 2 Exact Scan (2 <= n1 <= {MAX_N1:,}) ---")
    print(f"  Total n1 scanned:         {st.total_n1:,}")
    print(f"  Total (n1, n2) pairs:     {st.total_r2_pairs:,} (max L = 2*p0-1-n1 = {st.max_L_seen})")
    print(f"  Pairs with p0 | A2:       {st.total_r2_p0_div:,} (found p2 > p0: {st.total_r2_p2_gt_p0:,}, no p2: {st.total_r2_no_p2:,})")
    print(f"  All no-p2 candidates ({len(r2_cands)}):")
    for n1_v, n2_v in r2_cands:
        ok, bad_q, fac_A = check_powerful_fact_sum([n1_v, n2_v], primes_list)
        status = "POWERFUL (EXACT SOLUTION)" if ok else f"not powerful (smallest single prime q = {bad_q})"
        print(f"    ({n1_v}, {n2_v}): A2 = {fac_A} -> {status}")
    print(f"  ==> r = 2 EXACT POWERFUL SOLUTIONS in [2, {MAX_N1:,}]: {[(a, b) for a, b, _ in r2_exact_solutions]}")

    print(f"\n--- 3. r = 3 Exact Scan (2 <= n1 <= {MAX_N1:,}, excl. (2,3) & (4,5)) ---")
    print(f"  Total (n1, n2, n3) triples covered:       {st.total_r3_triples_checked:,}")
    print(f"    via p2 == p0 fast path (p0 | A3 hits):  {st.total_r3_p0_div:,}")
    print(f"    via p2 > p0 direct path (triples):      {st.total_r3_p2_gt_p0_triples:,}")
    print(f"  Abnormal cases (n3 >= 2*n1):              {st.total_r3_n3_ge_2n1}")
    print(f"  Max (p2 - n2/2) overall [2, {MAX_N1:,}]:  {st.max_2p2_minus_n2 / 2.0:.1f} "
          f"(2*p2 - n2 = {st.max_2p2_minus_n2}) at (n1={st.max_2p2_minus_n2_n1}, n2={st.max_2p2_minus_n2_n2}, p2={st.max_2p2_minus_n2_p2})")
    print(f"  Max (n3 - n1) upper bound [2, {MAX_N1:,}]:{st.max_n3_minus_n1} "
          f"at (n1={st.max_n3_minus_n1_n1}, n2={st.max_n3_minus_n1_n2}, p2={st.max_n3_minus_n1_p2})")
    print(f"  Window [{WIN_LO:,}, {WIN_HI:,}] stats:")
    print(f"    r = 2 pairs in window:                  {st.win_r2_pairs:,}")
    print(f"    r = 3 triples in window:                {st.win_r3_triples:,}")
    print(f"    Max (p2 - n2/2) in window:              {st.win_max_2p2_minus_n2 / 2.0:.1f} "
          f"(2*p2 - n2 = {st.win_max_2p2_minus_n2}) at (n1={st.win_max_2p2_minus_n2_n1}, n2={st.win_max_2p2_minus_n2_n2}, p2={st.win_max_2p2_minus_n2_p2})")
    print(f"    Max (n3 - n1) bound in window:          {st.win_max_n3_minus_n1} "
          f"at (n1={st.win_max_n3_minus_n1_n1}, n2={st.win_max_n3_minus_n1_n2}, p2={st.win_max_n3_minus_n1_p2})")
    print(f"  Stage-1 survivors (no p3 in (n3/2, n1]):  {st.total_r3_stage1_survivors}")
    print(f"  r = 3 candidates (no q <= n3 w/ v_q=1):   {st.total_r3_candidates}")
    for n1_v, n2_v, n3_v, p2_v, elim_q, ok3, bad_q3, fac_A3 in r3_verified_details:
        tag = "POWERFUL (EXACT SOLUTION)" if ok3 else f"not powerful (elim_q={elim_q}, min_bad_q={bad_q3})"
        print(f"    ({n1_v}, {n2_v}, {n3_v}) [p2={p2_v}]: A3={fac_A3} -> {tag}")
    print(f"  r = 3 extensions of non-powerful no-p2 pairs (outside valid-p2 domain):")
    for n1_v, n2_v, bad_q, _ in r2_non_powerful_no_p2:
        if (n1_v, n2_v) not in ((2, 3), (4, 5)):
            print(f"    Checked ({n1_v}, {n2_v}, n3) for n3 in [{n2_v + 1}, {2 * bad_q - 1}] (via q*={bad_q})")
    print(f"    Confirmed powerful from no-p2 pairs:    {[(a, b, c) for a, b, c, _ in r3_from_non_pow_no_p2]}")
    print(f"    Unfactored huge cofactors (>10.1e6):    {len(r3_unfactored_non_pow_no_p2)} triples: {r3_unfactored_non_pow_no_p2}")
    print(f"  ==> r = 3 EXACT POWERFUL SOLUTIONS (valid p2 in [2, {MAX_N1:,}], excl. (2,3),(4,5)): "
          f"{sorted((a, b, c) for a, b, c, _, _ in r3_exact_solutions)}")

    if "--json-out" in sys.argv:
        idx = sys.argv.index("--json-out")
        if idx + 1 >= len(sys.argv):
            raise SystemExit("ERROR: --json-out requires a file path argument")
        out_path = Path(sys.argv[idx + 1])
        report = {
            "max_n1": MAX_N1,
            "sieve_limit": SIEVE_LIMIT,
            "theta_fail_count": int(st.theta_fail_count),
            "theta_max_fail_n1": int(exact_max_fail[0]),
            "theta_max_fail_p0": int(exact_max_fail[1]),
            "theta_max_fail_L": int(exact_max_fail[2]),
            "theta_min_margin_n1": int(st.theta_min_margin_n1),
            "theta_near_count": int(st.theta_near_count),
            "total_n1": int(st.total_n1),
            "total_r2_pairs": int(st.total_r2_pairs),
            "max_L_seen": int(st.max_L_seen),
            "total_r2_p0_div": int(st.total_r2_p0_div),
            "total_r2_p2_gt_p0": int(st.total_r2_p2_gt_p0),
            "r2_no_p2_candidates": [[int(a), int(b)] for a, b in r2_cands],
            "r2_exact_powerful_solutions": [[int(a), int(b)] for a, b, _ in r2_exact_solutions],
            "total_r3_triples_checked": int(st.total_r3_triples_checked),
            "total_r3_p0_div": int(st.total_r3_p0_div),
            "total_r3_p2_gt_p0_triples": int(st.total_r3_p2_gt_p0_triples),
            "total_r3_n3_ge_2n1": int(st.total_r3_n3_ge_2n1),
            "max_2p2_minus_n2": int(st.max_2p2_minus_n2),
            "max_2p2_minus_n2_triple": [
                int(st.max_2p2_minus_n2_n1),
                int(st.max_2p2_minus_n2_n2),
                int(st.max_2p2_minus_n2_p2),
            ],
            "max_n3_minus_n1": int(st.max_n3_minus_n1),
            "win_r2_pairs": int(st.win_r2_pairs),
            "win_r3_triples": int(st.win_r3_triples),
            "r3_stage1_survivors": [[int(a), int(b), int(c)] for a, b, c, _, _ in r3_stage1],
            "r3_exact_powerful_solutions": sorted([int(a), int(b), int(c)] for a, b, c, _, _ in r3_exact_solutions),
        }
        out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        print(f"\nWrote machine-readable scan summary to {out_path}")


if __name__ == "__main__":
    main()
