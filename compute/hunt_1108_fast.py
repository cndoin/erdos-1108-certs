#!/usr/bin/env python3
"""
High-Performance Zero-Silent-Failure Exact Searcher v3.2.1 (Final Release) for Erdős #1108.

v3.2.1 Final Release Polish:
1. Portable relative paths anchored to SCRIPT_DIR with `--out-dir` & `--dll-path` flags
   (zero hardcoded drive letters; runs on any Windows/Linux workstation).
2. Full end-to-end pipeline `--mode full` (and alias `--mode full_v32`):
   Executes N=1..19 regression -> Track 1 (1..t1_end) -> Track 2 (1..t2_end) ->
   strict `build_v32_final.assemble_release()` with SHA-256 provenance (never no-ops!).
3. Zero `assert`-only invariants: all validation and conservation checks raise explicit
   ValueError / RuntimeError even under `python -O`.
4. Paired with native C core v3.2.1 (`core_version == 321`, corrected 128-bit 5th root
   upper bound `50859008`, atomic `init_all()`, exact DFS tree conservation, and
   100% deterministic B = floor(S_N^(1/5)) engine for Track 2).
"""
import argparse
import ctypes
import json
import math
import os
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from sympy import factorint, primerange

SCRIPT_DIR = Path(__file__).resolve().parent
DEFAULT_DLL_PATH = SCRIPT_DIR / ("hunt_1108_core.dll" if os.name == "nt" else "hunt_1108_core.so")
EXPECTED_CORE_VERSION = 321
MAX_N_TRACK1 = 60
MAX_N_TRACK2 = 33
SW_DET_LIMIT = 3_317_044_064_679_887_385_961_981

ERR_NAMES = {
    0: "ERR_OK",
    -1: "ERR_NOT_INIT",
    -2: "ERR_BAD_N",
    -3: "ERR_BAD_PREFIX",
    -4: "ERR_OVERFLOW",
}

_FIRST_10000_PRIMES: list[int] | None = None


def _get_first_10000_primes() -> list[int]:
    global _FIRST_10000_PRIMES
    if _FIRST_10000_PRIMES is None:
        primes = list(primerange(2, 104730))
        if len(primes) != 10000:
            raise RuntimeError(f"Expected 10,000 primes below 104730, got {len(primes)}")
        _FIRST_10000_PRIMES = primes
    return _FIRST_10000_PRIMES


def expected_track1_prefix_len(N: int) -> int:
    return min(6 if N >= 20 else 0, N - 1)


def expected_track2_prefix_len(N: int) -> int:
    plen = 7 if N >= 20 else (5 if N >= 14 else 0)
    return min(plen, N - 1)


def load_core(call_init: bool = True, dll_path: Path | None = None):
    path = Path(dll_path) if dll_path is not None else DEFAULT_DLL_PATH
    if not path.exists():
        raise FileNotFoundError(f"Native C core library not found: {path}")
    lib = ctypes.CDLL(str(path))
    lib.get_core_version.argtypes = []
    lib.get_core_version.restype = ctypes.c_int32
    ver = lib.get_core_version()
    if ver != EXPECTED_CORE_VERSION:
        raise RuntimeError(f"DLL version mismatch: got {ver}, expected {EXPECTED_CORE_VERSION}")

    lib.init_all.argtypes = []
    lib.init_all.restype = ctypes.c_int32
    lib.test_icbrt_u128.argtypes = [ctypes.c_uint64, ctypes.c_uint64]
    lib.test_icbrt_u128.restype = ctypes.c_uint64
    lib.test_i5rt_u128.argtypes = [ctypes.c_uint64, ctypes.c_uint64]
    lib.test_i5rt_u128.restype = ctypes.c_uint64
    lib.test_leaf_powerful_b5.argtypes = [ctypes.c_uint64, ctypes.c_uint64, ctypes.c_int32]
    lib.test_leaf_powerful_b5.restype = ctypes.c_int32
    lib.get_chunk_prod.argtypes = [ctypes.c_int32]
    lib.get_chunk_prod.restype = ctypes.c_uint64
    lib.get_init_diagnostics.argtypes = [ctypes.c_int32]
    lib.get_init_diagnostics.restype = ctypes.c_uint64

    for fn in (
        lib.scan_squares_chunk,
        lib.scan_cubes_chunk,
        lib.scan_fifths_chunk,
        lib.scan_powerful_chunk,
    ):
        fn.argtypes = [
            ctypes.c_int,
            ctypes.c_int,
            ctypes.c_uint64,
            ctypes.POINTER(ctypes.c_uint64),
            ctypes.c_uint64,
            ctypes.POINTER(ctypes.c_uint64),
        ]
        fn.restype = ctypes.c_int32

    if call_init:
        rc = lib.init_all()
        if rc != 0:
            raise RuntimeError(f"C core init_all() failed with code {rc}")
    return lib


def validate_mask(mask: int, N: int, max_n: int = MAX_N_TRACK1) -> None:
    if not (1 <= N <= max_n):
        raise ValueError(f"Invalid N={N}, must satisfy 1 <= N <= {max_n}")
    if not isinstance(mask, int) or mask <= 0:
        raise ValueError(f"Invalid mask={mask} for N={N}: must be positive int")
    if (mask & 1) != 0:
        raise ValueError(f"Invalid mask={mask:#x} for N={N}: bit 0 must be 0 (0! excluded)")
    if (mask >> N) != 1:
        raise ValueError(f"Invalid mask={mask:#x} for N={N}: highest set bit must be exactly N={N}")


def verify_chunk_masks(
    masks: list[int], N: int, prefix_len: int, expected_pmask: int, max_n: int = MAX_N_TRACK1
) -> None:
    if len(masks) != len(set(masks)):
        raise ValueError(f"Duplicate mask inside chunk pmask={expected_pmask:#x} at N={N}")
    prefix_bitmask = ((1 << prefix_len) - 1) << 1 if prefix_len > 0 else 0
    for m in masks:
        validate_mask(m, N, max_n=max_n)
        if (m & prefix_bitmask) != expected_pmask:
            raise ValueError(
                f"Cross-chunk mask violation at N={N}: mask={m:#x} has prefix "
                f"{(m & prefix_bitmask):#x}, expected {expected_pmask:#x}"
            )


def assert_tree_conservation(
    label: str,
    N: int,
    num_chunks: int,
    nodes_visited: int,
    nodes_pruned: int,
    leaves_checked: int,
    nodes_forced: int,
    nodes_branched: int,
    leaves_rejected: int | None = None,
    survivors: int | None = None,
) -> None:
    """Strict DFS tree-conservation invariants (safe under python -O; raises RuntimeError)."""
    if any(
        x < 0
        for x in (num_chunks, nodes_visited, nodes_pruned, leaves_checked, nodes_forced, nodes_branched)
    ):
        raise RuntimeError(f"[{label} N={N}] Negative counter detected")
    if nodes_visited != nodes_pruned + leaves_checked + nodes_forced + nodes_branched:
        raise RuntimeError(
            f"[{label} N={N}] Node partition violation: visited={nodes_visited} != "
            f"pruned({nodes_pruned})+leaves({leaves_checked})+forced({nodes_forced})+branched({nodes_branched})"
        )
    if nodes_visited != num_chunks + nodes_forced + 2 * nodes_branched:
        raise RuntimeError(
            f"[{label} N={N}] Edge-node conservation violation: visited={nodes_visited} != "
            f"chunks({num_chunks})+forced({nodes_forced})+2*branched({nodes_branched})"
        )
    if leaves_rejected is not None and survivors is not None:
        if leaves_rejected < 0 or survivors < 0:
            raise RuntimeError(f"[{label} N={N}] Negative leaf counter detected")
        if leaves_checked != leaves_rejected + survivors:
            raise RuntimeError(
                f"[{label} N={N}] Leaf conservation violation: leaves={leaves_checked} != "
                f"rejected({leaves_rejected})+survivors({survivors})"
            )


def mask_to_subset(mask: int, N: int, max_n: int = MAX_N_TRACK1) -> list[int]:
    validate_mask(mask, N, max_n=max_n)
    res = []
    i = 1
    m = mask >> 1
    while m:
        if m & 1:
            res.append(i)
        m >>= 1
        i += 1
    if not res or res[-1] != N or res[0] < 1:
        raise RuntimeError(f"Decoded subset invariant failed for mask={mask:#x}, N={N}: {res}")
    return res


def _mr_check(n: int, bases: tuple[int, ...]) -> bool:
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in bases:
        a_mod = a % n
        if a_mod == 0:
            continue
        x = pow(a_mod, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def is_prime_deterministic(p: int) -> bool:
    if p < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)
    for sp in small:
        if p == sp:
            return True
        if p % sp == 0:
            return False
    if p < (1 << 64):
        return _mr_check(p, (2, 325, 9375, 28178, 450775, 9780504, 1795265022))
    if p < SW_DET_LIMIT:
        return _mr_check(p, small)

    if pow(2, p - 1, p) != 1:
        return False
    fac_pm1 = factorint(p - 1)
    prod = 1
    prime_qs = []
    for q, e in fac_pm1.items():
        if not is_prime_deterministic(q):
            raise RuntimeError(f"Pratt cert failed: factor {q} of {p}-1 is not prime")
        prod *= q ** e
        prime_qs.append(q)
    if prod != p - 1:
        raise RuntimeError(f"Pratt cert failed: product mismatch for {p}-1")
    for a in _get_first_10000_primes():
        if a >= p:
            break
        if pow(a, p - 1, p) != 1:
            return False
        if all(pow(a, (p - 1) // q, p) != 1 for q in prime_qs):
            return True
    raise RuntimeError(f"Prime {p} exceeds SW bound and no Pratt witness found in first 10,000 primes")


def exact_kth_root(n: int, k: int) -> int:
    if n < 2:
        return n
    lo = 1
    hi = 1 << ((n.bit_length() + k - 1) // k + 1)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid ** k <= n:
            lo = mid
        else:
            hi = mid - 1
    return lo


def is_factorial_sum_exact(val: int) -> list[int] | None:
    if val <= 0:
        return None
    rem = val
    subset = []
    d = 2
    while rem > 0:
        digit = rem % d
        if digit > 1:
            return None
        if digit == 1:
            subset.append(d - 1)
        rem //= d
        d += 1
    if sum(math.factorial(i) for i in subset) != val:
        raise RuntimeError(f"Factorial-base reconstruction mismatch for val={val}")
    return subset


def scan_higher_powers_exact(N: int, min_prime_k: int = 7) -> tuple[list[dict], int]:
    low = math.factorial(N)
    high = sum(math.factorial(i) for i in range(1, N + 1))
    max_k = high.bit_length()
    hits = []
    candidates_checked = 0
    for k in primerange(min_prime_k, max_k + 1):
        m_lo = exact_kth_root(low, k)
        if m_lo ** k < low:
            m_lo += 1
        m_hi = exact_kth_root(high, k)
        if m_hi < m_lo:
            continue
        candidates_checked += (m_hi - m_lo + 1)
        for m in range(m_lo, m_hi + 1):
            val = m ** k
            sub = is_factorial_sum_exact(val)
            if sub is not None and sub[-1] == N:
                hits.append({"subset": sub, "value": str(val), "base": m, "exp": k})
    return hits, candidates_checked


def verify_powerful_exact(val: int, N: int | None = None) -> tuple[bool, dict[int, int]]:
    if val <= 1:
        return True, {}
    fac = factorint(val)
    prod = 1
    for p, e in fac.items():
        if not is_prime_deterministic(p):
            raise RuntimeError(f"Deterministic primality check failed for factor {p} of {val}!")
        prod *= p ** e
    if prod != val:
        raise RuntimeError(f"Factorization product mismatch for {val}!")
    is_pw = all(e >= 2 for e in fac.values())
    if N is not None and is_pw:
        sn = sum(math.factorial(i) for i in range(1, N + 1))
        b = exact_kth_root(sn, 5)
        if not (b ** 5 <= sn < (b + 1) ** 5):
            raise RuntimeError(f"Exact 5th root invariant failed for S_{N}")
        rem = val
        for p, e in fac.items():
            if p <= b:
                if e < 2:
                    raise RuntimeError(f"Unexpected exponent {e} < 2 for powerful number {val}")
                rem //= p ** e
        sr = math.isqrt(rem)
        cr = exact_kth_root(rem, 3)
        if not (sr * sr == rem or cr ** 3 == rem):
            raise RuntimeError(f"B5 theorem cross-check failed for val={val}, rem={rem}")
    return is_pw, fac


def _run_c_chunks_parallel(
    c_fn, label: str, N: int, max_n: int, eff_plen: int, max_buf_per_chunk: int, workers: int
):
    if not (1 <= N <= max_n):
        raise ValueError(f"N={N} out of valid range [1, {max_n}]")
    if not (0 <= eff_plen < N):
        raise ValueError(f"eff_plen={eff_plen} invalid for N={N}")
    n_chunks = 1 << eff_plen

    def worker(chunk_idx: int):
        pmask = chunk_idx << 1
        buf = (ctypes.c_uint64 * max_buf_per_chunk)()
        stats = (ctypes.c_uint64 * 8)()
        rc = c_fn(N, eff_plen, pmask, buf, max_buf_per_chunk, stats)
        if rc != 0:
            raise RuntimeError(f"C core error {rc} ({ERR_NAMES.get(rc, 'UNKNOWN')}) at N={N}, pmask={pmask:#x}")
        cnt = int(stats[3])
        masks = [int(buf[i]) for i in range(cnt)]
        verify_chunk_masks(masks, N, eff_plen, pmask, max_n=max_n)
        st = [int(stats[i]) for i in range(7)]
        assert_tree_conservation(
            f"{label}:chunk{chunk_idx}", N, 1,
            st[0], st[1], st[2], st[5], st[6],
            leaves_rejected=st[4], survivors=st[3],
        )
        return masks, st

    all_masks = []
    tot_stats = [0] * 7
    if n_chunks == 1 or workers <= 1:
        for ci in range(n_chunks):
            ms, st = worker(ci)
            all_masks.extend(ms)
            for j in range(7):
                tot_stats[j] += st[j]
    else:
        with ThreadPoolExecutor(max_workers=workers) as ex:
            for ms, st in ex.map(worker, range(n_chunks)):
                all_masks.extend(ms)
                for j in range(7):
                    tot_stats[j] += st[j]

    if len(all_masks) != len(set(all_masks)):
        raise RuntimeError(f"Cross-chunk duplicate masks detected at {label} N={N}!")
    assert_tree_conservation(
        label, N, n_chunks,
        tot_stats[0], tot_stats[1], tot_stats[2], tot_stats[5], tot_stats[6],
        leaves_rejected=tot_stats[4], survivors=len(all_masks),
    )
    return all_masks, tot_stats, n_chunks


def _verify_mask_worker(args: tuple[int, int]) -> tuple[bool, list[int], str, dict[str, int]]:
    mask, N = args
    validate_mask(mask, N, max_n=MAX_N_TRACK2)
    sub = mask_to_subset(mask, N, max_n=MAX_N_TRACK2)
    val = sum(math.factorial(x) for x in sub)
    ok, fac = verify_powerful_exact(val, N=N)
    return ok, sub, str(val), ({str(p): e for p, e in sorted(fac.items())} if ok else {})


def run_track1_for_N(lib, N: int, workers: int = 16) -> dict:
    t0 = time.time()
    eff_plen = expected_track1_prefix_len(N)

    sq_masks, st_sq, nc_sq = _run_c_chunks_parallel(
        lib.scan_squares_chunk, "T1_sq", N, MAX_N_TRACK1, eff_plen, 200_000, workers
    )
    sq_hits = []
    for m in sq_masks:
        sub = mask_to_subset(m, N)
        val = sum(math.factorial(x) for x in sub)
        rt = math.isqrt(val)
        if rt * rt == val:
            sq_hits.append({"subset": sub, "value": str(val), "base": rt, "exp": 2})

    cb_masks, st_cb, nc_cb = _run_c_chunks_parallel(
        lib.scan_cubes_chunk, "T1_cb", N, MAX_N_TRACK1, eff_plen, 200_000, workers
    )
    cb_hits = []
    for m in cb_masks:
        sub = mask_to_subset(m, N)
        val = sum(math.factorial(x) for x in sub)
        rt = exact_kth_root(val, 3)
        if rt ** 3 == val:
            cb_hits.append({"subset": sub, "value": str(val), "base": rt, "exp": 3})

    r5_masks, st_r5, nc_r5 = _run_c_chunks_parallel(
        lib.scan_fifths_chunk, "T1_r5", N, MAX_N_TRACK1, eff_plen, 200_000, workers
    )
    r5_hits = []
    for m in r5_masks:
        sub = mask_to_subset(m, N)
        val = sum(math.factorial(x) for x in sub)
        rt = exact_kth_root(val, 5)
        if rt ** 5 == val:
            r5_hits.append({"subset": sub, "value": str(val), "base": rt, "exp": 5})

    hi_hits, hi_checked = scan_higher_powers_exact(N, min_prime_k=7)

    by_sub = {}
    for h in sq_hits + cb_hits + r5_hits + hi_hits:
        key = tuple(h["subset"])
        if key not in by_sub:
            by_sub[key] = h

    return {
        "N": N,
        "core_version": EXPECTED_CORE_VERSION,
        "num_chunks": nc_sq,
        "elapsed_sec": round(time.time() - t0, 4),
        "squares": {
            "nodes_visited": st_sq[0],
            "nodes_pruned": st_sq[1],
            "leaves_checked": st_sq[2],
            "leaves_rejected_in_c": st_sq[4],
            "survivors_py": len(sq_masks),
            "nodes_forced": st_sq[5],
            "nodes_branched": st_sq[6],
        },
        "cubes": {
            "nodes_visited": st_cb[0],
            "nodes_pruned": st_cb[1],
            "leaves_checked": st_cb[2],
            "leaves_rejected_in_c": st_cb[4],
            "survivors_py": len(cb_masks),
            "nodes_forced": st_cb[5],
            "nodes_branched": st_cb[6],
        },
        "fifths": {
            "nodes_visited": st_r5[0],
            "nodes_pruned": st_r5[1],
            "leaves_checked": st_r5[2],
            "leaves_rejected_in_c": st_r5[4],
            "survivors_py": len(r5_masks),
            "nodes_forced": st_r5[5],
            "nodes_branched": st_r5[6],
        },
        "k_ge_7_checked": hi_checked,
        "hits": list(by_sub.values()),
    }


def run_track2_for_N(lib, N: int, workers: int = 24) -> dict:
    t0 = time.time()
    eff_plen = expected_track2_prefix_len(N)

    t_c0 = time.time()
    masks, st, n_chunks = _run_c_chunks_parallel(
        lib.scan_powerful_chunk, "T2_pw", N, MAX_N_TRACK2, eff_plen, 500_000, workers
    )
    t_c = time.time() - t_c0

    hits = []
    failures = 0
    for m in masks:
        ok, sub, val_str, fac_str = _verify_mask_worker((m, N))
        if ok:
            hits.append({"subset": sub, "value": val_str, "factors": fac_str})
        else:
            failures += 1

    # The C prime sieve covers the complete fifth-root bound through N=29.
    if N <= 29 and failures != 0:
        raise RuntimeError(f"Track 2 N={N}: {failures} C survivor(s) failed powerful verification")

    b5_val = int(lib.get_init_diagnostics(100 + N))
    rec = {
        "N": N,
        "core_version": EXPECTED_CORE_VERSION,
        "num_chunks": n_chunks,
        "b5_bound": b5_val,
        "elapsed_sec": round(time.time() - t0, 4),
        "c_sieve_sec": round(t_c, 4),
        "nodes_visited": st[0],
        "nodes_pruned": st[1],
        "leaves_checked": st[2],
        "leaves_provably_rejected_in_c": st[4],
        "survivors_sent_to_python": len(masks),
        "nodes_forced": st[5],
        "nodes_branched": st[6],
        "unexpected_verification_failures": failures if N <= 29 else 0,
        "expected_python_filtered": failures if N >= 30 else 0,
        "verification_failures": failures if N <= 29 else 0,
        "hits": hits,
    }
    assert_tree_conservation(
        "T2_final", N, n_chunks,
        rec["nodes_visited"], rec["nodes_pruned"], rec["leaves_checked"],
        rec["nodes_forced"], rec["nodes_branched"],
        leaves_rejected=rec["leaves_provably_rejected_in_c"],
        survivors=rec["survivors_sent_to_python"],
    )
    return rec


def run_regression(lib, out_dir: Path, workers: int) -> dict:
    t0 = time.time()
    t1_hits, t2_hits = [], []
    total_failures = 0
    for N in range(1, 20):
        r1 = run_track1_for_N(lib, N, workers=workers)
        r2 = run_track2_for_N(lib, N, workers=workers)
        t1_hits.extend(r1["hits"])
        t2_hits.extend(r2["hits"])
        total_failures += r2["verification_failures"]

    max_val = max(int(h["value"]) for h in t2_hits)
    passed = (
        len(t2_hits) == 26
        and len(t1_hits) == 19
        and total_failures == 0
        and max_val == 1401602635449
    )
    res = {
        "mode": "regression_N_1_to_19_v321",
        "core_version": EXPECTED_CORE_VERSION,
        "elapsed_sec": round(time.time() - t0, 4),
        "perfect_power_count": len(t1_hits),
        "powerful_count": len(t2_hits),
        "verification_failures": total_failures,
        "max_value": str(max_val),
        "regression_passed": passed,
    }
    out_p = out_dir / "result_1108_v321_regression.json"
    out_p.write_text(json.dumps(res, indent=2), encoding="utf-8")
    if not passed:
        raise RuntimeError(f"Regression check FAILED: {res}")
    return res


def run_track1_range(lib, start_n: int, end_n: int, time_limit: float, workers: int, out_dir: Path, *, allow_partial: bool = False) -> dict:
    if not 1 <= start_n <= end_n <= MAX_N_TRACK1:
        raise ValueError(f"Track 1 invalid requested range {start_n}..{end_n}")
    t0 = time.monotonic()
    per_n, all_hits = [], []
    out_p = out_dir / "result_1108_v321_track1.json"

    def save(reason: str) -> None:
        out = {
            "core_version": EXPECTED_CORE_VERSION,
            "track": "track1_perfect_powers_v321",
            "requested_range": [start_n, end_n],
            "completed_range": [start_n, per_n[-1]["N"]] if per_n else [],
            "complete": reason == "completed",
            "stop_reason": reason,
            "total_elapsed_sec": round(time.monotonic() - t0, 3),
            "new_hits_ge_16": [h for h in all_hits if h["subset"][-1] >= 16],
            "all_hits": all_hits,
            "per_n": per_n,
        }
        out_p.write_text(json.dumps(out, indent=2), encoding="utf-8")

    print(f"=== TRACK 1 v3.2.1 (Single-Version Run, {workers} threads): N={start_n}..{end_n} ===", flush=True)
    for N in range(start_n, end_n + 1):
        if time.monotonic() - t0 >= time_limit:
            print(f"[TIME LIMIT] Stopping Track 1 before N={N}", flush=True)
            save("time_limit")
            if not allow_partial:
                raise RuntimeError(f"Time limit before N={N}")
            break
        r = run_track1_for_N(lib, N, workers=workers)
        per_n.append(r)
        all_hits.extend(r["hits"])
        print(
            f"[T1v321 DONE] N={N:2d} | sq_lf={r['squares']['leaves_checked']:>10,d}(py:{r['squares']['survivors_py']:>4d}) | "
            f"cb_lf={r['cubes']['leaves_checked']:>10,d}(py:{r['cubes']['survivors_py']:>4d}) | "
            f"r5_lf={r['fifths']['leaves_checked']:>10,d}(py:{r['fifths']['survivors_py']:>3d}) | "
            f"k>=7:{r['k_ge_7_checked']:>6,d} | hits={len(r['hits'])} | {r['elapsed_sec']:.2f}s",
            flush=True,
        )
        for h in r["hits"]:
            if N >= 16:
                print(f"!!! NEW POWER SOLUTION AT N={N}: {h} !!!", flush=True)
        save("completed" if N == end_n else "in_progress")
    return json.loads(out_p.read_text(encoding="utf-8"))


def run_track2_range(lib, start_n: int, end_n: int, time_limit: float, workers: int, out_dir: Path, *, allow_partial: bool = False) -> dict:
    if not 1 <= start_n <= end_n <= MAX_N_TRACK2:
        raise ValueError(f"Track 2 invalid requested range {start_n}..{end_n}")
    t0 = time.monotonic()
    per_n, all_hits = [], []
    total_failures = 0
    out_p = out_dir / "result_1108_v321_track2.json"

    def save(reason: str) -> None:
        out = {
            "core_version": EXPECTED_CORE_VERSION,
            "track": "track2_powerful_b5_v321",
            "requested_range": [start_n, end_n],
            "completed_range": [start_n, per_n[-1]["N"]] if per_n else [],
            "complete": reason == "completed",
            "stop_reason": reason,
            "total_elapsed_sec": round(time.monotonic() - t0, 3),
            "verification_failures": total_failures,
            "unexpected_verification_failures": total_failures,
            "expected_python_filtered": sum(r["expected_python_filtered"] for r in per_n),
            "new_hits_ge_16": [h for h in all_hits if h["subset"][-1] >= 16],
            "all_hits": all_hits,
            "per_n": per_n,
        }
        out_p.write_text(json.dumps(out, indent=2), encoding="utf-8")

    print(f"=== TRACK 2 v3.2.1 (Deterministic B=floor(S_N^(1/5)) Engine, {workers} threads): N={start_n}..{end_n} ===", flush=True)
    for N in range(start_n, end_n + 1):
        if time.monotonic() - t0 >= time_limit:
            print(f"[TIME LIMIT] Stopping Track 2 before N={N}", flush=True)
            save("time_limit")
            if not allow_partial:
                raise RuntimeError(f"Time limit before N={N}")
            break
        r = run_track2_for_N(lib, N, workers=workers)
        per_n.append(r)
        all_hits.extend(r["hits"])
        total_failures += r["verification_failures"]
        print(
            f"[T2v321 DONE] N={N:2d} | B5={r['b5_bound']:>9,d} | nodes={r['nodes_visited']:>11,d} | "
            f"leaves={r['leaves_checked']:>10,d} | surv_py={r['survivors_sent_to_python']:>3d} | "
            f"fail={r['verification_failures']} | hits={len(r['hits'])} | {r['elapsed_sec']:.3f}s",
            flush=True,
        )
        for h in r["hits"]:
            if N >= 16:
                print(f"!!! NEW POWERFUL SOLUTION AT N={N}: {h} !!!", flush=True)
        save("completed" if N == end_n else "in_progress")
    return json.loads(out_p.read_text(encoding="utf-8"))


def main():
    parser = argparse.ArgumentParser(description="Track 2 has complete B5 prime coverage through N=29; N>=30 uses exact Python filtering.")
    parser.add_argument(
        "--mode",
        choices=["regression", "track1", "track2", "full", "full_v32"],
        required=True,
    )
    parser.add_argument("--start-n", type=int, default=1)
    parser.add_argument("--end-n", type=int, help="Inclusive end (default: 45 on Track 1, 33 on Track 2)")
    parser.add_argument("--t1-end", type=int, default=45)
    parser.add_argument("--t2-end", type=int, default=26)
    parser.add_argument("--time-limit", type=float, default=600.0)
    parser.add_argument("--workers", type=int, default=24)
    parser.add_argument("--out-dir", type=Path, default=SCRIPT_DIR)
    parser.add_argument("--dll-path", type=Path, default=DEFAULT_DLL_PATH)
    parser.add_argument("--release-name", type=str, default="result_1108_release_v321.json")
    parser.add_argument("--compiler-cmd", type=str, default=None)
    parser.add_argument("--allow-partial", action="store_true", help="Allow timed-out single-track runs to exit successfully")
    args = parser.parse_args()
    if args.end_n is None:
        args.end_n = MAX_N_TRACK2 if args.mode == "track2" else 45
    if args.allow_partial and args.mode not in ("track1", "track2"):
        parser.error("--allow-partial applies only to single-track runs")

    out_dir = args.out_dir.resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    lib = load_core(dll_path=args.dll_path)

    if args.mode == "regression":
        res = run_regression(lib, out_dir, args.workers)
        print(json.dumps(res, indent=2))
        return

    if args.mode == "track1":
        run_track1_range(lib, args.start_n, args.end_n, args.time_limit, args.workers, out_dir, allow_partial=args.allow_partial)
        return

    if args.mode == "track2":
        run_track2_range(lib, args.start_n, args.end_n, args.time_limit, args.workers, out_dir, allow_partial=args.allow_partial)
        return

    if args.mode in ("full", "full_v32"):
        if args.t1_end < 1 or args.t1_end > MAX_N_TRACK1:
            raise ValueError(f"--t1-end={args.t1_end} out of [1, {MAX_N_TRACK1}]")
        if args.t2_end < 1 or args.t2_end > MAX_N_TRACK2:
            raise ValueError(f"--t2-end={args.t2_end} out of [1, {MAX_N_TRACK2}]")

        print("=== [1/4] Running N=1..19 Regression Calibration ===", flush=True)
        reg = run_regression(lib, out_dir, args.workers)
        print(f"Regression PASSED in {reg['elapsed_sec']}s (26 powerful, 19 powers, 0 failures)", flush=True)

        print(f"=== [2/4] Running Track 1 (N=1..{args.t1_end}) ===", flush=True)
        run_track1_range(lib, 1, args.t1_end, args.time_limit, args.workers, out_dir)

        print(f"=== [3/4] Running Track 2 (N=1..{args.t2_end}) ===", flush=True)
        run_track2_range(lib, 1, args.t2_end, args.time_limit, args.workers, out_dir)

        print("=== [4/4] Assembling & Verifying Release Package with SHA-256 Provenance ===", flush=True)
        if str(SCRIPT_DIR) not in sys.path:
            sys.path.insert(0, str(SCRIPT_DIR))
        import build_v32_final

        out_path = build_v32_final.assemble_release(
            out_dir=out_dir,
            output_name=args.release_name,
            expected_t1_end=args.t1_end,
            expected_t2_end=args.t2_end,
            dll_path=args.dll_path,
            command_line=" ".join([sys.executable, *sys.argv]),
            compiler_cmd=args.compiler_cmd,
        )
        print(f"=== FULL RELEASE COMPLETE: {out_path} ===", flush=True)
        return

    raise RuntimeError(f"Unhandled mode: {args.mode}")


if __name__ == "__main__":
    main()
