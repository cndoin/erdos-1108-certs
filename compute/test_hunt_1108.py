#!/usr/bin/env python3
"""
Automated Anti-Regression & Adversarial Unit Tests for Erdős #1108 v3.2.1 (15 Tests).

Tests 1-6 (v3.2 baseline):
  1. 32-thread concurrent init_all() stress test & prime-count diagnostics.
  2. Overflow-free icbrt_u128((6900000000000)^3) == 6900000000000 (+ boundaries).
  3. C entry-point strict N and prefix_mask validation.
  4. Python mask validation & cross-chunk forged mask interception.
  5. DFS tree-conservation assertion catches corrupted rows.
  6. Deterministic primality (Sinclair, Sorenson-Webster 13-base, Pratt cert >3.317e24).

Tests 7-10 (v3.2.1 adversarial additions):
  7. i5rt_u128 boundary test: 50859008^5, 50859008^5 - 1, 50859008^5 + 1, UINT128_MAX.
  8. Track 2 same-chunk multi-prime (p1=5003, p2=5009) & large-prime cofactor
     (p=211151, q=211153 at N=26) adversarial tests.
  9. `python -O` mode tampering interception tests in build_v32_final.py (bad version 310,
     fake DFS tree counts, emptied/mismatched top-level all_hits).
 10. End-to-end `--mode full_v32 --t1-end 5 --t2-end 5` CLI execution & provenance test.
 11. Track 2 counts filtered survivors separately across the B5 coverage boundary.
 12. Coherent witness tampering and incomplete seals are rejected.
 13. Both single-track CLIs reject invalid inclusive ranges.
 14. Timed-out runs record partial coverage and require an explicit success override.
 15. Exact verification rejects the N=30 singleton-exponent example.
"""
import argparse
import ctypes
import json
import math
import os
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from unittest.mock import patch
from sympy import isprime, nextprime

SCRIPT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPT_DIR))
import hunt_1108_fast as h


def split_u128(val: int) -> tuple[int, int]:
    if not (0 <= val < (1 << 128)):
        raise ValueError(f"Value out of u128 range: {val}")
    return val & ((1 << 64) - 1), val >> 64


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--dll-path", type=Path, default=h.DEFAULT_DLL_PATH,
                        help="Path to a freshly built shared library")
    dll_path = parser.parse_args().dll_path.resolve()
    child_env = {**os.environ, "PYTHONIOENCODING": "utf-8"}

    # --- Test 1: 32-thread concurrent init_all() stress test ---
    lib = h.load_core(call_init=False, dll_path=dll_path)
    buf = (ctypes.c_uint64 * 16)()
    st = (ctypes.c_uint64 * 8)()
    if lib.scan_squares_chunk(5, 0, 0, buf, 16, st) != -1:
        raise RuntimeError("Expected ERR_NOT_INIT (-1) before init_all()")

    with ThreadPoolExecutor(max_workers=32) as ex:
        rcs = list(ex.map(lambda _: lib.init_all(), range(64)))
    if not all(rc == 0 for rc in rcs):
        raise RuntimeError(f"Concurrent init_all() failed: {rcs}")

    n_all_p = lib.get_init_diagnostics(0)
    n_small_p = lib.get_init_diagnostics(1)
    n_chunks = lib.get_init_diagnostics(2)
    if n_all_p != 121127 or n_small_p != 669 or n_chunks <= 0:
        raise RuntimeError(f"Diagnostics mismatch: all={n_all_p}, small={n_small_p}, chunks={n_chunks}")
    b23 = lib.get_init_diagnostics(123)
    s23 = sum(math.factorial(i) for i in range(1, 24))
    if not (b23 ** 5 <= s23 < (b23 + 1) ** 5):
        raise RuntimeError(f"B5_BOUND[23]={b23} wrong for S_23")
    print(f"[PASS] Test 1: 32-thread concurrent init_all() stress test (pi(1.6M)={n_all_p}, pi(5k)={n_small_p}, B23={b23})")

    # --- Test 2: icbrt_u128 boundary test ---
    r3 = 6_900_000_000_000
    n_cube = r3 ** 3
    for delta, expected in [(0, r3), (-1, r3 - 1), (1, r3)]:
        lo, hi = split_u128(n_cube + delta)
        got = lib.test_icbrt_u128(lo, hi)
        if got != expected:
            raise RuntimeError(f"icbrt_u128({n_cube + delta}) got {got}, expected {expected}")
    if lib.test_icbrt_u128((1 << 64) - 1, (1 << 64) - 1) != 6_981_463_658_331:
        raise RuntimeError("icbrt_u128(UINT128_MAX) mismatch")
    print("[PASS] Test 2: icbrt_u128((6900000000000)^3) == 6900000000000 (+ boundaries)")

    # --- Test 3: C entry-point strict validation ---
    checks_c = [
        (lib.scan_squares_chunk(0, 0, 0, buf, 16, st), -2),
        (lib.scan_squares_chunk(61, 0, 0, buf, 16, st), -2),
        (lib.scan_powerful_chunk(0, 0, 0, buf, 16, st), -2),
        (lib.scan_powerful_chunk(34, 0, 0, buf, 16, st), -2),
        (lib.scan_squares_chunk(15, 2, 1, buf, 16, st), -3),
        (lib.scan_squares_chunk(15, 2, 16, buf, 16, st), -3),
    ]
    for got, exp in checks_c:
        if got != exp:
            raise RuntimeError(f"C entry check failed: got {got}, expected {exp}")
    print("[PASS] Test 3: C entry-point strict N and prefix_mask bounds return explicit error codes")

    # --- Test 4: Python mask validation & cross-chunk forged mask interception ---
    for mask, N in [(0, 15), (2, 15), ((1 << 15) | 1, 15), (1 << 16, 15), (2, 0), (1 << 34, 34)]:
        try:
            h._verify_mask_worker((mask, N))
        except ValueError:
            pass
        else:
            raise RuntimeError(f"_verify_mask_worker({mask}, {N}) failed to raise ValueError")

    forged_mask = (1 << 15) | 0b01100
    try:
        h.verify_chunk_masks([forged_mask], N=15, prefix_len=4, expected_pmask=0b01010)
    except ValueError as e:
        if "Cross-chunk mask violation" not in str(e):
            raise
    else:
        raise RuntimeError("Cross-chunk forged mask was NOT intercepted!")
    h.verify_chunk_masks([(1 << 15) | 0b01010], N=15, prefix_len=4, expected_pmask=0b01010)
    print("[PASS] Test 4: Python mask validation & cross-chunk forged mask interception")

    # --- Test 5: DFS tree-conservation assertion ---
    try:
        h.assert_tree_conservation("corrupted", 22, 64, 1661242, 900209, 761033, 0, 0)
    except RuntimeError:
        pass
    else:
        raise RuntimeError("Tree conservation failed to catch corrupted N=22 row!")
    print("[PASS] Test 5: DFS tree-conservation assertion catches corrupted rows (python -O safe)")

    # --- Test 6: 3-tier deterministic primality ---
    if not (
        h.is_prime_deterministic(394631) is True
        and h.is_prime_deterministic(341550071728321) is False
        and h.is_prime_deterministic(10**20 + 39) is True
        and h.is_prime_deterministic(10**20 + 41) is False
    ):
        raise RuntimeError("Sinclair/SW deterministic primality failed")
    p_big = int(nextprime(h.SW_DET_LIMIT))
    if not (h.is_prime_deterministic(p_big) is True and h.is_prime_deterministic(p_big + 1) is False):
        raise RuntimeError("Pratt certificate primality failed above SW_DET_LIMIT")
    print("[PASS] Test 6: Deterministic primality (Sinclair, SW 13-base, Pratt cert w/ 10,000-prime search)")

    # --- Test 7 (NEW): i5rt_u128 boundary test on 50859008^5 ---
    r5 = 50_859_008
    n5 = r5 ** 5
    if not (n5 < (1 << 128) < (r5 + 1) ** 5):
        raise RuntimeError("Sanity check on 50859008^5 < 2^128 failed")
    for delta, expected in [(0, r5), (-1, r5 - 1), (1, r5)]:
        lo, hi = split_u128(n5 + delta)
        got = lib.test_i5rt_u128(lo, hi)
        if got != expected:
            raise RuntimeError(f"i5rt_u128(50859008^5 + {delta}) got {got}, expected {expected}")
    got_max5 = lib.test_i5rt_u128((1 << 64) - 1, (1 << 64) - 1)
    if got_max5 != r5:
        raise RuntimeError(f"i5rt_u128(UINT128_MAX) got {got_max5}, expected {r5}")
    print("[PASS] Test 7: i5rt_u128(50859008^5) == 50859008, (50859008^5 - 1) == 50859007, UINT128_MAX == 50859008")

    # --- Test 8 (NEW): Track 2 same-chunk multi-prime & large-prime cofactor adversarial test ---
    p1, p2 = 5003, 5009
    chunk0_prod = int(lib.get_chunk_prod(0))
    if chunk0_prod % (p1 * p2) != 0:
        raise RuntimeError(f"Expected chunk 0 to contain both {p1} and {p2}, got prod={chunk0_prod}")

    p, q = 211151, 211153
    if not (isprime(p) and isprime(q)):
        raise RuntimeError(f"Expected {p} and {q} to be prime")
    b26 = int(lib.get_init_diagnostics(126))
    if not (p > b26 and q > b26):
        raise RuntimeError(f"Expected p={p}, q={q} > B_26={b26}")

    adversarial_cases = [
        ("p1^2 * p2^2", (p1 ** 2) * (p2 ** 2), 1),
        ("p1^3 * p2^2", (p1 ** 3) * (p2 ** 2), 1),
        ("2^3 * 3^2 * p1^2 * p2^3", (2 ** 3) * (3 ** 2) * (p1 ** 2) * (p2 ** 3), 1),
        ("p1^2 * p2 (MUST REJECT)", (p1 ** 2) * p2, 0),
        ("chunk0_prod (MUST REJECT)", chunk0_prod, 0),
        ("p^2 (large prime)", p ** 2, 1),
        ("p^3 (large prime)", p ** 3, 1),
        ("p^4 (large prime)", p ** 4, 1),
        ("p^2 * q^2 (large primes)", (p ** 2) * (q ** 2), 1),
        ("p^3 * q (MUST REJECT)", (p ** 3) * q, 0),
    ]
    for name, val, expected in adversarial_cases:
        lo, hi = split_u128(val)
        got = lib.test_leaf_powerful_b5(lo, hi, 26)
        if got != expected:
            raise RuntimeError(f"Adversarial Track 2 case '{name}' (val={val}) got {got}, expected {expected}")
    print("[PASS] Test 8: Track 2 same-chunk multi-prime (5003, 5009) & large-prime cofactor (211151, 211153) adversarial tests (10/10)")

    # --- Test 9 & 10 (NEW): End-to-end --mode full_v32 --t1-end 5 --t2-end 5 + python -O tamper tests ---
    with tempfile.TemporaryDirectory(prefix="erdos1108_v321_test_") as tmp:
        tmp_dir = Path(tmp)

        # Test 10: Run `--mode full_v32 --t1-end 5 --t2-end 5 --out-dir <tmp_dir>`
        proc = subprocess.run(
            [
                sys.executable,
                str(SCRIPT_DIR / "hunt_1108_fast.py"),
                "--mode", "full_v32",
                "--t1-end", "5",
                "--t2-end", "5",
                "--out-dir", str(tmp_dir),
                "--dll-path", str(dll_path),
                "--workers", "4",
            ],
            capture_output=True,
            encoding="utf-8",
            errors="strict",
            env=child_env,
            timeout=60,
            check=False,
        )
        if proc.returncode != 0:
            raise RuntimeError(f"full_v32 mini run failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}")

        rel_path = tmp_dir / "result_1108_release_v321.json"
        if not rel_path.exists():
            raise RuntimeError(f"full_v32 did not produce {rel_path}")
        rel = json.loads(rel_path.read_text(encoding="utf-8"))
        if (
            rel["core_version"] != 321
            or rel["track1_perfect_powers"]["completed_range"] != [1, 5]
            or rel["track2_powerful"]["completed_range"] != [1, 5]
            or rel["track1_perfect_powers"]["total_hits"] != 9
            or rel["track2_powerful"]["total_hits"] != 9
            or len(rel["provenance"]["sha256"]) != 7
        ):
            raise RuntimeError(f"full_v32 mini output invalid: {rel.get('self_check_summary')}")
        print("[PASS] Test 10: --mode full_v32 --t1-end 5 --t2-end 5 executes full pipeline & writes SHA-256 provenance")

        # Test 9: Under `python -O`, verify build_v32_final.py rejects 3 kinds of tampering!
        def run_opt_build(work_dir: Path) -> subprocess.CompletedProcess:
            return subprocess.run(
                [
                    sys.executable, "-O",
                    str(SCRIPT_DIR / "build_v32_final.py"),
                    "--out-dir", str(work_dir),
                    "--dll-path", str(dll_path),
                    "--expected-t1-end", "5",
                    "--expected-t2-end", "5",
                ],
                capture_output=True,
                encoding="utf-8",
                errors="strict",
                env=child_env,
                timeout=30,
                check=False,
            )

        # First confirm clean inputs PASS under `python -O`
        clean_res = run_opt_build(tmp_dir)
        if clean_res.returncode != 0:
            raise RuntimeError(f"Clean build under python -O unexpectedly failed: {clean_res.stderr}")

        orig_t1 = (tmp_dir / "result_1108_v321_track1.json").read_text(encoding="utf-8")
        orig_t2 = (tmp_dir / "result_1108_v321_track2.json").read_text(encoding="utf-8")

        # Tamper A: core_version changed to 310
        bad_t2 = json.loads(orig_t2)
        bad_t2["core_version"] = 310
        (tmp_dir / "result_1108_v321_track2.json").write_text(json.dumps(bad_t2), encoding="utf-8")
        r_a = run_opt_build(tmp_dir)
        if r_a.returncode == 0 or "Track 2 core_version mismatch: 310" not in r_a.stderr:
            raise RuntimeError(f"Expected rejection for core_version=310. stderr:\n{r_a.stderr}")
        (tmp_dir / "result_1108_v321_track2.json").write_text(orig_t2, encoding="utf-8")

        # Tamper B: corrupted DFS tree node count
        bad_t2 = json.loads(orig_t2)
        bad_t2["per_n"][4]["nodes_pruned"] += 1
        (tmp_dir / "result_1108_v321_track2.json").write_text(json.dumps(bad_t2), encoding="utf-8")
        r_b = run_opt_build(tmp_dir)
        if r_b.returncode == 0 or "[T2_pw N=5] Node partition violation" not in r_b.stderr:
            raise RuntimeError(f"Expected rejection for corrupted DFS tree row. stderr:\n{r_b.stderr}")
        (tmp_dir / "result_1108_v321_track2.json").write_text(orig_t2, encoding="utf-8")

        # Tamper C: emptied top-level all_hits mismatched against per-row hits
        bad_t1 = json.loads(orig_t1)
        bad_t1["all_hits"] = []
        (tmp_dir / "result_1108_v321_track1.json").write_text(json.dumps(bad_t1), encoding="utf-8")
        r_c = run_opt_build(tmp_dir)
        if r_c.returncode == 0 or "Track 1 top-level all_hits does not match" not in r_c.stderr:
            raise RuntimeError(f"Expected rejection for mismatched all_hits. stderr:\n{r_c.stderr}")
        (tmp_dir / "result_1108_v321_track1.json").write_text(orig_t1, encoding="utf-8")

        for track, original in ((1, orig_t1), (2, orig_t2)):
            path = tmp_dir / f"result_1108_v321_track{track}.json"
            forged = json.loads(original)
            for hits in (forged["all_hits"], forged["per_n"][0]["hits"]):
                hits[0]["value"] = "2"
            path.write_text(json.dumps(forged), encoding="utf-8")
            result = run_opt_build(tmp_dir)
            if result.returncode == 0 or "Factorial sum mismatch" not in result.stderr:
                raise RuntimeError(f"Consistently forged witness accepted: {result.stderr}")
            forged = json.loads(original)
            forged["complete"] = False
            path.write_text(json.dumps(forged), encoding="utf-8")
            result = run_opt_build(tmp_dir)
            if result.returncode == 0 or "Incomplete Track" not in result.stderr:
                raise RuntimeError(f"Expected incomplete-run rejection: {result.stderr}")
            path.write_text(original, encoding="utf-8")
        print("[PASS] Test 12: both tracks reject coherent witness tampering and incomplete seals")

        for track in (1, 2):
            cmd = [sys.executable, str(SCRIPT_DIR / "hunt_1108_fast.py"), "--mode", f"track{track}",
                   "--dll-path", str(dll_path), "--out-dir", str(tmp_dir)]
            def invoke(*args):
                return subprocess.run(cmd + list(args), capture_output=True, encoding="utf-8",
                                      errors="strict", env=child_env, timeout=30)
            for start, end in (("0", "1"), ("1", "61"), ("2", "1")):
                result = invoke("--start-n", start, "--end-n", end)
                if result.returncode == 0 or "invalid requested range" not in result.stderr:
                    raise RuntimeError(f"Invalid range accepted: {result.stderr}")
            for extra in ([], ["--allow-partial"]):
                result = invoke("--end-n", "5", "--time-limit", "0", *extra)
                partial = json.loads((tmp_dir / f"result_1108_v321_track{track}.json").read_bytes())
                if ((result.returncode == 0) != bool(extra) or partial["complete"] is not False
                        or partial["stop_reason"] != "time_limit" or partial["completed_range"] != []
                        or partial["requested_range"] != [1, 5]):
                    raise RuntimeError(f"Wrong timeout behavior: {partial}")
        print("[PASS] Test 13: both single-track CLIs reject invalid ranges")
        print("[PASS] Test 14: partial-run metadata and exit status")

        print("[PASS] Test 9: Under `python -O`, build_v32_final.py explicitly rejects version=310, fake DFS tree, and emptied all_hits")

    # Inject the singleton {N} at the C/Python boundary. Both factorials have
    # a prime factor of exponent one (29 for 29!, 17 for 30!).
    for N in (29, 30):
        masks = [1 << N]
        stats = [1, 0, 1, 0, 0, 0, 0]
        with patch.object(h, "_run_c_chunks_parallel", return_value=(masks, stats, 1)):
            if N == 29:
                expected = "Track 2 N=29: 1 C survivor(s) failed powerful verification"
                try:
                    h.run_track2_for_N(lib, N)
                except RuntimeError as exc:
                    if str(exc) != expected:
                        raise
                else:
                    raise RuntimeError("Track 2 accepted a false positive at N=29")
            else:
                row = h.run_track2_for_N(lib, N)
                if row["expected_python_filtered"] != 1 or row["unexpected_verification_failures"] != 0 or row["verification_failures"] != 0 or row["hits"]:
                    raise RuntimeError(f"Track 2 did not count the rejected survivor: {row}")

    print("[PASS] Test 11: Track 2 counts a rejected survivor and aborts through N=29")
    indices = [6, 9, 10, 11, 13, 15, 20, 22, 25, 26, 30]
    value = sum(math.factorial(i) for i in indices)
    prime = 2337560227
    ok, subset, checked, _ = h._verify_mask_worker((sum(1 << i for i in indices), 30))
    if ok or subset != indices or int(checked) != value or value % prime or value % prime**2 == 0:
        raise RuntimeError("Incorrect classification of the N=30 singleton-exponent witness")
    print("[PASS] Test 15: exact N=30 filtering with prime factor 2337560227")
    print("\nALL 15 UNIT & ADVERSARIAL TESTS PASSED!")


if __name__ == "__main__":
    main()
