#!/usr/bin/env python3
"""
Zero-Dependency, Fail-Closed Deterministic Certificate Verifier for Erdős #1108 (r = 2, r = 3).

Design invariants:
  - Uses ONLY the Python standard library (copy, json, math, pathlib, sys, time).
    Zero third-party libraries (no sympy, no gmpy2, no flint, no mpmath).
  - Zero bare `assert` statements: all checks use `require()`, so running under `python -O`
    cannot disable or bypass any check.
  - Zero probabilistic primality tests (no Miller-Rabin):
      * Every leaf prime q <= 10^10 is verified by exact trial division up to isqrt(q).
      * Every prime N > 10^10 is verified recursively via a deterministic Pocklington/Pratt
        (N - 1) or Morrison (N + 1) certificate tree with explicit cycle detection.
      * Morrison (1975) N + 1 verification enforces a COMMON discriminant D = P_i^2 - 4 Q_i
        across all factor entries (closing the mixed-discriminant composite loophole),
        along with gcd(N, 2*Q_i*D) = 1, Jacobi(D/N) = -1, F_2 | (N+1), F_2 > sqrt(N)+1,
        U_{N+1}(P_i, Q_i) = 0 mod N, and gcd(U_{(N+1)/q}(P_i, Q_i), N) = 1.
  - Two-layer audit architecture:
      * Layer 1 (Core Mathematical Verification): exact coverage of all 217 triples
        (192 for (6,9,n3) with 10 <= n3 <= 201; 25 for (10,12,n3) with 13 <= n3 <= 37),
        deterministic primality certification of every witness prime p, exact divisibility
        p | F and p^2 nmid F, plus main-branch r=3 survivors and unique r=2 solutions.
      * Layer 2 (Metadata & Classification Audit): strict count verification ((161,12,19)
        and (21,4,0)), digit-length consistency, mathematical category membership checks,
        and 100% agreement with embedded summary statistics.
  - Built-in `--run-negative-tests` suite verifying 8 adversarial failure cases fail closed.
"""
from __future__ import annotations

import copy
import json
import math
import sys
import time
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
DEFAULT_CERT_JSON = SCRIPT_DIR / "r3_prefix_certificates.json"
LEAF_TRIAL_LIMIT = 10_000_000_000  # 10^10
SMALL_PRIME_CATEGORY_CUTOFF = 5_000_000

EXPECTED_CATEGORY_COUNTS = {
    "prefix_6_9": {
        "small_prime_factor": 161,
        "prime_cofactor": 12,
        "factored_composite_cofactor": 19,
    },
    "prefix_10_12": {
        "small_prime_factor": 21,
        "prime_cofactor": 4,
        "factored_composite_cofactor": 0,
    },
}


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def is_prime_trial_exact(n: int) -> bool:
    """100% deterministic primality test via exact 6k +- 1 trial division up to isqrt(n)."""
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


def jacobi_symbol(a: int, n: int) -> int:
    """Exact Jacobi symbol (a / n) for odd positive integer n."""
    require(n > 0 and (n & 1) == 1, f"Jacobi modulus must be odd positive, got {n}")
    a %= n
    result = 1
    while a != 0:
        while (a & 1) == 0:
            a >>= 1
            r = n & 7
            if r == 3 or r == 5:
                result = -result
        a, n = n, a
        if (a & 3) == 3 and (n & 3) == 3:
            result = -result
        a %= n
    return result if n == 1 else 0


def lucas_uv_mod(P: int, Q: int, k: int, mod: int) -> tuple[int, int]:
    """Exact Lucas sequence (U_k, V_k) mod `mod` for parameters (P, Q) via binary doubling."""
    D = (P * P - 4 * Q) % mod
    inv2 = (mod + 1) >> 1  # mod is odd
    U = 0
    V = 2 % mod
    Qk = 1 % mod
    for bit in bin(k)[2:]:
        # Doubling: U_{2m} = U_m * V_m, V_{2m} = V_m^2 - 2*Q^m
        U = (U * V) % mod
        V = (V * V - 2 * Qk) % mod
        Qk = (Qk * Qk) % mod
        if bit == "1":
            # Increment: U_{m+1} = (P*U + V)/2, V_{m+1} = (D*U + P*V)/2
            U_next = ((P * U + V) * inv2) % mod
            V_next = ((D * U + P * V) * inv2) % mod
            U, V = U_next, V_next
            Qk = (Qk * Q) % mod
    return U, V


def self_test_lucas_recurrence() -> None:
    """Quick fail-closed unit test comparing binary-doubling lucas_uv_mod against naive recurrence."""
    for P, Q, mod in [(1, 2, 1000003), (1, -1, 1000033), (3, 1, 999983)]:
        u0, u1 = 0, 1 % mod
        v0, v1 = 2 % mod, P % mod
        for k in range(1, 35):
            u_fast, v_fast = lucas_uv_mod(P, Q, k, mod)
            require(u_fast == u1 and v_fast == v1, f"lucas_uv_mod self-test mismatch at k={k}")
            u0, u1 = u1, (P * u1 - Q * u0) % mod
            v0, v1 = v1, (P * v1 - Q * v0) % mod


def verify_prime_certified(
    N: int,
    cert_map: dict[str, dict],
    verified_cache: set[int],
    visiting: set[int],
) -> None:
    """
    Deterministically verify that N is prime:
      - If N <= 10^10: exact trial division up to isqrt(N).
      - If N > 10^10: recursive Pocklington/Pratt or Morrison certificate verification.
    """
    require(isinstance(N, int) and N >= 2, f"Invalid prime candidate: {N}")
    if N in verified_cache:
        return
    if N <= LEAF_TRIAL_LIMIT:
        require(is_prime_trial_exact(N), f"Leaf integer {N} failed exact trial-division primality!")
        verified_cache.add(N)
        return

    require(N not in visiting, f"Cycle detected in primality certificate tree at N={N}!")
    key = str(N)
    require(key in cert_map, f"Missing primality certificate for N={N} ({len(key)} digits)!")
    cert = cert_map[key]
    ctype = cert.get("type")
    require(ctype in ("pratt", "pocklington", "morrison"), f"Unsupported certificate type {ctype!r} for N={N}")

    visiting.add(N)
    try:
        factors = cert.get("factors")
        require(isinstance(factors, list) and len(factors) > 0, f"Empty factor list for N={N}")

        if ctype in ("pratt", "pocklington"):
            F_part = 1
            seen_q: set[int] = set()
            for entry in factors:
                q = int(entry["q"])
                e = int(entry["e"])
                a = int(entry["a"])
                require(2 <= q < N, f"Invalid factor q={q} for N={N}")
                require(q not in seen_q, f"Duplicate factor q={q} in certificate for N={N}")
                require(e >= 1, f"Non-positive exponent e={e} for q={q} in N={N}")
                require(2 <= a < N, f"Invalid witness base a={a} for q={q} in N={N}")
                seen_q.add(q)
                verify_prime_certified(q, cert_map, verified_cache, visiting)
                F_part *= q ** e

            require((N - 1) % F_part == 0, f"F_part does not divide N - 1 for N={N}")
            if ctype == "pratt":
                require(F_part == N - 1, f"Pratt certificate claims full factorization but F_part != N - 1 for N={N}")
            require(F_part * F_part > N, f"Pocklington bound F^2 > N failed for N={N}")

            for entry in factors:
                q = int(entry["q"])
                a = int(entry["a"])
                require(pow(a, N - 1, N) == 1, f"Fermat test a^(N-1) != 1 mod N for N={N}, a={a}")
                g = math.gcd(pow(a, (N - 1) // q, N) - 1, N)
                require(g == 1, f"Pocklington gcd check failed for N={N}, q={q}, a={a}, gcd={g}")

        elif ctype == "morrison":
            require((N & 1) == 1, f"Morrison certificate requires odd N, got {N}")
            F_part = 1
            seen_q = set()
            for entry in factors:
                q = int(entry["q"])
                e = int(entry["e"])
                require(2 <= q < N, f"Invalid factor q={q} for N={N}")
                require(q not in seen_q, f"Duplicate factor q={q} in Morrison certificate for N={N}")
                require(e >= 1, f"Non-positive exponent e={e} for q={q} in N={N}")
                seen_q.add(q)
                verify_prime_certified(q, cert_map, verified_cache, visiting)
                F_part *= q ** e

            require((N + 1) % F_part == 0, f"F_part does not divide N + 1 for N={N}")
            require(
                F_part >= 2 and (F_part - 1) * (F_part - 1) > N,
                f"Morrison bound F > sqrt(N) + 1 failed for N={N}",
            )

            # CRITICAL (Morrison 1975, Theorem 5): all factor witnesses MUST share a single
            # common discriminant D = P_i^2 - 4*Q_i so that every prime divisor r | N has the
            # same Legendre symbol (D/r) across all prime powers q^e | F_2.
            common_D: int | None = None
            for entry in factors:
                q = int(entry["q"])
                P_luc = int(entry["P"])
                Q_luc = int(entry["Q"])
                D = P_luc * P_luc - 4 * Q_luc
                require(Q_luc != 0 and D != 0, f"Morrison requires nonzero Q and D for N={N}")
                if common_D is None:
                    common_D = D
                else:
                    require(
                        D == common_D,
                        f"Morrison requires a common discriminant D across all factors for N={N}: "
                        f"got D={D} != common_D={common_D} at q={q}",
                    )
                require(
                    math.gcd(N, 2 * Q_luc * D) == 1,
                    f"Morrison gcd(N, 2*Q*D) != 1 for N={N}, P={P_luc}, Q={Q_luc}",
                )
                require(jacobi_symbol(D, N) == -1, f"Morrison Jacobi(D/N) != -1 for N={N}, P={P_luc}, Q={Q_luc}")
                U_full, _ = lucas_uv_mod(P_luc, Q_luc, N + 1, N)
                require(U_full == 0, f"Morrison U_{{N+1}} != 0 mod N for N={N}, q={q}")
                U_sub, _ = lucas_uv_mod(P_luc, Q_luc, (N + 1) // q, N)
                require(math.gcd(U_sub, N) == 1, f"Morrison gcd(U_{{(N+1)/q}}, N) != 1 for N={N}, q={q}")
    finally:
        visiting.remove(N)

    verified_cache.add(N)


def _strip_primes_le_19(n: int) -> int:
    for q in (2, 3, 5, 7, 11, 13, 17, 19):
        while n % q == 0:
            n //= q
    return n


def verify_core_math(data: dict) -> dict:
    """
    Layer 1: Core mathematical verification.
    Proves that all 217 exceptional-prefix triples (192 + 25) are non-powerful by certifying
    every witness prime p deterministically and checking p | F and p^2 nmid F, plus verifying
    the 2 main-branch r=3 survivors, 2 unique r=2 solutions, and every node in prime_certificates.
    """
    self_test_lucas_recurrence()

    cert_map: dict[str, dict] = data.get("prime_certificates", {})
    require(isinstance(cert_map, dict), "prime_certificates must be a dict")

    verified_primes: set[int] = set()
    visiting: set[int] = set()
    fact_cache = {k: math.factorial(k) for k in range(1, 205)}

    prefix_specs = [
        ("prefix_6_9", 6, 9, 10, 201, 192),
        ("prefix_10_12", 10, 12, 13, 37, 25),
    ]

    for key, n1, n2, lo, hi, expected_count in prefix_specs:
        entries = data.get(key)
        require(isinstance(entries, list), f"{key} must be a list")
        require(len(entries) == expected_count, f"{key}: expected {expected_count} entries, got {len(entries)}")

        seen_n3: set[int] = set()
        for row in entries:
            n3 = row.get("n3")
            require(isinstance(n3, int) and not isinstance(n3, bool) and lo <= n3 <= hi, f"{key}: invalid n3={n3}")
            require(n3 not in seen_n3, f"{key}: duplicate n3={n3}")
            seen_n3.add(n3)

            p_raw = row.get("witness_prime_p")
            require(isinstance(p_raw, str) and p_raw.isdigit(), f"{key} n3={n3}: witness_prime_p must be decimal string")
            p = int(p_raw)
            require(str(p) == p_raw, f"{key} n3={n3}: non-canonical decimal p")

            verify_prime_certified(p, cert_map, verified_primes, visiting)

            F = fact_cache[n1] + fact_cache[n2] + fact_cache[n3]
            require(F % p == 0, f"{key} n3={n3}: witness p={p} does not divide {n1}!+{n2}!+{n3}!")
            require(F % (p * p) != 0, f"{key} n3={n3}: p^2 divides {n1}!+{n2}!+{n3}!")

        require(seen_n3 == set(range(lo, hi + 1)), f"{key}: coverage set mismatch!")

    # Main-branch r = 3 stage-1 survivors: (14, 17, 24) [p=283] and (16, 20, 22) [p=23]
    for n1, n2, n3, p in [(14, 17, 24, 283), (16, 20, 22, 23)]:
        verify_prime_certified(p, cert_map, verified_primes, visiting)
        F = fact_cache[n1] + fact_cache[n2] + fact_cache[n3]
        require(F % p == 0 and F % (p * p) != 0, f"Main-branch survivor {(n1, n2, n3)} failed p={p} check")

    # Unique r = 2 powerful solutions: (2, 3) -> 8 = 2^3 and (4, 5) -> 144 = 12^2
    s23 = fact_cache[2] + fact_cache[3]
    require(s23 == 8 and 2 ** 3 == s23, "r=2 solution (2,3) failed")
    s45 = fact_cache[4] + fact_cache[5]
    require(s45 == 144 and 12 ** 2 == s45, "r=2 solution (4,5) failed")

    # Verify every certificate node in prime_certificates (no stale or unverified entries)
    for key_str in cert_map:
        require(key_str.isdigit(), f"Non-numeric key in prime_certificates: {key_str!r}")
        verify_prime_certified(int(key_str), cert_map, verified_primes, visiting)

    return {
        "distinct_primes_verified": len(verified_primes),
        "leaf_primes_verified": sum(1 for p in verified_primes if p <= LEAF_TRIAL_LIMIT),
        "big_certificates_verified": len(cert_map),
    }


def verify_metadata_and_classification(data: dict) -> dict:
    """
    Layer 2: Metadata and classification audit.
    Strictly checks:
      - `leaf_trial_limit == 10^10`
      - exact category counts (161, 12, 19) for (6,9,n3) and (21, 4, 0) for (10,12,n3)
      - every row's `digits == len(str(p))`
      - semantic consistency of each row's category with the cofactor F // p
      - 100% agreement between recomputed stats and embedded `data["statistics"]`
    """
    require(
        data.get("leaf_trial_limit") == LEAF_TRIAL_LIMIT,
        f"leaf_trial_limit mismatch: expected {LEAF_TRIAL_LIMIT}, got {data.get('leaf_trial_limit')}",
    )
    stats_block = data.get("statistics")
    require(isinstance(stats_block, dict), "Missing or invalid top-level `statistics` metadata block")

    fact_cache = {k: math.factorial(k) for k in range(1, 205)}
    prefix_specs = [
        ("prefix_6_9", 6, 9, 192),
        ("prefix_10_12", 10, 12, 25),
    ]
    summary_stats = {}

    for key, n1, n2, expected_total in prefix_specs:
        entries = data[key]
        cat_counts = {
            "small_prime_factor": 0,
            "prime_cofactor": 0,
            "factored_composite_cofactor": 0,
        }
        cat_digits: dict[str, list[int]] = {k: [] for k in cat_counts}
        cat_n3s: dict[str, list[int]] = {k: [] for k in cat_counts}

        for row in entries:
            n3 = row["n3"]
            cat = row.get("category")
            require(cat in cat_counts, f"{key} n3={n3}: invalid category {cat!r}")
            p = int(row["witness_prime_p"])
            d_len = len(str(p))
            require(
                isinstance(row.get("digits"), int) and row["digits"] == d_len,
                f"{key} n3={n3}: digits field mismatch (got {row.get('digits')}, actual {d_len})",
            )

            # Semantic category consistency against F = n1! + n2! + n3!
            F = fact_cache[n1] + fact_cache[n2] + fact_cache[n3]
            is_prime_cofactor = (_strip_primes_le_19(F // p) == 1)
            if cat == "prime_cofactor":
                require(is_prime_cofactor, f"{key} n3={n3}: labeled prime_cofactor but F/p is not 19-smooth")
            elif cat == "small_prime_factor":
                require(not is_prime_cofactor, f"{key} n3={n3}: labeled small_prime_factor but F/p is 19-smooth")
                require(
                    p <= SMALL_PRIME_CATEGORY_CUTOFF,
                    f"{key} n3={n3}: labeled small_prime_factor but p={p} > {SMALL_PRIME_CATEGORY_CUTOFF}",
                )
            elif cat == "factored_composite_cofactor":
                require(
                    not is_prime_cofactor,
                    f"{key} n3={n3}: labeled factored_composite_cofactor but F/p is 19-smooth",
                )
                require(
                    p > SMALL_PRIME_CATEGORY_CUTOFF,
                    f"{key} n3={n3}: labeled factored_composite_cofactor but p={p} <= {SMALL_PRIME_CATEGORY_CUTOFF}",
                )

            cat_counts[cat] += 1
            cat_digits[cat].append(d_len)
            cat_n3s[cat].append(n3)

        require(
            cat_counts == EXPECTED_CATEGORY_COUNTS[key],
            f"{key}: category count mismatch: got {cat_counts}, expected {EXPECTED_CATEGORY_COUNTS[key]}",
        )

        # Cross-check against embedded statistics block
        emb = stats_block.get(key)
        require(isinstance(emb, dict), f"statistics.{key} missing")
        require(emb.get("total") == expected_total, f"statistics.{key}.total mismatch")
        emb_by_cat = emb.get("by_category")
        require(isinstance(emb_by_cat, dict), f"statistics.{key}.by_category missing")
        for cat in cat_counts:
            c_emb = emb_by_cat.get(cat)
            require(isinstance(c_emb, dict), f"statistics.{key}.by_category.{cat} missing")
            require(c_emb.get("count") == cat_counts[cat], f"statistics.{key}.{cat}.count mismatch")
            exp_min = min(cat_digits[cat]) if cat_digits[cat] else None
            exp_max = max(cat_digits[cat]) if cat_digits[cat] else None
            require(c_emb.get("min_digits") == exp_min, f"statistics.{key}.{cat}.min_digits mismatch")
            require(c_emb.get("max_digits") == exp_max, f"statistics.{key}.{cat}.max_digits mismatch")
            if c_emb.get("n3_list") is not None:
                require(
                    sorted(c_emb["n3_list"]) == sorted(cat_n3s[cat]),
                    f"statistics.{key}.{cat}.n3_list mismatch",
                )

        summary_stats[key] = {
            "total": expected_total,
            "counts": cat_counts,
            "digit_ranges": {
                k: ([min(v), max(v)] if v else None) for k, v in cat_digits.items()
            },
        }

    return summary_stats


def verify_all_certificates(cert_path: Path = DEFAULT_CERT_JSON, verbose: bool = True) -> dict:
    t0 = time.perf_counter()
    require(cert_path.exists(), f"Certificate file not found: {cert_path}")
    data = json.loads(cert_path.read_text(encoding="utf-8"))

    core = verify_core_math(data)
    summary_stats = verify_metadata_and_classification(data)
    elapsed = time.perf_counter() - t0

    if verbose:
        print("=" * 88)
        print("ZERO-DEPENDENCY DETERMINISTIC CERTIFICATE AUDIT (stdlib only, fail-closed, 2-layer)")
        print("=" * 88)
        print(f"  Certificate file:        {cert_path}")
        print(f"  Layer 1 (Core Math):     217 / 217 EXACT PASS (192 + 25, zero gaps, zero duplicates)")
        print(f"    r = 3 main survivors:  (14,17,24) [p=283], (16,20,22) [p=23] PASS")
        print(f"    r = 2 unique solns:    (2,3) [8=2^3], (4,5) [144=12^2] PASS")
        print(
            f"    Distinct primes:       {core['distinct_primes_verified']} total "
            f"({core['leaf_primes_verified']} leaves <= 10^10 by exact trial division, "
            f"{core['big_certificates_verified']} primes > 10^10 by recursive Pratt/Morrison trees)"
        )
        print(f"  Layer 2 (Metadata):      EXACT PASS")
        print(f"    Prefix (6, 9, n3):     192 / 192  {summary_stats['prefix_6_9']['counts']}")
        print(f"      digit ranges:        {summary_stats['prefix_6_9']['digit_ranges']}")
        print(f"    Prefix (10, 12, n3):    25 / 25   {summary_stats['prefix_10_12']['counts']}")
        print(f"      digit ranges:        {summary_stats['prefix_10_12']['digit_ranges']}")
        print(f"  Elapsed time:            {elapsed:.3f}s")
        print("  STATUS: 100% DETERMINISTICALLY VERIFIED (python -O safe)")

    return {
        "total_verified": 217,
        "summary_stats": summary_stats,
        "distinct_primes_verified": core["distinct_primes_verified"],
        "big_certificates_verified": core["big_certificates_verified"],
        "elapsed_sec": elapsed,
    }


def _expect_rejection(name: str, fn, expected_substr: str) -> str:
    try:
        fn()
    except RuntimeError as exc:
        msg = str(exc)
        require(
            expected_substr in msg,
            f"Negative test {name!r} raised RuntimeError, but expected substring {expected_substr!r}; got: {msg}",
        )
        return msg
    raise RuntimeError(f"NEGATIVE TEST FAILED TO REJECT: {name} unexpectedly succeeded!")


def run_negative_tests(cert_path: Path = DEFAULT_CERT_JSON, verbose: bool = True) -> None:
    """
    Built-in 8-case adversarial fail-closed regression suite (in-memory copies only).
    """
    base_data = json.loads(cert_path.read_text(encoding="utf-8"))
    p72_key = max(base_data["prime_certificates"].keys(), key=len)
    pratt_key = next(k for k, v in base_data["prime_certificates"].items() if v.get("type") == "pratt")

    results: list[tuple[int, str, str]] = []

    # Test 1: 16-digit composite N = 1250102502650021 (= 100003 * 12500650007) with 5 mixed-D Lucas pairs.
    # Each factor passes all per-factor checks individually (gcd(N,2QD)=1, Jacobi(D/N)=-1,
    # U_{N+1}=0 mod N, gcd(U_{(N+1)/q}, N)=1, F_2 = 3*7*23*1087*2381 > sqrt(N)+1),
    # and MUST be rejected by the Morrison common-discriminant check!
    def test_1_mixed_discriminant_composite() -> None:
        N_comp = 1250102502650021
        require(N_comp == 100003 * 12500650007, "Sanity: N_comp must be composite")
        fake_map = {
            str(N_comp): {
                "type": "morrison",
                "digits": 16,
                "factors": [
                    {"q": "3", "e": 1, "P": 1, "Q": 1},
                    {"q": "7", "e": 1, "P": 943273606756994, "Q": 236183255075039},
                    {"q": "2381", "e": 1, "P": 943273606756994, "Q": 236183255075039},
                    {"q": "23", "e": 1, "P": 568435156188254, "Q": 955563010477247},
                    {"q": "1087", "e": 1, "P": 568435156188254, "Q": 955563010477247},
                ],
            }
        }
        verify_prime_certified(N_comp, fake_map, set(), set())

    results.append((1, "Composite N=1250102502650021 (5 mixed-D Morrison pairs)",
                    _expect_rejection("T1_mixed_D_composite", test_1_mixed_discriminant_composite, "common discriminant")))

    # Test 2: Delete 1 record from prefix_6_9 (incomplete coverage)
    def test_2_delete_one_record() -> None:
        d = copy.deepcopy(base_data)
        d["prefix_6_9"].pop()
        verify_core_math(d)

    results.append((2, "Delete 1 entry from prefix_6_9 (incomplete coverage)",
                    _expect_rejection("T2_missing_entry", test_2_delete_one_record, "expected 192 entries")))

    # Test 3: Replace 1 record in prefix_6_9 with duplicate n3 (keeps length 192)
    def test_3_duplicate_n3_same_length() -> None:
        d = copy.deepcopy(base_data)
        d["prefix_6_9"][-1] = copy.deepcopy(d["prefix_6_9"][0])
        verify_core_math(d)

    results.append((3, "Duplicate n3 in prefix_6_9 while preserving count=192",
                    _expect_rejection("T3_duplicate_n3", test_3_duplicate_n3_same_length, "duplicate n3")))

    # Test 4: Tamper exponent e in a Pratt certificate factor
    def test_4_tamper_pratt_exponent() -> None:
        d = copy.deepcopy(base_data)
        d["prime_certificates"][pratt_key]["factors"][0]["e"] += 1
        verify_core_math(d)

    results.append((4, "Tamper Pratt factor exponent e -> e + 1",
                    _expect_rejection("T4_pratt_exponent", test_4_tamper_pratt_exponent, "does not divide N - 1")))

    # Test 5: Shrink F_2 in P72 Morrison certificate to only q1 (violates F_2 > sqrt(N)+1)
    def test_5_shrink_morrison_F2() -> None:
        d = copy.deepcopy(base_data)
        d["prime_certificates"][p72_key]["factors"] = [d["prime_certificates"][p72_key]["factors"][0]]
        verify_core_math(d)

    results.append((5, "Shrink Morrison F_2 on P72 to only q1 (< sqrt(N)+1)",
                    _expect_rejection("T5_morrison_F2_bound", test_5_shrink_morrison_F2, "F > sqrt(N) + 1")))

    # Test 6: Tamper a leaf prime <= 10^10 to a composite odd integer (100001 = 11 * 9091)
    def test_6_composite_leaf() -> None:
        composite_leaf = 100001
        require(composite_leaf == 11 * 9091, "Sanity: 100001 must be composite")
        verify_prime_certified(composite_leaf, {}, set(), set())

    results.append((6, "Composite leaf integer 100001 (= 11 * 9091) <= 10^10",
                    _expect_rejection("T6_composite_leaf", test_6_composite_leaf, "failed exact trial-division primality")))

    # Test 7: Delete a recursive sub-certificate node from prime_certificates
    def test_7_delete_subcert_node() -> None:
        d = copy.deepcopy(base_data)
        q1_key = d["prime_certificates"][p72_key]["factors"][0]["q"]
        del d["prime_certificates"][q1_key]
        verify_core_math(d)

    results.append((7, "Delete recursive sub-certificate node q1 of P72",
                    _expect_rejection("T7_missing_subcert", test_7_delete_subcert_node, "Missing primality certificate")))

    # Test 8: Duplicate the same prime factor q inside Morrison factors list
    def test_8_duplicate_morrison_q() -> None:
        d = copy.deepcopy(base_data)
        f0 = copy.deepcopy(d["prime_certificates"][p72_key]["factors"][0])
        d["prime_certificates"][p72_key]["factors"].append(f0)
        verify_core_math(d)

    results.append((8, "Duplicate factor q inside P72 Morrison factors list",
                    _expect_rejection("T8_duplicate_morrison_q", test_8_duplicate_morrison_q, "Duplicate factor q")))

    if verbose:
        print("\n" + "=" * 88)
        print("ADVERSARIAL NEGATIVE REGRESSION SUITE (8 / 8 FAIL-CLOSED TESTS)")
        print("=" * 88)
        for idx, desc, err_msg in results:
            short_msg = err_msg if len(err_msg) <= 96 else err_msg[:93] + "..."
            print(f"  [PASS {idx}/8] Rejected: {desc}")
            print(f"             Reason:   {short_msg}")
        print("  STATUS: 8 / 8 ADVERSARIAL NEGATIVE TESTS CLEANLY REJECTED (python -O safe)")


if __name__ == "__main__":
    args = sys.argv[1:]
    run_neg = False
    path_args = []
    for arg in args:
        if arg == "--run-negative-tests":
            run_neg = True
        else:
            path_args.append(arg)
    target_path = Path(path_args[0]) if path_args else DEFAULT_CERT_JSON
    verify_all_certificates(target_path, verbose=True)
    if run_neg:
        run_negative_tests(target_path, verbose=True)
