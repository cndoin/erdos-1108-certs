#!/usr/bin/env python3
"""
Zero-Dependency, Fail-Closed Deterministic Certificate Verifier for Erdős #1108 (r = 2, r = 3).

Design invariants:
  - Uses ONLY the Python standard library (json, math, pathlib, sys, time).
    Zero third-party libraries (no sympy, no gmpy2, no flint, no mpmath).
  - Zero bare `assert` statements: all checks use `require()`, so running under `python -O`
    cannot disable or bypass any check.
  - Zero probabilistic primality tests (no Miller-Rabin):
      * Every leaf prime q <= 10^10 is verified by exact trial division up to isqrt(q).
      * Every prime N > 10^10 is verified recursively via a deterministic Pocklington/Pratt
        (N - 1) or Morrison (N + 1) certificate tree with explicit cycle detection.
  - Directly recomputes F = n1! + n2! + n3! for all 217 exceptional-prefix triples
    ((6, 9, n3) for 10 <= n3 <= 201 and (10, 12, n3) for 13 <= n3 <= 37), plus the 2
    main-branch r = 3 stage-1 survivors and the 2 unique r = 2 powerful solutions.
"""
from __future__ import annotations

import json
import math
import sys
import time
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
DEFAULT_CERT_JSON = SCRIPT_DIR / "r3_prefix_certificates.json"
LEAF_TRIAL_LIMIT = 10_000_000_000  # 10^10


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
            require(F_part >= 2 and (F_part - 1) * (F_part - 1) > N,
                    f"Morrison bound F > sqrt(N) + 1 failed for N={N}")

            for entry in factors:
                q = int(entry["q"])
                P_luc = int(entry["P"])
                Q_luc = int(entry["Q"])
                D = P_luc * P_luc - 4 * Q_luc
                require(Q_luc != 0 and D != 0, f"Morrison requires nonzero Q and D for N={N}")
                require(math.gcd(N, 2 * Q_luc * D) == 1,
                        f"Morrison gcd(N, 2*Q*D) != 1 for N={N}, P={P_luc}, Q={Q_luc}")
                require(jacobi_symbol(D, N) == -1, f"Morrison Jacobi(D/N) != -1 for N={N}, P={P_luc}, Q={Q_luc}")
                U_full, _ = lucas_uv_mod(P_luc, Q_luc, N + 1, N)
                require(U_full == 0, f"Morrison U_{{N+1}} != 0 mod N for N={N}, q={q}")
                U_sub, _ = lucas_uv_mod(P_luc, Q_luc, (N + 1) // q, N)
                require(math.gcd(U_sub, N) == 1, f"Morrison gcd(U_{{(N+1)/q}}, N) != 1 for N={N}, q={q}")
    finally:
        visiting.remove(N)

    verified_cache.add(N)


def verify_all_certificates(cert_path: Path = DEFAULT_CERT_JSON, verbose: bool = True) -> dict:
    t0 = time.perf_counter()
    require(cert_path.exists(), f"Certificate file not found: {cert_path}")
    data = json.loads(cert_path.read_text(encoding="utf-8"))

    cert_map: dict[str, dict] = data.get("prime_certificates", {})
    require(isinstance(cert_map, dict), "prime_certificates must be a dict")

    verified_primes: set[int] = set()
    visiting: set[int] = set()

    # 1. Verify prefix (6, 9, n3) for 10 <= n3 <= 201 (192 cases) and (10, 12, n3) for 13 <= n3 <= 37 (25 cases)
    prefix_specs = [
        ("prefix_6_9", 6, 9, 10, 201, 192),
        ("prefix_10_12", 10, 12, 13, 37, 25),
    ]
    summary_stats = {}
    fact_cache = {k: math.factorial(k) for k in range(1, 205)}

    for key, n1, n2, lo, hi, expected_count in prefix_specs:
        entries = data.get(key)
        require(isinstance(entries, list), f"{key} must be a list")
        require(len(entries) == expected_count, f"{key}: expected {expected_count} entries, got {len(entries)}")

        seen_n3: set[int] = set()
        cat_counts = {
            "small_prime_factor": 0,
            "prime_cofactor": 0,
            "factored_composite_cofactor": 0,
        }
        cat_digits: dict[str, list[int]] = {k: [] for k in cat_counts}

        for row in entries:
            n3 = row.get("n3")
            require(isinstance(n3, int) and lo <= n3 <= hi, f"{key}: invalid n3={n3}")
            require(n3 not in seen_n3, f"{key}: duplicate n3={n3}")
            seen_n3.add(n3)

            cat = row.get("category")
            require(cat in cat_counts, f"{key} n3={n3}: invalid category {cat!r}")
            p = int(row["witness_prime_p"])
            require(str(p) == str(row["witness_prime_p"]), f"{key} n3={n3}: non-canonical decimal p")
            require(int(row["digits"]) == len(str(p)), f"{key} n3={n3}: digits field mismatch")

            # Deterministic primality proof
            verify_prime_certified(p, cert_map, verified_primes, visiting)

            # Direct exact factorial sum divisibility check: p | F and p^2 nmid F
            F = fact_cache[n1] + fact_cache[n2] + fact_cache[n3]
            require(F % p == 0, f"{key} n3={n3}: witness p={p} does not divide {n1}!+{n2}!+{n3}!")
            require(F % (p * p) != 0, f"{key} n3={n3}: p^2 divides {n1}!+{n2}!+{n3}!")

            cat_counts[cat] += 1
            cat_digits[cat].append(len(str(p)))

        require(seen_n3 == set(range(lo, hi + 1)), f"{key}: coverage set mismatch!")
        summary_stats[key] = {
            "total": expected_count,
            "counts": cat_counts,
            "digit_ranges": {
                k: ([min(v), max(v)] if v else None) for k, v in cat_digits.items()
            },
        }

    # 2. Verify main-branch r = 3 stage-1 survivors: (14, 17, 24) [p=283] and (16, 20, 22) [p=23]
    for (n1, n2, n3, p) in [(14, 17, 24, 283), (16, 20, 22, 23)]:
        verify_prime_certified(p, cert_map, verified_primes, visiting)
        F = fact_cache[n1] + fact_cache[n2] + fact_cache[n3]
        require(F % p == 0 and F % (p * p) != 0, f"Main-branch survivor {(n1, n2, n3)} failed p={p} check")

    # 3. Verify unique r = 2 powerful solutions: (2, 3) -> 8 = 2^3 and (4, 5) -> 144 = 12^2
    s23 = fact_cache[2] + fact_cache[3]
    require(s23 == 8 and 2 ** 3 == s23, "r=2 solution (2,3) failed")
    s45 = fact_cache[4] + fact_cache[5]
    require(s45 == 144 and 12 ** 2 == s45, "r=2 solution (4,5) failed")

    # Verify every certificate in cert_map is actually valid (no stale/corrupted certificates)
    for key_str in cert_map:
        verify_prime_certified(int(key_str), cert_map, verified_primes, visiting)

    elapsed = time.perf_counter() - t0
    n_big_certs = len(cert_map)
    n_leaf_primes = sum(1 for p in verified_primes if p <= LEAF_TRIAL_LIMIT)

    if verbose:
        print("=" * 84)
        print("ZERO-DEPENDENCY DETERMINISTIC CERTIFICATE AUDIT (stdlib only, fail-closed)")
        print("=" * 84)
        print(f"  Certificate file:        {cert_path}")
        print(f"  Prefix (6, 9, n3):       192 / 192 EXACT PASS  {summary_stats['prefix_6_9']['counts']}")
        print(f"    digit ranges:          {summary_stats['prefix_6_9']['digit_ranges']}")
        print(f"  Prefix (10, 12, n3):      25 / 25  EXACT PASS  {summary_stats['prefix_10_12']['counts']}")
        print(f"    digit ranges:          {summary_stats['prefix_10_12']['digit_ranges']}")
        print(f"  Total prefix cases:      217 / 217 EXACT PASS (zero open cases, zero duplicates)")
        print(f"  r = 3 main survivors:    (14,17,24) [p=283], (16,20,22) [p=23] PASS")
        print(f"  r = 2 unique solutions:  (2,3) [8=2^3], (4,5) [144=12^2] PASS")
        print(f"  Distinct primes proved:  {len(verified_primes)} total "
              f"({n_leaf_primes} leaves <= 10^10 by exact trial division, "
              f"{n_big_certs} primes > 10^10 by recursive Pocklington/Pratt/Morrison trees)")
        print(f"  Elapsed time:            {elapsed:.3f}s")
        print("  STATUS: 100% DETERMINISTICALLY VERIFIED (python -O safe)")

    return {
        "total_verified": 217,
        "summary_stats": summary_stats,
        "distinct_primes_verified": len(verified_primes),
        "big_certificates_verified": n_big_certs,
        "elapsed_sec": elapsed,
    }


if __name__ == "__main__":
    target_path = Path(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT_CERT_JSON
    verify_all_certificates(target_path, verbose=True)
