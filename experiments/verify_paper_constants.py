#!/usr/bin/env python3
"""
High-Precision Rigorous Interval-Arithmetic Verifier for Erdős #1108 Paper Constants
(Theorems 4 & 5 + Known (6, 9, n3) Prime Witnesses).

Uses `mpmath.iv` (outward-rounded arbitrary-precision interval arithmetic at 50 decimal digits)
so zero floating-point rounding errors can invalidate any inequality.

Verifies:
  1. Theorem 4 (r = 2, n1 >= 200,000, x = n1/2 >= 100,000 > 89,693):
     Dusart (2018) Prop. 5.4 + Thm. 4.2 (k = 4, eta_4 = 151.3):
         theta(n1) - theta(n2/2) > (n2 - n1) * ln(n2) + ln(2)
  2. Theorem 5 (r = 3, n1 >= 8,000,000, x = n1/2 >= 4,000,000 > 3,594,641):
     Dusart (2018) Prop. 5.4 + Thm. 4.2 (k = 2, eta_2 = 0.2):
       - Step 1: C1 bound on p2 - n2/2 <= C1 * n1 / ln^2(x) (both p2-1 >= n2/2 and p2-1 < n2/2),
                 C2 bound on n3 - n1 <= C2 * n1 / ln^2(x)
       - Step 2: theta(n1) - theta(n3/2) > (n3 - n1) * ln(n3) + ln(3)
       - Threshold monotonicity: n3/2 > n1/2 >= 4,000,000 > 3,594,641 and n3/2 < n1
  3. Cross-verification of all cracked (6, 9, n3) single-prime witnesses in
     `experiments/effective_r2_r3_summary.json` (strict primality, p | F, p^2 nmid F)
     and full 192-case prefix (6, 9) accounting.
"""
from __future__ import annotations

import json
import math
from pathlib import Path

import mpmath
import sympy

mpmath.iv.dps = 50
iv = mpmath.iv

SCRIPT_DIR = Path(__file__).resolve().parent
SUMMARY_JSON = SCRIPT_DIR / "effective_r2_r3_summary.json"


def iv_lo(x) -> mpmath.mpf:
    return mpmath.mpf(x.a)


def iv_hi(x) -> mpmath.mpf:
    return mpmath.mpf(x.b)


def deterministic_mr_u64(n: int) -> bool:
    if n < 2:
        return False
    bases = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in bases:
        if a % n == 0:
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


def verify_theorem_4() -> dict:
    """
    Verify Theorem 4 (r = 2) for all n1 >= 200,000 (x = n1/2 >= 100,000 > 89,693).
    """
    n1_min = iv.mpf(200_000)
    x_min = iv.mpf(100_000)
    assert iv_lo(x_min) > 89_693, "x_min must exceed Dusart Prop. 5.4 threshold 89,693"

    L = iv.log(x_min)
    ln2 = iv.log(iv.mpf(2))
    eta4 = iv.mpf("151.3")

    # Monotonicity: for all x >= x_min, L(x) = ln(x) >= L = ln(100,000).
    # LHS/n1 >= (1 - eta4 / (L + ln2)^4) - (1/2) * (1 + 1/L^3) * (1 + eta4 / L^4)
    # Note: every term subtracted is positive and strictly decreasing in L, so LHS/n1 is strictly increasing in L.
    lhs_term1 = iv.mpf(1) - eta4 / ((L + ln2) ** 4)
    lhs_term2 = (iv.mpf(1) / iv.mpf(2)) * (iv.mpf(1) + iv.mpf(1) / (L ** 3)) * (iv.mpf(1) + eta4 / (L ** 4))
    lhs_coeff = lhs_term1 - lhs_term2

    # Also compute conservative LHS using L^4 in both terms (even simpler for paper prose)
    lhs_coeff_simple = (iv.mpf(1) - eta4 / (L ** 4)) - lhs_term2

    # RHS/n1 <= (L + ln2 + ln(1 + 1/L^3)) / L^3 + ln2 / n1_min
    # Strictly decreasing in L (and in n1).
    ln_n2_over_1 = L + ln2 + iv.log(iv.mpf(1) + iv.mpf(1) / (L ** 3))
    rhs_coeff = ln_n2_over_1 / (L ** 3) + ln2 / n1_min

    margin_coeff = lhs_coeff - rhs_coeff
    ratio = lhs_coeff / rhs_coeff
    min_abs_margin = margin_coeff * n1_min

    # Strict interval assertions
    assert iv_lo(lhs_coeff) > iv_hi(rhs_coeff), "Theorem 4 inequality failed!"
    assert iv_lo(lhs_coeff_simple) > iv_hi(rhs_coeff), "Theorem 4 simple inequality failed!"
    assert iv_lo(min_abs_margin) > 0

    return {
        "n1_min": 200_000,
        "x_min": 100_000,
        "L_lo": str(mpmath.nstr(iv_lo(L), 12)),
        "lhs_coeff_lo": str(mpmath.nstr(iv_lo(lhs_coeff), 12)),
        "lhs_coeff_simple_lo": str(mpmath.nstr(iv_lo(lhs_coeff_simple), 12)),
        "rhs_coeff_hi": str(mpmath.nstr(iv_hi(rhs_coeff), 12)),
        "margin_coeff_lo": str(mpmath.nstr(iv_lo(margin_coeff), 12)),
        "safety_ratio_lo": str(mpmath.nstr(iv_lo(ratio), 8)),
        "min_abs_margin_at_200k_lo": str(mpmath.nstr(iv_lo(min_abs_margin), 12)),
    }


def verify_theorem_5() -> dict:
    """
    Verify Theorem 5 (r = 3) for all n1 >= 8,000,000 (x = n1/2 >= 4,000,000 > 3,594,641).
    """
    n1_min = iv.mpf(8_000_000)
    x_min = iv.mpf(4_000_000)
    dusart_k2_thresh = iv.mpf(3_594_641)
    assert iv_lo(x_min) > iv_hi(dusart_k2_thresh), "x_min must exceed Dusart Thm 4.2 (k=2) threshold 3,594,641"
    assert iv_lo(x_min) > 89_693, "x_min must exceed Dusart Prop. 5.4 threshold 89,693"

    L = iv.log(x_min)
    ln2 = iv.log(iv.mpf(2))
    ln3 = iv.log(iv.mpf(3))
    eta2 = iv.mpf("0.2")

    # --- Step 1: Bound p2 - n2/2 and n3 - n1 ---
    # By Prop. 5.4 and Lean `three_term_n2_upper_bound`:
    #   n2 - n1 <= n1 / L^3,   x < n2/2 <= x*(1 + 1/L^3),   n2 <= n1*(1 + 1/L^3).
    # Upper bound on ln(A2) / (n1 / L^2):
    #   ln(A2) <= (n2 - n1)*ln(n2) + ln(2)
    #          <= (n1 / L^3) * (L + ln2 + ln(1 + 1/L^3)) + ln2
    #          =  (n1 / L^2) * (1 + (ln2 + ln(1 + 1/L^3))/L + L^2 * ln2 / n1)
    ln_A2_scaled = (
        iv.mpf(1)
        + (ln2 + iv.log(iv.mpf(1) + iv.mpf(1) / (L ** 3))) / L
        + (L ** 2) * ln2 / n1_min
    )

    # Case 1A: p2 - 1 < n2/2  =>  p2 - n2/2 < 1 = (L^2 / n1) * (n1 / L^2) <= (L^2 / n1_min) * (n1 / L^2).
    c1_case_1a = (L ** 2) / n1_min

    # Case 1B: p2 - 1 >= n2/2 > x >= 4,000,000 > 3,594,641.
    # Both (p2 - 1) and (n2/2) exceed 3,594,641, so Dusart k=2 (eta_2 = 0.2) applies to both:
    #   theta(p2 - 1) >= (p2 - 1) * (1 - eta2 / L^2)
    #   theta(n2/2)   <= (n2/2)   * (1 + eta2 / L^2)
    # Exact algebraic rearrangement:
    #   (p2 - 1 - n2/2) * (1 - eta2 / L^2) - (2*eta2 / L^2) * (n2/2) <= theta(p2 - 1) - theta(n2/2) <= ln(A2).
    # Since n2/2 <= (n1/2) * (1 + 1/L^3):
    #   (2*eta2 / L^2) * (n2/2) <= eta2 * (1 + 1/L^3) * (n1 / L^2).
    # Hence:
    #   p2 - n2/2 <= 1 + [ln(A2) + eta2*(1 + 1/L^3)*(n1/L^2)] / (1 - eta2 / L^2)
    #             <= C1 * (n1 / L^2),
    c1_case_1b = c1_case_1a + (ln_A2_scaled + eta2 * (iv.mpf(1) + iv.mpf(1) / (L ** 3))) / (iv.mpf(1) - eta2 / (L ** 2))

    # Clearly Case 1B strictly dominates Case 1A
    assert iv_lo(c1_case_1b) > iv_hi(c1_case_1a)
    C1 = c1_case_1b

    # Also verify monotonicity of C1(x):
    # Notice L^2 / (2*x) is strictly decreasing for L > 2 (since d/dx (ln^2 x / x) = (2 ln x - ln^2 x)/x^2 < 0 for ln x > 2),
    # and every other term in C1 is manifestly strictly decreasing in L = ln(x) for L >= 15.20 > 2!
    assert iv_lo(L) > 2

    # By Lean `three_term_n3_upper_bound`, n3 < 2*p2, so:
    #   n3 - n1 < 2*(p2 - n2/2) + (n2 - n1) <= (2*C1 + 1/L) * (n1 / L^2) = C2 * (n1 / L^2).
    C2 = iv.mpf(2) * C1 + iv.mpf(1) / L

    # Check threshold & range monotonicity for n3/2:
    #   n3/2 > n1/2 = x >= 4,000,000 > 3,594,641 (so Dusart k=2 applies to n3/2 and n1!)
    #   n3/2 <= (n1/2) * (1 + C2 / L^2) < n1 (since C2 / L^2 < 1!)
    n3_ratio_hi = iv.mpf(1) + C2 / (L ** 2)
    assert iv_hi(n3_ratio_hi) < 2, "Must have n3 < 2*n1 (i.e. n3/2 < n1)!"

    # --- Step 2: Verify theta(n1) - theta(n3/2) > (n3 - n1)*ln(n3) + ln(3) ---
    # LHS/n1 >= (1 - eta2 / (L + ln2)^2) - (1/2)*(1 + C2/L^2)*(1 + eta2/L^2)
    # Strictly increasing in L (all subtracted terms are positive and strictly decreasing in L).
    lhs_term1 = iv.mpf(1) - eta2 / ((L + ln2) ** 2)
    lhs_term2 = (iv.mpf(1) / iv.mpf(2)) * n3_ratio_hi * (iv.mpf(1) + eta2 / (L ** 2))
    lhs_coeff = lhs_term1 - lhs_term2

    # Conservative LHS using L^2 in both terms:
    lhs_coeff_simple = (iv.mpf(1) - eta2 / (L ** 2)) - lhs_term2

    # RHS/n1 <= (C2 / L^2) * (L + ln2 + ln(1 + C2/L^2)) + ln(3) / n1_min
    # Strictly decreasing in L and n1.
    ln_n3_bound = L + ln2 + iv.log(n3_ratio_hi)
    rhs_coeff = (C2 / (L ** 2)) * ln_n3_bound + ln3 / n1_min

    margin_coeff = lhs_coeff - rhs_coeff
    ratio = lhs_coeff / rhs_coeff
    min_abs_margin = margin_coeff * n1_min

    assert iv_lo(lhs_coeff) > iv_hi(rhs_coeff), "Theorem 5 inequality failed!"
    assert iv_lo(lhs_coeff_simple) > iv_hi(rhs_coeff), "Theorem 5 simple inequality failed!"
    assert iv_lo(min_abs_margin) > 0

    return {
        "n1_min": 8_000_000,
        "x_min": 4_000_000,
        "L_lo": str(mpmath.nstr(iv_lo(L), 12)),
        "ln_A2_scaled_hi": str(mpmath.nstr(iv_hi(ln_A2_scaled), 12)),
        "C1_case_1a_hi": str(mpmath.nstr(iv_hi(c1_case_1a), 12)),
        "C1_hi": str(mpmath.nstr(iv_hi(C1), 12)),
        "C2_hi": str(mpmath.nstr(iv_hi(C2), 12)),
        "n3_over_n1_hi": str(mpmath.nstr(iv_hi(n3_ratio_hi), 12)),
        "lhs_coeff_lo": str(mpmath.nstr(iv_lo(lhs_coeff), 12)),
        "lhs_coeff_simple_lo": str(mpmath.nstr(iv_lo(lhs_coeff_simple), 12)),
        "rhs_coeff_hi": str(mpmath.nstr(iv_hi(rhs_coeff), 12)),
        "margin_coeff_lo": str(mpmath.nstr(iv_lo(margin_coeff), 12)),
        "safety_ratio_lo": str(mpmath.nstr(iv_lo(ratio), 8)),
        "min_abs_margin_at_8M_lo": str(mpmath.nstr(iv_lo(min_abs_margin), 12)),
    }


def pratt_certify_prime(p: int, _cache: dict[int, bool] | None = None) -> bool:
    """
    100% deterministic primality proof via Pratt / Lucas certificate:
      - For p < 2^64: deterministic Miller-Rabin (Sinclair 2011) + trial check.
      - For p >= 2^64: completely factor p - 1 = prod q_i^e_i (via FLINT or SymPy),
        recursively prove each q_i is prime, and exhibit a primitive root / Lucas witness a
        with a^(p-1) == 1 (mod p) and a^((p-1)/q_i) != 1 (mod p) for all q_i | (p-1).
    """
    if _cache is None:
        _cache = {}
    if p in _cache:
        return _cache[p]
    if p < 2:
        return False
    if p < (1 << 64):
        ok = deterministic_mr_u64(p)
        _cache[p] = ok
        return ok
    # Factor p - 1 completely
    try:
        import flint
        fac = [(int(q), int(e)) for q, e in flint.fmpz(p - 1).factor()]
    except ImportError:
        fac = sorted(sympy.factorint(p - 1).items())
    prod_check = 1
    for q, e in fac:
        prod_check *= q ** e
    if prod_check != p - 1:
        return False
    primes_pm1 = [q for q, _ in fac]
    for q in primes_pm1:
        if not pratt_certify_prime(q, _cache):
            return False
    # Find Lucas witness a in [2, 1000] with a^(p-1) == 1 (mod p) and a^((p-1)/q) != 1 (mod p)
    for a in range(2, 1000):
        if pow(a, p - 1, p) != 1:
            return False
        if all(pow(a, (p - 1) // q, p) != 1 for q in primes_pm1):
            _cache[p] = True
            return True
    return False


def verify_6_9_witnesses_and_coverage() -> dict:
    """
    Independently verify:
      1. All 12 hard witnesses recorded in `effective_r2_r3_summary.json` satisfy:
         100% deterministic Pratt primality proof, p | F, p^2 nmid F.
      2. Full 192-case prefix (6, 9) range 10 <= n3 <= 201: every single case outside
         `remaining_open_for_powerful` has an exact verified single-prime witness p || F(n3).
    """
    data = json.loads(SUMMARY_JSON.read_text(encoding="utf-8"))
    p69 = data["r3_exceptional_non_powerful_prefixes"]["prefix_6_9"]
    hard_witnesses = {int(w["n3"]): int(w["witness_prime_p"]) for w in p69["hard_12_verified_witnesses"]}
    open_set = set(int(x) for x in p69["remaining_open_for_powerful"])

    # Verify all hard witnesses from JSON with deterministic Pratt certificate
    pratt_cache: dict[int, bool] = {}
    for n3, p in sorted(hard_witnesses.items()):
        F = math.factorial(6) + math.factorial(9) + math.factorial(n3)
        assert pratt_certify_prime(p, pratt_cache), f"Witness p={p} for n3={n3} failed Pratt primality proof!"
        assert F % p == 0, f"Witness p={p} does not divide F({n3})!"
        assert F % (p * p) != 0, f"Witness p^2 divides F({n3})!"

    # Also independently audit ALL 192 values of n3 in [10, 201]
    small_witnesses = {}
    known_mid = {
        34: 4335210301,
        52: 2130521999,
        53: 1929235177,
        56: 86787433,
        76: 6050599,
        97: 65222893,
        100: 324637309,
    }
    small_primes = list(sympy.primerange(7, 200_000))
    for n3 in range(10, 202):
        if n3 in hard_witnesses or n3 in open_set:
            continue
        F = math.factorial(6) + math.factorial(9) + math.factorial(n3)
        # First check 101 (eliminates 100 of 101 values in [101, 201])
        if F % 101 == 0 and F % (101 * 101) != 0:
            small_witnesses[n3] = 101
            continue
        if n3 in known_mid:
            q = known_mid[n3]
            assert deterministic_mr_u64(q) and bool(sympy.isprime(q))
            assert F % q == 0 and F % (q * q) != 0
            small_witnesses[n3] = q
            continue
        # Strip 720 * 5^e * 101^e -> cofactor M
        M = 505 + math.prod(range(7, n3 + 1))
        for sp in (5, 101):
            while M % sp == 0:
                M //= sp
        found_p = None
        for q in small_primes:
            if q * q > M:
                break
            if M % q == 0:
                e = 0
                while M % q == 0:
                    M //= q
                    e += 1
                if e == 1:
                    found_p = q
                    break
        if found_p is None and M > 1:
            if sympy.isprime(M) and F % M == 0 and F % (M * M) != 0:
                found_p = M
            elif M.bit_length() <= 100:
                fac = sympy.factorint(M)
                singles = [p for p, e in fac.items() if e == 1 and F % p == 0 and F % (p * p) != 0]
                if singles:
                    found_p = min(singles)
            else:
                for q in sympy.primerange(200_000, 5_100_000):
                    if F % q == 0 and F % (q * q) != 0:
                        found_p = q
                        break
        assert found_p is not None, f"Missing witness for n3={n3}!"
        assert F % found_p == 0 and F % (found_p * found_p) != 0
        small_witnesses[n3] = found_p

    covered = len(hard_witnesses) + len(small_witnesses)
    assert covered + len(open_set) == 192
    assert covered == p69["disproved_count"]
    return {
        "hard_witnesses_verified": len(hard_witnesses),
        "other_witnesses_verified": len(small_witnesses),
        "total_disproved": covered,
        "total_cases": 192,
        "remaining_open": sorted(open_set),
    }


def main() -> None:
    print("=" * 84)
    print("HIGH-PRECISION INTERVAL ARITHMETIC AUDIT (mpmath.iv, 50 decimal digits)")
    print("=" * 84)

    t4 = verify_theorem_4()
    print("\n[1] Theorem 4 (r = 2, n1 >= 200,000; Dusart 2018 Prop. 5.4 + Thm. 4.2 k=4, eta_4=151.3)")
    print(f"    x_min = {t4['x_min']:,} > 89,693,  L = ln(x_min) >= {t4['L_lo']}")
    print(f"    LHS/n1 lower bound (exact):        >= {t4['lhs_coeff_lo']}")
    print(f"    LHS/n1 lower bound (simple L^4):   >= {t4['lhs_coeff_simple_lo']}")
    print(f"    RHS/n1 upper bound:                <= {t4['rhs_coeff_hi']}")
    print(f"    Normalized margin (LHS-RHS)/n1:    >= {t4['margin_coeff_lo']}  (safety ratio >= {t4['safety_ratio_lo']}x)")
    print(f"    Absolute margin at n1 = 200,000:   >= {t4['min_abs_margin_at_200k_lo']}")
    print("    STATUS: RIGOROUSLY CERTIFIED FOR ALL n1 >= 200,000")

    t5 = verify_theorem_5()
    print("\n[2] Theorem 5 (r = 3, n1 >= 8,000,000; Dusart 2018 Prop. 5.4 + Thm. 4.2 k=2, eta_2=0.2)")
    print(f"    x_min = {t5['x_min']:,} > 3,594,641 > 89,693,  L = ln(x_min) >= {t5['L_lo']}")
    print(f"    Step 1 (p2 - n2/2 and n3 - n1 bounds):")
    print(f"      ln(A2) / (n1 / L^2)              <= {t5['ln_A2_scaled_hi']}")
    print(f"      Case 1A (p2 - 1 < n2/2): C1_A    <= {t5['C1_case_1a_hi']}")
    print(f"      Case 1B (p2 - 1 >= n2/2): C1     <= {t5['C1_hi']}   (so p2 - n2/2 <= C1 * n1 / L^2)")
    print(f"      Combined n3 bound:       C2      <= {t5['C2_hi']}   (so n3 - n1   <= C2 * n1 / L^2)")
    print(f"      Threshold monotonicity:  n3/n1   <= {t5['n3_over_n1_hi']} < 2  (hence 3,594,641 < 4,000,000 <= n1/2 < n3/2 < n1)")
    print(f"    Step 2 (theta(n1) - theta(n3/2) > (n3 - n1)*ln(n3) + ln(3)):")
    print(f"      LHS/n1 lower bound (exact):      >= {t5['lhs_coeff_lo']}")
    print(f"      LHS/n1 lower bound (simple L^2): >= {t5['lhs_coeff_simple_lo']}")
    print(f"      RHS/n1 upper bound:              <= {t5['rhs_coeff_hi']}")
    print(f"      Normalized margin (LHS-RHS)/n1:  >= {t5['margin_coeff_lo']}  (safety ratio >= {t5['safety_ratio_lo']}x)")
    print(f"      Absolute margin at n1 = 8,000,000: >= {t5['min_abs_margin_at_8M_lo']}")
    print("    STATUS: RIGOROUSLY CERTIFIED FOR ALL n1 >= 8,000,000")

    w69 = verify_6_9_witnesses_and_coverage()
    print("\n[3] Prefix (6, 9, n3) Witness & Coverage Cross-Audit (10 <= n3 <= 201)")
    print(f"    Hard witnesses verified from JSON: {w69['hard_witnesses_verified']} / {w69['hard_witnesses_verified']} PASS")
    print(f"    Remaining small/mid witnesses:     {w69['other_witnesses_verified']} / {w69['other_witnesses_verified']} PASS")
    print(f"    Total disproved:                   {w69['total_disproved']} / {w69['total_cases']}  (open: {w69['remaining_open']})")
    print("    STATUS: 100% EXACT VERIFICATION PASSED")


if __name__ == "__main__":
    main()
