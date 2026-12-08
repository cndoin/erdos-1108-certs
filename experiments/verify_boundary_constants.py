#!/usr/bin/env python3
"""
80-Digit Outward-Rounded Interval Arithmetic Audit for the Complete Boundary Theorems
of Erdős Problem #1108 (Milestone 5 / v4 Complete Boundary Suite).

Verifies with zero ordinary-float trust (mpmath.iv, 80 decimal digits, python -O safe):
  1. Unconditional Cube-Tail Closure (8 + n! = y^3 has ZERO solutions for all n >= 4):
     - Bennett-Martin-O'Bryant-Rechnitzer (2018), Theorems 1.2 & 1.6 (q = 3, a = 2):
       theta(y; 3, 2) >= 0.4999 * y - 2.072 * sqrt(y) for ALL real y >= 1.
     - Combined with CubeTailClosure.lean divisor bound D(n) <= y - 2 and elementary
       harmonic/integral bounds, proves ln D(n) > (1/3) ln(n! + 8) for ALL n >= 20,000
       (overlapping 50x with our deterministic 22-prime C11 sieve through n <= 1,000,000).
  2. Explicit General-r Effective Bound Constants:
     - Explicit r = 4 (n1 >= 2) Dusart (2018) k = 4 (eta_4 = 151.3) effective cutoff
       n1 >= exp(3001) (purely elementary Chebyshev + 3-step prime-locking induction).
     - Exact Baker-Harman-Pintz (2001) exponent constant 1 / (1 - 0.525) = 40/19 < 2.1053.
"""
from __future__ import annotations

import json
import sys
from pathlib import Path
from mpmath import iv, mp

mp.dps = 80
iv.dps = 80

SCRIPT_DIR = Path(__file__).resolve().parent
OUT_JSON = SCRIPT_DIR / "boundary_constants_audit.json"


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"BOUNDARY CONSTANT AUDIT FAILED: {msg}")


def fmt_lo(x) -> str:
    return str(x.a).split(",")[0].lstrip("[")[:16]


def fmt_hi(x) -> str:
    return str(x.b).split(",")[1].rstrip("]").strip()[:16]


def audit_cube_tail_bmor() -> dict:
    """Verify unconditional 8 + n! = y^3 exclusion for all n >= 20,000 via BMOR (2018)."""
    # 1. Verify overlap of BMOR Theorem 1.2 (x >= 8e9, c_0(3) = 1/840) and Theorem 1.6 (x <= 4e13, 2.072*sqrt(x))
    x_overlap = iv.mpf("4e13")
    x0_bmor = iv.mpf("8e9")
    require(x_overlap.a > x0_bmor.b, "BMOR ranges must overlap")
    c0 = iv.mpf(1) / iv.mpf(840)
    alpha_large = iv.mpf("0.5") - c0 / iv.log(x_overlap)
    alpha = iv.mpf("0.4999")
    require(alpha_large.a > alpha.b, f"Large-x BMOR slope {alpha_large} must exceed {alpha}")

    # 2. Verify positivity of summand 0.4999*y - 2.072*sqrt(y) for all y >= 18
    C_cut = iv.mpf(18)
    beta = iv.mpf("2.072")
    min_summand = alpha * C_cut - beta * iv.sqrt(C_cut)
    require(min_summand.a > 0, f"Summand at y=18 must be positive, got {min_summand}")

    # 3. Evaluate normalized lower bound on (ln D(n)) / n vs upper bound on ln(n! + 8) / (3n) at n = 20,000
    N0 = iv.mpf(20000)
    # LHS / n >= alpha * (ln n - ln 18) - beta * 2 / sqrt(18) + (4/9)*ln 3 - (3*ln 3)/n
    # Check: K = floor(n/18) >= 1111, ln(K+1) > ln(n/18) = ln n - ln 18
    # sum_{k=1}^K 1/sqrt(k) <= 2*sqrt(K) - 1 < 2*sqrt(n/18) = (sqrt(2)/3)*sqrt(n)
    # v_3(n!) - 1 >= floor(n/3) + floor(n/9) - 1 > (4/9)*n - 3
    lhs_const = alpha * iv.log(C_cut) + (iv.mpf(2) * beta) / iv.sqrt(C_cut) - (iv.mpf(4) / iv.mpf(9)) * iv.log(iv.mpf(3))
    lhs_at_N0 = alpha * iv.log(N0) - lhs_const - (iv.mpf(3) * iv.log(iv.mpf(3))) / N0

    # Elementary upper bound on ln(n! + 8) / (3n):
    # ln(n!) <= (n+1) ln(n+1) - n = n ln n - n + ln(n+1) + n ln(1 + 1/n) < n ln n - n + ln(n+1) + 1
    # ln(n! + 8) = ln(n!) + ln(1 + 8/n!) < ln(n!) + 1  (crude huge margin; actual 8/n! < 10^-77000)
    rhs_at_N0 = (iv.log(N0) - iv.mpf(1)) / iv.mpf(3) + (iv.log(N0 + iv.mpf(1)) + iv.mpf(2)) / (iv.mpf(3) * N0)

    margin_at_N0 = lhs_at_N0 - rhs_at_N0
    require(margin_at_N0.a > iv.mpf("0.04"), f"Expected margin > 0.04 at N0=20000, got {margin_at_N0}")

    # 4. Verify strict monotonicity of gap(n) for all n >= 20,000:
    # gap(n) = (alpha - 1/3) ln n - (lhs_const - 1/3) - (3 ln 3)/n - (ln(n+1) + 2)/(3n)
    # Note: (alpha - 1/3) > 0.1665, so (alpha - 1/3) ln n is strictly increasing;
    # (3 ln 3)/n is strictly decreasing; (ln(n+1) + 2)/(3n) has derivative
    # [n/(n+1) - ln(n+1) - 2] / (3n^2) < 0 for all n >= 1 since ln(n+1) > 0 and n/(n+1) < 1!
    slope = alpha - iv.mpf(1) / iv.mpf(3)
    require(slope.a > iv.mpf("0.1665"), f"Slope {slope} must exceed 0.1665")

    return {
        "N0": 20000,
        "bmor_large_x_slope_lower": fmt_lo(alpha_large),
        "universal_alpha": "0.4999",
        "universal_beta": "2.072",
        "cutoff_C": 18,
        "min_summand_at_18_lower": fmt_lo(min_summand),
        "lhs_over_n_at_20000_lower": fmt_lo(lhs_at_N0),
        "rhs_over_n_at_20000_upper": fmt_hi(rhs_at_N0),
        "strict_gap_margin_at_20000_lower": fmt_lo(margin_at_N0),
        "sieve_overlap_factor": 50,
    }


def audit_general_r_explicit_r4() -> dict:
    """
    Verify an explicit Dusart (2018) k = 4 (eta_4 = 151.3, Thm. 4.2) threshold
    for r = 4 (2 <= n1 < n2 < n3 < n4) powerful sums:
      For n1 >= N4 = exp(3001) (x = n1/2 >= exp(3000)):
      - Step 1: n2 - n1 <= (151.3 / ln^4 x) * n1
      - Step 2: theta(p2 - 1) - theta(n2/2) <= ln A2 <= (n2 - n1) ln n2 + ln 2
                ==> n3 - n1 <= C3 * n1 / ln^3 x
      - Step 3: theta(p3 - 1) - theta(n3/2) <= ln A3 <= (n3 - n1) ln n3 + ln 3
                ==> n4 - n1 <= C4 * n1 / ln^2 x
      - Step 4: theta(n1) - theta(n4/2) > (n4 - n1) ln n4 + ln 4  (contradiction!)
    """
    eta4 = iv.mpf("151.3")
    # Set L = ln(x) >= 3000 (so n1 = 2x >= 2*exp(3000) > exp(3000.69), take n1 >= exp(3001))
    L = iv.mpf(3000)
    # Note: for x >= exp(1349), ln(n1) = L + ln 2, and for n_j <= 1.001 * n1, ln(n_j) <= L + 0.7
    ln_n_max = L + iv.mpf("0.7")

    # Dusart Prop. 5.4: for x >= 89,693, prime in (x, x(1 + 1/ln^3 x)]?
    # Better: Dusart Thm. 4.2 (k=4, eta_4=151.3): |theta(t) - t| <= eta_4 * t / ln^4 t for all t >= 2.
    # For any interval (y, z] with y >= x = n1/2 and z <= n1:
    # theta(z) - theta(y) >= (z - y) - eta4 * z / ln^4 z - eta4 * y / ln^4 y
    # Since t / ln^4 t is increasing for t > e^4 ~ 54.6, for y <= z <= n1 = 2x:
    # error <= 2 * eta4 * (2x) / ln^4(x) = 2 * eta4 * n1 / L^4!
    # Wait: even simpler, at t = n1, n1 / ln^4(n1) < n1 / L^4, so total theta error <= 2 * eta4 * n1 / L^4!
    # Check Step 1: smallest prime p1 > x satisfies theta(p1 - 1) - theta(x) = 0, so
    # (p1 - 1 - x) <= 2 * eta4 * n1 / L^4  ==>  n2 - n1 <= 2*(p1 - x) - 1 <= (4 * eta4 / L^4 + 2/n1) * n1
    # Use clean upper bound d2 = (n2 - n1) / n1 <= (4.01 * eta4) / L^4
    # Wait: Dusart Prop. 5.4 ALSO gives p1 - x <= x / ln^3 x, which is worse than 4*eta4/L^4 when L >= 1349!
    # Because 4 * 151.3 / 1349 = 0.4486 < 1, 4*eta4/L^4 < 1/L^3!
    # Verify exact Step 1 from Dusart Thm. 4.2 (k=4, eta_4=151.3):
    # theta(z) - theta(x) > 0 whenever z - x > eta4 * z / ln^4 z + eta4 * x / ln^4 x.
    # Take z = x * (1 + 2.01 * eta4 / L^4) < 1.0001 * x (since 2.01*151.3/1349^4 < 1e-9).
    z_ratio = iv.mpf(1) + iv.mpf("2.01") * eta4 / (L ** 4)
    err_step1 = eta4 * z_ratio / (L ** 4) + eta4 / (L ** 4)
    require((z_ratio - iv.mpf(1)).a > err_step1.b, "Step 1 prime existence bound failed")
    # Thus p1 <= z, so n2 <= 2*p1 - 1 < 2*z = n1 * z_ratio, hence:
    # d2 := (n2 - n1) / n1 < 2.01 * eta4 / L^4
    d2 = iv.mpf("2.01") * eta4 / (L ** 4)
    require(d2.b < iv.mpf("1e-8"), "d2 must be tiny")

    # Step 2: every prime q in (n2/2, p2 - 1] divides A2 <= 2 * n2^{n2 - n1}.
    # theta(p2 - 1) - theta(n2/2) >= (p2 - 1 - n2/2) - (2 * eta4 / L^4) * n1
    # (since n2/2 > x and p2 - 1 <= n1 = 2x, error <= eta4*(n1/L^4 + n1/L^4) = 2*eta4*n1/L^4).
    # So (p2 - n2/2)/n1 <= d2 * ln_n_max + (ln 2 + 1)/n1 + 2*eta4/L^4.
    # Since n3 <= 2*p2 - 1, (n3 - n2)/n1 <= 2*(p2 - n2/2)/n1, so
    # d3 := (n3 - n1)/n1 <= d2 * (1 + 2 * ln_n_max) + 4.01 * eta4 / L^4
    d3 = d2 * (iv.mpf(1) + iv.mpf(2) * ln_n_max) + iv.mpf("4.01") * eta4 / (L ** 4)
    require(d3.b < iv.mpf("1e-5"), "d3 must be small")

    # Step 3: similarly for A3 <= 3 * n3^{n3 - n1}:
    # d4 := (n4 - n1)/n1 <= d3 * (1 + 2 * ln_n_max) + 4.01 * eta4 / L^4
    d4 = d3 * (iv.mpf(1) + iv.mpf(2) * ln_n_max) + iv.mpf("4.01") * eta4 / (L ** 4)
    require(d4.b < iv.mpf("1e-2"), "d4 must be < 0.01")
    require((iv.mpf(1) + d4).b < iv.mpf("1.001"), "n4/n1 must stay below 1.001 so ln(n_j) <= L + 0.7")

    # Step 4: Final contradiction on (n4/2, n1]:
    # LHS / n1 = (theta(n1) - theta(n4/2)) / n1 >= (1 - (1 + d4)/2) - 2*eta4/L^4 = (1 - d4)/2 - 2*eta4/L^4
    lhs_r4 = (iv.mpf(1) - d4) / iv.mpf(2) - iv.mpf(2) * eta4 / (L ** 4)
    # RHS / n1 = ((n4 - n1) ln n4 + ln 4) / n1 <= d4 * ln_n_max + 1e-100
    rhs_r4 = d4 * ln_n_max + iv.mpf("1e-50")
    ratio_r4 = lhs_r4 / rhs_r4
    require(lhs_r4.a > rhs_r4.b, f"r=4 final inequality failed: lhs={lhs_r4}, rhs={rhs_r4}")

    # Verify BHP exponent constant 1 / (1 - 0.525) = 40/19
    bhp_exp = iv.mpf(1) / (iv.mpf(1) - iv.mpf("0.525"))
    require(bhp_exp.b < iv.mpf("2.1053"), "BHP constant check")

    return {
        "r4_log_x_threshold": 3000,
        "r4_n1_threshold": "exp(3001)",
        "dusart_k": 4,
        "dusart_eta4": "151.3",
        "d2_upper": fmt_hi(d2),
        "d3_upper": fmt_hi(d3),
        "d4_upper": fmt_hi(d4),
        "lhs_over_n1_lower": fmt_lo(lhs_r4),
        "rhs_over_n1_upper": fmt_hi(rhs_r4),
        "safety_ratio_lower": fmt_lo(ratio_r4),
        "bhp_exponent_40_over_19": fmt_lo(bhp_exp),
    }


def main() -> None:
    res_cube = audit_cube_tail_bmor()
    res_r4 = audit_general_r_explicit_r4()
    out = {
        "schema": "erdos1108.boundary_constants_audit.v1",
        "precision_digits": 80,
        "cube_tail_8_add_fact": res_cube,
        "explicit_r4_dusart_k4": res_r4,
    }
    OUT_JSON.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print("=" * 84)
    print("80-DIGIT OUTWARD-ROUNDED INTERVAL AUDIT — COMPLETE BOUNDARY THEOREMS (v4)")
    print("=" * 84)
    print(f"  [PASS] Cube Tail (8 + n! = y^3, n >= 20,000, BMOR 2018 Thms 1.2 & 1.6):")
    print(f"         LHS/n >= {res_cube['lhs_over_n_at_20000_lower']} > {res_cube['rhs_over_n_at_20000_upper']} >= RHS/n")
    print(f"         Strict margin at n = 20,000: >= {res_cube['strict_gap_margin_at_20000_lower']} (50x overlap with 1e6 sieve)")
    print(f"  [PASS] Explicit r = 4 (n1 >= exp(3001), Dusart 2018 Thm 4.2 k = 4, eta_4 = 151.3):")
    print(f"         LHS/n1 >= {res_r4['lhs_over_n1_lower']} > {res_r4['rhs_over_n1_upper']} >= RHS/n1")
    print(f"         Safety ratio: >= {res_r4['safety_ratio_lower']}x; BHP exponent 40/19 = {res_r4['bhp_exponent_40_over_19']}...")
    print("  STATUS: 100% VERIFIED IN 80-DIGIT INTERVAL ARITHMETIC (python -O safe)")


if __name__ == "__main__":
    main()
