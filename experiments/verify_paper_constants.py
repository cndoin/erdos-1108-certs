#!/usr/bin/env python3
"""
High-Precision Rigorous Interval-Arithmetic Verifier for Erdős #1108 Paper Constants
(Theorems 4 & 5) + Chained 217/217 Deterministic Certificate Verification.

Security & precision invariants:
  - Explicitly sets BOTH `mpmath.mp.dps = 80` and `mpmath.iv.dps = 80` so no endpoint is ever
    silently truncated to 15-digit default precision.
  - Startup self-check verifies `iv.log(iv.mpf(4_000_000))` has strictly separated endpoints
    with width `0 < delta < 1e-75`.
  - All inequality checks use native `iv` strict ordering (`(x > y) is True`, i.e., `x.a > y.b`
    at full 80-digit outward-rounded interval precision) and fail-closed `require()` (zero bare
    `assert`, so `python -O` cannot bypass any check).
  - Certifies BOTH exact unrounded interval bounds AND clean hand-verifiable rational bounds
    for Theorems 4 & 5, then calls `verify_certificates.verify_all_certificates()` to validate
    all 217/217 exceptional-prefix witnesses with zero open cases.
"""
from __future__ import annotations

import sys
from fractions import Fraction
from pathlib import Path

import mpmath

# CRITICAL: set BOTH mp.dps and iv.dps to 80 decimal digits before any interval construction
mpmath.mp.dps = 80
mpmath.iv.dps = 80
iv = mpmath.iv

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from verify_certificates import DEFAULT_CERT_JSON, verify_all_certificates


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"CONSTANT AUDIT FAILED: {msg}")


def require_iv_gt(x, y, msg: str) -> None:
    """Strictly certify lower(x) > upper(y) in 80-digit outward-rounded interval arithmetic."""
    res = (x > y)
    require(res is True, f"{msg} (iv comparison returned {res!r}: x={x}, y={y})")


def require_iv_lt(x, y, msg: str) -> None:
    """Strictly certify upper(x) < lower(y) in 80-digit outward-rounded interval arithmetic."""
    res = (x < y)
    require(res is True, f"{msg} (iv comparison returned {res!r}: x={x}, y={y})")


def _mpi_tuple_to_fraction(t) -> Fraction:
    """Convert an exact binary mpmath raw mpf tuple (sign, man, exp, bc) to an exact Fraction."""
    sign, man, exp, _bc = t
    if man == 0:
        return Fraction(0)
    val = Fraction(man << exp, 1) if exp >= 0 else Fraction(man, 1 << (-exp))
    return -val if sign else val


def _format_scaled_int(scaled: int, decimals: int) -> str:
    neg = scaled < 0
    a = -scaled if neg else scaled
    scale = 10 ** decimals
    q, r = divmod(a, scale)
    s = f"{q}.{r:0{decimals}d}" if decimals > 0 else str(q)
    return f"-{s}" if (neg and (q != 0 or r != 0)) else s


def fmt_lo(x, digits: int = 10) -> str:
    """
    True directed-downward decimal formatting of the lower endpoint x.a:
    computes exact floor(x.a * 10^digits) / 10^digits via exact Fraction integer division
    and fail-closed verifies that the formatted decimal string satisfies decimal(s) <= x.a.
    """
    frac = _mpi_tuple_to_fraction(x._mpi_[0])
    scaled = (frac.numerator * (10 ** digits)) // frac.denominator  # exact mathematical floor
    s = _format_scaled_int(scaled, digits)
    require((iv.mpf(s) <= x.a) is True, f"Directed rounding check failed for fmt_lo: {s} > {x.a}")
    return s


def fmt_hi(x, digits: int = 10) -> str:
    """
    True directed-upward decimal formatting of the upper endpoint x.b:
    computes exact ceil(x.b * 10^digits) / 10^digits via exact Fraction integer division
    and fail-closed verifies that the formatted decimal string satisfies decimal(s) >= x.b.
    """
    frac = _mpi_tuple_to_fraction(x._mpi_[1])
    num = frac.numerator * (10 ** digits)
    den = frac.denominator
    scaled = -((-num) // den)  # exact mathematical ceil
    s = _format_scaled_int(scaled, digits)
    require((iv.mpf(s) >= x.b) is True, f"Directed rounding check failed for fmt_hi: {s} < {x.b}")
    return s


def startup_precision_self_check() -> None:
    """Fail-closed startup check ensuring genuine 80-digit outward-rounded interval precision."""
    require(mpmath.mp.dps == 80 and mpmath.iv.dps == 80, "Precision mismatch: expected dps == 80")
    x_test = iv.log(iv.mpf(4_000_000))
    require((x_test.a < x_test.b) is True, "Startup self-check failed: iv.log endpoints not strictly ordered")
    require((x_test.delta > iv.mpf(0)) is True, "Startup self-check failed: non-positive interval width")
    require((x_test.delta < iv.mpf("1e-75")) is True, f"Startup self-check failed: interval width {x_test.delta} >= 1e-75")


def verify_theorem_4() -> dict:
    """
    Certify Theorem 4 (r = 2) for ALL n1 >= 200,000 (x = n1/2 >= 100,000 > 89,693):
      Dusart (2018) Prop. 5.4 + Thm. 4.2 (k = 4, eta_4 = 151.3):
        theta(n1) - theta(n2/2) > (n2 - n1) * ln(n2) + ln(2).
    """
    n1_min = iv.mpf(200_000)
    x_min = iv.mpf(100_000)
    require_iv_gt(x_min, iv.mpf(89_693), "Theorem 4: x_min must exceed Dusart Prop. 5.4 threshold 89,693")

    L = iv.log(x_min)
    ln2 = iv.log(iv.mpf(2))
    eta4 = iv.mpf("151.3")

    # Exact monotonic lower bound on LHS / n1 (strictly increasing in L >= ln(100,000))
    lhs_term1 = iv.mpf(1) - eta4 / ((L + ln2) ** 4)
    lhs_term2 = (iv.mpf(1) / iv.mpf(2)) * (iv.mpf(1) + iv.mpf(1) / (L ** 3)) * (iv.mpf(1) + eta4 / (L ** 4))
    lhs_coeff = lhs_term1 - lhs_term2
    lhs_coeff_simple = (iv.mpf(1) - eta4 / (L ** 4)) - lhs_term2

    # Exact monotonic upper bound on RHS / n1 (strictly decreasing in L and n1)
    ln_n2_bound = L + ln2 + iv.log(iv.mpf(1) + iv.mpf(1) / (L ** 3))
    rhs_coeff = ln_n2_bound / (L ** 3) + ln2 / n1_min

    margin_coeff = lhs_coeff - rhs_coeff
    ratio = lhs_coeff / rhs_coeff
    min_abs_margin = margin_coeff * n1_min

    # Exact interval certifications
    require_iv_gt(lhs_coeff, rhs_coeff, "Theorem 4 exact LHS/n1 > RHS/n1 failed")
    require_iv_gt(lhs_coeff_simple, rhs_coeff, "Theorem 4 simple-L^4 LHS/n1 > RHS/n1 failed")
    require_iv_gt(min_abs_margin, iv.mpf(0), "Theorem 4 absolute margin must be > 0")

    # Clean hand-checkable rational constants for paper prose
    rat_lhs_lo = iv.mpf("0.488")
    rat_lhs_simple_lo = iv.mpf("0.486")
    rat_rhs_hi = iv.mpf("0.009")
    require_iv_gt(lhs_coeff, rat_lhs_lo, "Theorem 4 clean rational LHS >= 0.488 failed")
    require_iv_gt(lhs_coeff_simple, rat_lhs_simple_lo, "Theorem 4 clean simple LHS >= 0.486 failed")
    require_iv_lt(rhs_coeff, rat_rhs_hi, "Theorem 4 clean rational RHS <= 0.009 failed")
    require_iv_gt(rat_lhs_lo / rat_rhs_hi, iv.mpf(54), "Theorem 4 rational safety ratio > 54x failed")

    return {
        "L_lo": fmt_lo(L),
        "lhs_coeff_lo": fmt_lo(lhs_coeff),
        "lhs_coeff_simple_lo": fmt_lo(lhs_coeff_simple),
        "rhs_coeff_hi": fmt_hi(rhs_coeff),
        "margin_coeff_lo": fmt_lo(margin_coeff),
        "safety_ratio_lo": fmt_lo(ratio, 8),
        "min_abs_margin_lo": fmt_lo(min_abs_margin),
        "rational_cert": "LHS/n1 >= 0.488 (simple >= 0.486) > 0.009 >= RHS/n1 (rational ratio > 54.2x)",
    }


def verify_theorem_5() -> dict:
    """
    Certify Theorem 5 (r = 3) for ALL n1 >= 8,000,000 (x = n1/2 >= 4,000,000 > 3,594,641):
      Dusart (2018) Prop. 5.4 + Thm. 4.2 (k = 2, eta_2 = 0.2):
        Step 1: p2 - n2/2 <= C1 * n1 / L^2,   n3 - n1 <= C2 * n1 / L^2
        Step 2: theta(n1) - theta(n3/2) > (n3 - n1) * ln(n3) + ln(3).
    """
    n1_min = iv.mpf(8_000_000)
    x_min = iv.mpf(4_000_000)
    dusart_k2_thresh = iv.mpf(3_594_641)
    require_iv_gt(x_min, dusart_k2_thresh, "Theorem 5: x_min must exceed Dusart k=2 threshold 3,594,641")
    require_iv_gt(x_min, iv.mpf(89_693), "Theorem 5: x_min must exceed Dusart Prop. 5.4 threshold 89,693")

    L = iv.log(x_min)
    ln2 = iv.log(iv.mpf(2))
    ln3 = iv.log(iv.mpf(3))
    eta2 = iv.mpf("0.2")
    require_iv_gt(L, iv.mpf(2), "Monotonicity of L^2/(2x) requires L > 2")

    # Step 1: exact monotonic bounds
    ln_A2_scaled = (
        iv.mpf(1)
        + (ln2 + iv.log(iv.mpf(1) + iv.mpf(1) / (L ** 3))) / L
        + (L ** 2) * ln2 / n1_min
    )
    c1_case_1a = (L ** 2) / n1_min
    c1_case_1b = c1_case_1a + (ln_A2_scaled + eta2 * (iv.mpf(1) + iv.mpf(1) / (L ** 3))) / (iv.mpf(1) - eta2 / (L ** 2))
    require_iv_gt(c1_case_1b, c1_case_1a, "Theorem 5: Case 1B must strictly dominate Case 1A")
    C1 = c1_case_1b
    C2 = iv.mpf(2) * C1 + iv.mpf(1) / L

    # Threshold & interval monotonicity: 3,594,641 < 4,000,000 <= n1/2 < n3/2 < n1
    n3_ratio_hi = iv.mpf(1) + C2 / (L ** 2)
    require_iv_lt(n3_ratio_hi, iv.mpf(2), "Theorem 5: n3/n1 must be strictly < 2 so n3/2 < n1")

    # Step 2: exact monotonic bounds
    lhs_term1 = iv.mpf(1) - eta2 / ((L + ln2) ** 2)
    lhs_term2 = (iv.mpf(1) / iv.mpf(2)) * n3_ratio_hi * (iv.mpf(1) + eta2 / (L ** 2))
    lhs_coeff = lhs_term1 - lhs_term2
    lhs_coeff_simple = (iv.mpf(1) - eta2 / (L ** 2)) - lhs_term2

    ln_n3_bound = L + ln2 + iv.log(n3_ratio_hi)
    rhs_coeff = (C2 / (L ** 2)) * ln_n3_bound + ln3 / n1_min

    margin_coeff = lhs_coeff - rhs_coeff
    ratio = lhs_coeff / rhs_coeff
    min_abs_margin = margin_coeff * n1_min

    require_iv_gt(lhs_coeff, rhs_coeff, "Theorem 5 exact LHS/n1 > RHS/n1 failed")
    require_iv_gt(lhs_coeff_simple, rhs_coeff, "Theorem 5 simple-L^2 LHS/n1 > RHS/n1 failed")
    require_iv_gt(min_abs_margin, iv.mpf(0), "Theorem 5 absolute margin must be > 0")

    # Clean hand-checkable rational constants (two tiers: tight 1.25/2.56 and ultra-simple 1.3/2.7)
    C1_tight_rat = iv.mpf("1.25")
    C2_tight_rat = iv.mpf("2.56")
    require_iv_lt(C1, C1_tight_rat, "Theorem 5 rational C1 <= 1.25 failed")
    require_iv_lt(C2, C2_tight_rat, "Theorem 5 rational C2 <= 2.56 failed")

    C1_simple_rat = iv.mpf("1.3")
    C2_simple_rat = iv.mpf("2.7")
    require_iv_lt(C1, C1_simple_rat, "Theorem 5 simple rational C1 <= 1.3 failed")
    require_iv_lt(iv.mpf(2) * C1_simple_rat + iv.mpf(1) / L, C2_simple_rat, "Theorem 5 simple rational C2 <= 2.7 failed")

    # Substitute C2_simple_rat = 2.7 directly into Step 2 to certify hand-verifiable paper proof!
    n3_ratio_simple = iv.mpf(1) + C2_simple_rat / (L ** 2)
    require_iv_lt(n3_ratio_simple, iv.mpf(2), "Theorem 5 simple C2=2.7 must preserve n3/n1 < 2")
    lhs_from_27 = (iv.mpf(1) - eta2 / (L ** 2)) - (iv.mpf(1) / iv.mpf(2)) * n3_ratio_simple * (iv.mpf(1) + eta2 / (L ** 2))
    rhs_from_27 = (C2_simple_rat / (L ** 2)) * (L + ln2 + iv.log(n3_ratio_simple)) + ln3 / n1_min
    ratio_from_27 = lhs_from_27 / rhs_from_27
    require_iv_gt(lhs_from_27, iv.mpf("0.492"), "Theorem 5 (C2=2.7) LHS/n1 >= 0.492 failed")
    require_iv_lt(rhs_from_27, iv.mpf("0.186"), "Theorem 5 (C2=2.7) RHS/n1 <= 0.186 failed")
    require_iv_gt(ratio_from_27, iv.mpf("2.64"), "Theorem 5 (C2=2.7) safety ratio > 2.64x failed")

    return {
        "L_lo": fmt_lo(L),
        "ln_A2_scaled_hi": fmt_hi(ln_A2_scaled),
        "C1_case_1a_hi": fmt_hi(c1_case_1a),
        "C1_hi": fmt_hi(C1),
        "C2_hi": fmt_hi(C2),
        "n3_over_n1_hi": fmt_hi(n3_ratio_hi),
        "lhs_coeff_lo": fmt_lo(lhs_coeff),
        "lhs_coeff_simple_lo": fmt_lo(lhs_coeff_simple),
        "rhs_coeff_hi": fmt_hi(rhs_coeff),
        "margin_coeff_lo": fmt_lo(margin_coeff),
        "safety_ratio_lo": fmt_lo(ratio, 8),
        "min_abs_margin_lo": fmt_lo(min_abs_margin),
        "rational_tight_cert": "C1 <= 1.25, C2 <= 2.56",
        "rational_simple_cert": (
            f"C1 <= 1.3, C2 <= 2.7 => LHS/n1 >= {fmt_lo(lhs_from_27, 8)} (> 0.492) > "
            f"{fmt_hi(rhs_from_27, 8)} (< 0.186) >= RHS/n1 (safety ratio >= {fmt_lo(ratio_from_27, 6)}x)"
        ),
    }


def main() -> None:
    startup_precision_self_check()
    print("=" * 88)
    print("HIGH-PRECISION 80-DIGIT INTERVAL ARITHMETIC AUDIT (mpmath.mp.dps = mpmath.iv.dps = 80)")
    print("=" * 88)
    print("  Startup precision self-check: PASS (0 < iv.log(4e6).delta < 1e-75, python -O safe)")

    t4 = verify_theorem_4()
    print("\n[1] Theorem 4 (r = 2, n1 >= 200,000; Dusart 2018 Prop. 5.4 + Thm. 4.2 k=4, eta_4=151.3)")
    print(f"    x_min = 100,000 > 89,693,  L = ln(x_min) >= {t4['L_lo']}")
    print(f"    Exact interval bounds:   LHS/n1 >= {t4['lhs_coeff_lo']} (simple L^4: >= {t4['lhs_coeff_simple_lo']})")
    print(f"                             RHS/n1 <= {t4['rhs_coeff_hi']}")
    print(f"                             Margin >= {t4['margin_coeff_lo']} (ratio >= {t4['safety_ratio_lo']}x, abs >= {t4['min_abs_margin_lo']})")
    print(f"    Clean rational bounds:   {t4['rational_cert']}")
    print("    STATUS: RIGOROUSLY CERTIFIED FOR ALL n1 >= 200,000")

    t5 = verify_theorem_5()
    print("\n[2] Theorem 5 (r = 3, n1 >= 8,000,000; Dusart 2018 Prop. 5.4 + Thm. 4.2 k=2, eta_2=0.2)")
    print(f"    x_min = 4,000,000 > 3,594,641 > 89,693,  L = ln(x_min) >= {t5['L_lo']}")
    print(f"    Step 1 exact intervals:  ln(A2)/(n1/L^2) <= {t5['ln_A2_scaled_hi']}")
    print(f"                             Case 1A (p2-1 < n2/2):  C1_A <= {t5['C1_case_1a_hi']}")
    print(f"                             Case 1B (p2-1 >= n2/2): C1   <= {t5['C1_hi']},  C2 <= {t5['C2_hi']}")
    print(f"                             Threshold monotonicity: n3/n1 <= {t5['n3_over_n1_hi']} < 2")
    print(f"    Step 2 exact intervals:  LHS/n1 >= {t5['lhs_coeff_lo']} (simple L^2: >= {t5['lhs_coeff_simple_lo']})")
    print(f"                             RHS/n1 <= {t5['rhs_coeff_hi']}")
    print(f"                             Margin >= {t5['margin_coeff_lo']} (ratio >= {t5['safety_ratio_lo']}x, abs >= {t5['min_abs_margin_lo']})")
    print(f"    Clean rational bounds:   Tight:  {t5['rational_tight_cert']}")
    print(f"                             Simple: {t5['rational_simple_cert']}")
    print("    STATUS: RIGOROUSLY CERTIFIED FOR ALL n1 >= 8,000,000")

    print("\n[3] Chained Zero-Dependency 217/217 Deterministic Certificate Verification")
    verify_all_certificates(DEFAULT_CERT_JSON, verbose=True)


if __name__ == "__main__":
    main()
