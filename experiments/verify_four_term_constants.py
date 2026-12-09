"""Audit the numerical steps in FOUR_TERM_AND_EXPLICIT_R_FRONTIER.md."""

import argparse
import json
from fractions import Fraction
from math import ceil, factorial, isqrt
from pathlib import Path

from mpmath import iv, mp

mp.dps = iv.dps = 80
Q = iv.mpf
log, exp, sqrt = iv.ln, iv.exp, iv.sqrt


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def less(lhs, rhs, label):
    # Compare separated outward-rounded endpoints. Uncertain comparisons fail.
    require(Q(lhs).b < Q(rhs).a, f"{label}: {lhs} is not strictly below {rhs}")


def enclosure(value):
    """Serialize exact enclosing decimal endpoints on a 10^-12 grid."""
    scaled = Q(value) * 10**12
    lower = int(scaled.a)
    upper = int(scaled.b)
    lower -= scaled.a < lower
    upper += scaled.b > upper
    return {"lower_numerator": lower, "upper_numerator": upper, "denominator": 10**12}


def audit_general_r():
    t = log(20)
    l0 = (20 * t) ** 2
    less(Q("9.4"), 10, "Johnston–Yang coefficient")
    less(Q("1.515"), 2, "Johnston–Yang log power")
    less(Q("0.8"), Q("0.8274"), "Johnston–Yang exponential decay")
    less(1, l0, "dominating log power")
    less(2, Q("0.4") * sqrt(l0), "decreasing relative envelope")
    less(2 * log(t) / t, Q("0.75"), "log L0 bound at t=log 20")
    less(iv.e, t, "log t / t is decreasing")
    less(log(1000), Q("1.2") * 2 * t, "constant term")
    less(log(8), t, "log 8 term")
    less(Q("7.7"), 8, "exponential margin at L0")
    less(Q("0.5"), 4 * t, "derivative of exponent difference for all r >= 2")
    less(Q("0.8"), sqrt(l0), "Em/L lower bound")
    less(log(Q("2.02")), 1, "log of locked index")
    less(3 + 1 / l0, 6 * l0, "recurrence D+2H, after the first step")
    less(Q("0.01") * ((l0 + 1) / (8 * l0) + 1), Q("0.02"), "final prefix weight")
    less(Q("0.47"), Q("0.495") - 2 * Q("0.01"), "final prime weight")
    return {"minimum_r": 2, "normalized_tail_target": "0.01"}


def lemma_error(l_value):
    return l_value**2 * exp(-l_value / 2) / 25


def audit_theta_cutoffs():
    less(599, exp(35), "Johnston–Yang lower endpoint")
    less(2 * exp(57), Q("2.169e25"), "Johnston–Yang upper endpoint")
    less(25, 8 * iv.pi, "rounding 8*pi down to 25")
    less(10, 35, "L^5 exp(-L/2) decreases")
    less(lemma_error(Q(35)) * 35**3, Q("0.053"), "Johnston–Yang at L=35")
    less(Q("4.5096e-11") * 500**3, Q("0.053"), "FKS detailed Table 2 at L=57")
    less(Q("1.6341e-12") * 2500**3, Q("0.053"), "FKS detailed Table 2 at L=500")

    rows = []
    for label, l_min, power, c, b3, b4, padding, recur, endpoint, rate, prefix, prime in (
        ("Dusart", 2500, 4, "151.3", "4.05", "8.2", "1.005", "2.001", "0.501", "1.002", "0.497", "0.499"),
        ("Johnston–Yang / FKS", 35, 3, "0.053", "4.23", "9", "1.05", "2.07", "0.51", "1.02", "0.488", "0.49"),
    ):
        l_value, c = Q(l_min), Q(c)
        e_value = c / l_value**power
        d2 = Q("2.01") * e_value
        d3 = Q(b3) * e_value * l_value
        d4 = Q(b4) * e_value * l_value**2
        less(2 + Q("2.01") * e_value, Q("2.01"), f"{label}: first interval")
        less(d2, d3, f"{label}: d3 cap dominates d2")
        less(1 + d3, Q("1.001"), f"{label}: n_j")
        less(log(Q("2.002")), Q("0.7"), f"{label}: log n_j")
        z = (1 + d3) / 2 + d3 * (l_value + Q("0.7")) + Q(padding) * e_value
        less(z, Q(endpoint), f"{label}: proposed endpoint")
        less((1 + d3) / 2 + z, Q(rate), f"{label}: sum of endpoints")
        log_count = log(4) / (2 * exp(l_value))
        less(log_count / e_value, Q("0.001"), f"{label}: log 4 / m")
        less(Q(rate) + Q("0.001"), Q(padding), f"{label}: prime-weight padding")
        less(Q("2.4") / l_value + 2, Q(recur), f"{label}: recurrence coefficient")
        less(Q(recur) * Q("2.01") + 2 * Q(padding) / l_value, Q(b3), f"{label}: d3")
        less(Q(recur) * Q(b3) + 2 * Q(padding) / l_value**2, Q(b4), f"{label}: d4")
        less(d4 * (l_value + Q("0.7")) + log_count, Q(prefix), f"{label}: final prefix")
        less(Q(prime), (1 - d4) / 2 - 2 * e_value, f"{label}: final prime weight")
        less(Q(prefix), Q(prime), f"{label}: final separation")
        rows.append({"bound": label, "L_min": l_min})
    less(log(2), 1, "Dusart m cutoff")
    return rows


# Table 8 records are (left endpoint, gap). Coverage relies on the published table.
LEGACY_GAPS = (
    (24_000_000_000, 40_000_000_000, 382, 20_678_048_297, 384, 476_019_368, 24),
    (40_000_000_000, 49_000_000_000, 394, 25_056_082_087, 456, 522_400_660, 25),
    (49_000_000_000, 70_000_000_000, 456, 127_976_334_671, 468, 809_510_352, 25),
    (70_000_000_000, 1_000_000_000_000, 535, 738_832_927_927, 540, 1_306_698_980, 25),
    (1_000_000_000_000, None, 1200, 80_873_624_627_234_849, 1220, 14_715_760_800, 28),
)

HYBRID_GAPS = (
    (500_000_000, 730_000_000, 248, 387_096_133, 250),
    (730_000_000, 830_000_000, 250, 436_273_009, 282),
    (830_000_000, 2_400_000_000, 282, 1_294_268_491, 288),
    (2_400_000_000, 24_000_000_000, 382, 20_678_048_297, 384),
)


def audit_gap_record(gap, first_start, first_gap, segment_end, cap):
    require(first_gap > gap, "Table 8 next record must exceed the segment gap")
    less(cap * segment_end, first_start, "left endpoint of next record")


def audit_legacy_gaps():
    rows = []
    boundary = 24_000_000_000
    l_value = log(Q(boundary) / 2)
    less(8, l_value, "Johnston–Yang relative error decreases")
    less(lemma_error(l_value), Q("0.001"), "legacy final prime-weight input")
    less(2 * exp(35), Q("2.169e25"), "legacy JY applicability")
    less(log(Q("2.04")), Q("0.031") * l_value, "legacy K coefficient")
    less(log(4), l_value, "legacy K additive term")
    less(Q("0.488"), Q("0.999") - Q("1.001") * Q("0.51"), "legacy final prime weight")
    for lower, upper, gap, first_start, first_gap, expected_d4, log_cap in LEGACY_GAPS:
        require(lower == boundary, "legacy ranges must meet")
        audit_gap_record(gap, first_start, first_gap, Q(upper) if upper else 2 * exp(35), Q("0.51"))
        bound = 0
        for _ in range(3):
            bound += 2 * gap * (ceil(Fraction(1031, 1000) * bound) + 1)
            require(Fraction(bound, lower) < Fraction(2, 100), "legacy recurrence exceeds endpoint cap")
        require(bound == expected_d4, "legacy D4 transcription")
        less(log(Q("1.02") * lower), log_cap, "legacy logarithm cap")
        weight = (log(4) + bound * log_cap) / lower
        less(weight, Q("0.478"), "legacy final prefix weight")
        rows.append({"m_min": lower, "m_stop": upper or "2*exp(35)", "gap": gap,
                     "next_record_start": first_start, "D4_upper": bound, "weight_upper": enclosure(weight)})
        boundary = upper
    require(boundary is None, "legacy ranges must reach the analytic cutoff")
    return rows


def audit_hybrid_gaps():
    rows = []
    boundary = 500_000_000
    cap = Q("0.525")
    l_min = log(Q(boundary) / 2)
    less(599, Q(boundary) / 2, "hybrid JY lower endpoint")
    less(24_000_000_000, Q("2.169e25"), "hybrid JY upper endpoint")
    less(8, l_min, "hybrid relative error decreases")
    less(6, l_min / 2, "hybrid E*W decreases")
    less(2, l_min, "hybrid W^2/m decreases")
    less(log(2), l_min, "hybrid K additive term")
    for lower, upper, gap, first_start, first_gap in HYBRID_GAPS:
        require(lower == boundary and lower < upper, "hybrid ranges must meet")
        audit_gap_record(gap, first_start, first_gap, Q(upper), cap)
        d2 = 2 * gap
        l_value = log(Q(lower) / 2)
        less(log(2 * (1 + Q(d2) / lower)), Q("0.04") * l_value, "hybrid K coefficient")
        d3 = d2 + 2 * gap * (ceil(Fraction(26, 25) * d2) + 1)
        require(Fraction(d3, lower) < Fraction(1, 20), "hybrid gap steps exceed cap")
        w_value = log(Q("1.05") * lower)
        e_value = lemma_error(l_value)
        d4 = ((1 + 2 * w_value) * d3 + 2 * log(3)) / lower + 4 * cap * e_value
        less(d4, Q("0.05"), "hybrid third endpoint")
        weight = d4 * w_value + log(4) / lower
        prime = 1 - cap - (1 + cap) * e_value
        less(weight, Q("0.465"), "hybrid final prefix weight")
        less(Q("0.473"), prime, "hybrid final prime weight")
        rows.append({"m_min": lower, "m_stop": upper, "gap": gap, "next_record_start": first_start,
                     "D3_upper": d3, "D4_over_m_upper": enclosure(d4),
                     "weight_upper": enclosure(weight), "prime_weight_lower": enclosure(prime)})
        boundary = upper
    require(boundary == LEGACY_GAPS[0][0], "hybrid and legacy ranges must meet")
    return rows


# Oliveira e Silva–Herzog–Pardi, Table 8. The published records are inputs.
BUTHE_GAPS = (
    (36_500_000, 41_662_000, 180, 20_831_323, 210),
    (41_662_000, 94_652_000, 210, 47_326_693, 220),
    (94_652_000, 244_329_000, 220, 122_164_747, 222),
    (244_329_000, 379_390_000, 222, 189_695_659, 234),
    (379_390_000, 383_824_000, 234, 191_912_783, 248),
    (383_824_000, 500_000_000, 248, 387_096_133, 250),
)


def audit_buthe_gaps():
    # Büthe (2018), (6.2) and Lemma 1 (6.4)–(6.5), x in [100^2, 5*10^10].
    x = Q(BUTHE_GAPS[0][0]) / 2
    require(100**2 <= BUTHE_GAPS[0][0] // 2, "Büthe lemma lower endpoint")
    require(BUTHE_GAPS[-1][1] <= 5 * 10**10, "Büthe lemma upper endpoint")
    less(26 / Q(11), log(x), "Büthe logarithmic error term decreases")
    c, capital_c = Q("-0.80"), Q("0.81")
    coefficient_hi = capital_c + 1 - c * x**(-Q(1) / 4) + Q("1.03883") * (
        x**(-Q(1) / 6) + x**(-Q(3) / 10) + 2 * log(x) * x**(-Q(11) / 26)
    )
    coefficient_lo = c + 1 - capital_c * x**(-Q(1) / 4)
    h, l = Q("1.93"), Q("0.187")
    less(coefficient_hi, h, "Büthe uniform upper deficit")
    less(l, coefficient_lo, "Büthe uniform lower deficit")
    cap_2, cap_3 = Q("0.501"), Q("0.515")
    less(l / sqrt(2), h * sqrt(cap_2), "positive interval allowance")
    less(6, log(2 * x), "normalized polynomials of degree <= 3 decrease")
    rows = []
    boundary = BUTHE_GAPS[0][0]
    for lower, upper, gap, first_start, first_gap in BUTHE_GAPS:
        require(lower == boundary and lower < upper, "Büthe ranges must meet")
        require(first_gap > gap and Fraction(upper, 2) + gap < first_start,
                "first-prime interval exceeds Table 8 input")
        d2 = Q(2 * gap)
        w2, w3 = log(2 * cap_2 * lower), log(2 * cap_3 * lower)
        d3 = (1 + 2 * w2) * d2 + 2 * log(2) + 2 * (h * sqrt(cap_2) - l / sqrt(2)) * sqrt(lower)
        less(d3 / lower, 2 * cap_2 - 1, "Büthe second endpoint")
        d4 = (1 + 2 * w3) * d3 + 2 * log(3) + 2 * (h * sqrt(cap_3) - l / sqrt(2)) * sqrt(lower)
        less(d4 / lower, 2 * cap_3 - 1, "Büthe third endpoint")
        weight = (d4 * w3 + log(4)) / lower
        prime_weight = 1 - cap_3 - (h - l / sqrt(2)) / sqrt(lower)
        less(weight, Q("0.4842"), "Büthe final prefix weight")
        less(Q("0.4847"), prime_weight, "Büthe final prime weight")
        rows.append({"m_min": lower, "m_stop": upper, "gap": gap,
                     "next_record_start": first_start,
                     "D3_over_m_upper": enclosure(d3 / lower),
                     "D4_over_m_upper": enclosure(d4 / lower),
                     "weight_upper": enclosure(weight),
                     "prime_weight_lower": enclosure(prime_weight)})
        boundary = upper
    require(boundary == HYBRID_GAPS[0][0], "Büthe and hybrid ranges must meet")
    return {"theta_deficit_lower": enclosure(coefficient_lo),
            "theta_deficit_upper": enclosure(coefficient_hi), "segments": rows}


def primes_through(limit):
    return [p for p in range(2, limit + 1)
            if all(p % divisor for divisor in range(2, isqrt(p) + 1))]


def is_power(value, degree):
    root = 1 << ceil(Fraction(value.bit_length(), degree))
    while True:
        next_root = ((degree - 1) * root + value // root ** (degree - 1)) // degree
        if next_root >= root:
            return root**degree == value
        root = next_root


def valuation(value, p):
    exponent = 0
    while value % p == 0:
        value //= p
        exponent += 1
    return exponent


def audit_small_minima():
    rows = []
    primes = primes_through(1283)
    for q, first, near, residue, proposed in ((5, 8, 1009, 4, "0.24"), (7, 10, 1283, 2, "0.16")):
        theta_before = sum(log(p) for p in primes if p < near and p % q == residue)
        # An integer counterexample to the per-class lower bound at x >= 1000.
        less(theta_before, Q(proposed) * (near - 1), "unavailable per-class shortcut")
        less(Q(proposed), Q(1) / (q - 1) - Q("0.024") / log(10**6), "valid at x >= 10^6")
        less(Q("0.5"), (q - 2) * (Q(1) / (q - 1) - Q("0.40") / log(1000)),
             "BMOR aggregate prime weight")
        good = [p for p in primes if p <= 1000 and p != q and p % q != 1]
        reciprocal_weight = sum(log(p) / p for p in good)
        less(4, reciprocal_weight, "small-prime reciprocal weight")
        less(sum(log(p) for p in good), 1000, "small-prime total weight")
        less(log(1000) / q + q * log(2) / 1000, 2, "root contradiction at n=1000")
        require(Fraction(1, q) < Fraction(1, 2), "root contradiction derivative")
        for n in range(first, 1000):
            require(not is_power(2**q + factorial(n), q), f"Unexpected {q}-th power at n={n}")
        rows.append({"degree": q, "finite_start": first, "finite_stop_inclusive": 999,
                     "eligible_primes_le_1000": len(good), "reciprocal_weight": enclosure(reciprocal_weight),
                     "per_class_counterexample_x": near - 1})
    cases = ((8, 4, 5, 7), (8, 5, 6, 9), (8, 6, 7, 13),
             (144, 6, 7, 8), (144, 7, 8, 11), (144, 8, 9, 10))
    for shift, a, lo, hi in cases:
        for b in range(lo, hi + 1):
            value = shift + factorial(a) + factorial(b)
            require(all(not is_power(value, q) for q in primes if q <= valuation(value, 2)),
                    f"Unexpected small-branch power for shift={shift}, a={a}, b={b}")
    witness_primes = primes_through(isqrt(728 + factorial(13)))
    for b in range(7, 14):
        require(any(valuation(728 + factorial(b), p) == 1 for p in witness_primes),
                f"Missing powerful-number witness for (2,3,6,{b})")
    return {"tails": rows, "small_branch_cases": sum(hi - lo + 1 for _, _, lo, hi in cases)}


def audit_span_and_density():
    require(Fraction(4, 10) == Fraction(4, 11 - 1), "Brun–Titchmarsh worst modulus")
    require(Fraction(49, 200) > Fraction(3, 22), "uniform large-q separation")
    require(Fraction(49, 100) < Fraction(99, 100) - Fraction(2, 5), "eligible theta margin")
    for q in (3, 5, 7):
        require(Fraction(q - 2, q - 1) >= Fraction(3, 2 * q), "fixed-q span coefficient")
    less(Q("1.5"), 3 * log(2), "uniform exponent constant")
    b_value = Q("3.454")
    less(2 / b_value, 1, "gap truncation includes triangle")
    less(log(2), 1, "logarithmic-window count")
    lower = 1 / (2 * b_value)
    stronger = 1 / (2 * log(2) + b_value)
    less(Q("0.1447"), lower, "adjacent-gap density")
    less(lower, stronger, "Cauchy–Schwarz density comparison")
    less(Q("0.20659"), stronger, "Cauchy–Schwarz density decimal")
    less(Q(3) / 8, 1 - exp(-Q(1) / 2), "B=1 Poisson normalization")
    return {"adjacent_gap_density_lower": enclosure(lower), "cauchy_schwarz_lower": enclosure(stronger)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json-out", type=Path,
                        default=Path(__file__).with_name("four_term_constants_audit.json"))
    args = parser.parse_args()
    result = {
        "status": "pass",
        "interval_decimal_digits": iv.dps,
        "scope": "numeric implications of cited inputs, trial-division sums and exact finite roots",
        "general_r": audit_general_r(),
        "theta_cutoffs": audit_theta_cutoffs(),
        "legacy_gap_segments": audit_legacy_gaps(),
        "hybrid_gap_segments": audit_hybrid_gaps(),
        "buthe_gap_segments": audit_buthe_gaps(),
        "small_minima": audit_small_minima(),
        "span_and_density": audit_span_and_density(),
    }
    output = json.dumps(result, indent=2) + "\n"
    args.json_out.write_text(output, encoding="utf-8")
    print(output, end="")


if __name__ == "__main__":
    main()
