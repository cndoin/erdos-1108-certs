#!/usr/bin/env python3
"""
Deterministic computational companion for the proposed two-scale analytic proof
of Conjecture 4.1 (Tier 2, pending independent peer review):
    lim_{X -> inf} #{1 <= m <= X : G(m) = 1} / X = 1.

Strict scope separation:
  1. `constant_arithmetic_consistency`: 80-digit `mpmath.iv` and exact rational
     arithmetic consistency checks on the constants and exponents written in
     `docs/CONJECTURE_41_PROOF.md`. This checks internal arithmetic consistency
     of those constants and does NOT constitute a verification of the proof.
  2. `exact_identity_audit`: Direct numerical checks of the five local algebraic
     identities (formalized in `TwoScaleDensityOne.lean`) against Legendre's
     formula, including cases with q | (p_i - 1).
  3. `empirical_joint_counts`: Direct finite-scale count of N(X; p2, p1, q) on
     8 prime triples (q, p2, p1) with q < p2 << p1, counting 40,000 consecutive
     m with p1*p2 | (m+1) per triple, comparing observed joint divisibility
     frequency against 1/q^2 and testing the Step 5 upper bound 2*X/(p1*p2*q^2).
  4. `finite_scale_comparison`: Exact G(m) = 1 vs Region A+B comparison up to
     X = 200,000 (descriptive finite-scale diagnostic only).

Designed to be 100% fail-closed (no bare `assert`, safe under `python -O`).
"""

import argparse
from fractions import Fraction
import json
import math
import pathlib
import random
import sys
from mpmath import mp, iv

mp.dps = 80
iv.dps = 80


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"AUDIT FAILURE: {msg}")


def vp_fact(m: int, p: int) -> int:
    s = 0
    q = m // p
    while q:
        s += q
        q //= p
    return s


def frac_dist(num: int, den: int) -> float:
    r = num % den
    return min(r, den - r) / den


def fmt_lo(x_iv, places: int = 12) -> str:
    """Strict downward-rounded decimal string: Decimal(out) <= x_iv.a."""
    scale = mp.mpf(10) ** places
    k = int(mp.floor(mp.mpf(x_iv.a) * scale))
    while mp.mpf(k) / scale > mp.mpf(x_iv.a):
        k -= 1
    out = f"{k / (10 ** places):.{places}f}"
    require(mp.mpf(out) <= mp.mpf(x_iv.a), f"fmt_lo failed downward guarantee: {out} > {x_iv.a}")
    return out


def fmt_hi(x_iv, places: int = 12) -> str:
    """Strict upward-rounded decimal string: Decimal(out) >= x_iv.b."""
    scale = mp.mpf(10) ** places
    k = int(mp.ceil(mp.mpf(x_iv.b) * scale))
    while mp.mpf(k) / scale < mp.mpf(x_iv.b):
        k += 1
    out = f"{k / (10 ** places):.{places}f}"
    require(mp.mpf(out) >= mp.mpf(x_iv.b), f"fmt_hi failed upward guarantee: {out} < {x_iv.b}")
    return out


def check_constant_arithmetic_consistency() -> dict:
    """Internal arithmetic consistency check of stated constants/exponents (not a proof check)."""
    probe = iv.log(iv.mpf(4000000))
    width = mp.mpf(probe.b) - mp.mpf(probe.a)
    require(probe.a < probe.b, "mpmath.iv lower endpoint not strictly below upper endpoint")
    require(width < mp.mpf("1e-75"), f"mpmath.iv precision degraded: width={width}")

    # Step 1 constants for I_j = [L_j, L_j^1.2], J_j = [L_j^1.5, L_j^1.7]
    A_lim = iv.log(iv.mpf("12") / iv.mpf("10"))
    B_lim = iv.log(iv.mpf("17") / iv.mpf("15"))
    c0 = A_lim * B_lim
    var_coeff = c0 * (iv.mpf("1") + A_lim + B_lim)
    cheb_const = var_coeff / (c0 ** 2)

    require(c0.a > iv.mpf("0.022819"), f"c0 lower bound too small: {c0.a}")
    require(c0.b < iv.mpf("0.022821"), f"c0 upper bound too large: {c0.b}")
    require(var_coeff.b < iv.mpf("0.030"), f"variance coeff too large: {var_coeff.b}")
    require(cheb_const.b < iv.mpf("58"), f"Chebyshev constant unexpectedly large: {cheb_const.b}")
    cons_cheb = iv.mpf("0.04") / (iv.mpf("0.022") ** 2)
    require(cons_cheb.b < iv.mpf("83"), f"Conservative Chebyshev bound exceeded 83: {cons_cheb.b}")

    # Step 4 Erdős-Turán explicit constant 2 * (1 + 1/pi) < 3
    et_const = iv.mpf("2") * (iv.mpf("1") + iv.mpf("1") / iv.pi)
    require(et_const.b < iv.mpf("2.64"), f"Erdős-Turán constant exceeded 2.64: {et_const.b}")

    # Exact rational consistency of stated exponent table
    exp_I_lo = Fraction(1, 1)
    exp_I_hi = Fraction(6, 5)
    exp_J_lo = Fraction(3, 2)
    exp_J_hi = Fraction(17, 10)
    exp_next = Fraction(4, 1)
    L0_exp = Fraction(50, 1)
    q_exp = Fraction(2, 1)
    S0_exp = Fraction(6, 1)
    ws_exp = Fraction(7, 2)

    require(exp_I_hi < exp_J_lo, "I_j and J_j overlap")
    require(exp_J_hi < exp_next, "J_j and I_{j+1} overlap")

    min_ratio_p1_p2 = L0_exp * (exp_J_lo - exp_I_hi)
    min_ratio_p2sq_p1 = L0_exp * (2 * exp_I_lo - exp_J_hi)
    require(min_ratio_p1_p2 == Fraction(15, 1), f"p1/p2 exponent mismatch: {min_ratio_p1_p2}")
    require(min_ratio_p2sq_p1 == Fraction(15, 1), f"p2^2/p1 exponent mismatch: {min_ratio_p2sq_p1}")

    rem_sum_exp = min_ratio_p1_p2 - S0_exp - q_exp
    carry_sum_exp = min_ratio_p2sq_p1 - S0_exp - q_exp - q_exp
    et_gap_exp = (S0_exp - q_exp) - ws_exp
    ws_filter_decay = ws_exp - q_exp

    require(rem_sum_exp == Fraction(7, 1), f"Remainder exponent mismatch: {rem_sum_exp}")
    require(carry_sum_exp == Fraction(5, 1), f"Carry-hit exponent mismatch: {carry_sum_exp}")
    require(et_gap_exp == Fraction(1, 2), f"Erdős-Turán gap exponent mismatch: {et_gap_exp}")
    require(ws_filter_decay == Fraction(3, 2), f"Well-spaced filter exponent mismatch: {ws_filter_decay}")

    c0_lo_str = fmt_lo(c0, 12)
    c0_hi_str = fmt_hi(c0, 12)
    require(mp.mpf(c0_lo_str) < mp.mpf(c0_hi_str), "Outward-rounded c0 display endpoints collapsed")

    return {
        "note": "Internal arithmetic consistency of stated constants/exponents only; does not verify the analytic proof.",
        "precision_digits": 80,
        "probe_width_lt_1e_75": True,
        "c0_band_product_lo": c0_lo_str,
        "c0_band_product_hi": c0_hi_str,
        "chebyshev_exact_ratio_hi": fmt_hi(cheb_const, 8),
        "chebyshev_conservative_ratio_hi": fmt_hi(cons_cheb, 8),
        "erdos_turan_vaaler_const_hi": fmt_hi(et_const, 8),
        "stated_exponents": {
            "L0_lnX_power": 50,
            "min_p1_over_p2_power": 15,
            "min_p2sq_over_p1_power": 15,
            "remainder_summed_decay_power": 7,
            "carry_hit_summed_decay_power": 5,
            "erdos_turan_gap_power": 0.5,
            "well_spaced_filter_decay_power": 1.5,
        },
    }


def audit_exact_identities() -> dict:
    rng = random.Random(20261209)
    test_triples = [
        (3, 19, 109),     # 3 | 18 and 3 | 108
        (5, 31, 211),     # 5 | 30 and 5 | 210
        (7, 29, 211),     # 7 | 28 and 7 | 210
        (7, 43, 337),     # 7 | 42 and 7 | 336
        (11, 23, 331),    # 11 | 22 and 11 | 330
        (13, 53, 521),    # 13 | 52 and 13 | 520
        (17, 103, 1223),  # 17 | 102, 17 ∤ 1222
        (19, 101, 1601),  # neither divides p_i - 1
        (3, 103, 503),    # band regime: 2 * Delta < p2^3
        (5, 131, 601),    # band regime + 5 | 130 & 5 | 600
        (7, 151, 607),    # band regime: 2 * Delta < p2^3
        (5, 101, 409),    # band regime + 5 | 100
        (3, 1009, 25013), # long carry-free chunks
        (5, 1601, 50021), # long carry-free chunks
    ]

    id1_checks = 0
    unique_mod_checks = 0
    id2_checks = 0
    equiv_checks = 0
    carry_band_checks = 0
    et_chunk_checks = 0
    q_dvd_pm1_cases = 0

    for q, p2, p1 in test_triples:
        if (p1 - 1) % q == 0 or (p2 - 1) % q == 0:
            q_dvd_pm1_cases += 1

        for blk_idx in range(40):
            if blk_idx == 0:
                M = 0
            elif blk_idx == 1:
                M = p2
            else:
                M = rng.randint(1, 500)
            block_start = M * p1 * p1
            step12 = p1 * p2
            rem = (block_start + 1) % step12
            m0 = block_start if rem == 0 else block_start + (step12 - rem)
            require(m0 < block_start + step12, "m0 outside expected range")
            require((m0 + 1) % step12 == 0, "p1*p2 does not divide m0+1")

            v1_0 = vp_fact(m0, p1)
            t_max = (block_start + p1 * p1 - 1 - m0) // step12
            hit_ts = []
            for t in range(t_max + 1):
                mt = m0 + t * step12
                require(m0 % (p1 * p1) + t * step12 < p1 * p1, "block condition violated")
                v1_t = vp_fact(mt, p1)
                require(v1_t == v1_0 + t * p2, f"Identity 1 failed: {(q, p2, p1, m0, t)}")
                id1_checks += 1
                if v1_t % q == 0:
                    hit_ts.append(t)

            if len(hit_ts) >= 2:
                r_mod = hit_ts[0] % q
                for t in hit_ts[1:]:
                    require(t % q == r_mod, f"Unique mod failed: {hit_ts}")
                    unique_mod_checks += 1

            if hit_ts:
                m_sub = m0 + hit_ts[0] * step12
                a0 = m_sub // p2
                c0 = a0 % p2
                v2_0 = vp_fact(m_sub, p2)
                r0 = (-v2_0) % q
                S_len = len(hit_ts)

                cf_len = 0
                hits_cf = 0
                for s in range(S_len):
                    if (a0 % (p2 * p2)) + q * p1 * s >= p2 * p2:
                        break
                    cf_len += 1
                    ms = m_sub + s * q * step12
                    v2_s = vp_fact(ms, p2)
                    pred = v2_0 + q * p1 * s + (c0 + q * p1 * s) // p2
                    require(v2_s == pred, f"Identity 2 failed: {(q, p2, p1, m_sub, s)}")
                    id2_checks += 1

                    lhs = (v2_s % q == 0)
                    rot_val = (c0 + q * p1 * s) % (q * p2)
                    rhs = (r0 * p2 <= rot_val < (r0 + 1) * p2)
                    require(lhs == rhs, f"Equivalence failed: {(q, p2, p1, m_sub, s)}")
                    equiv_checks += 1
                    if lhs:
                        hits_cf += 1

                if cf_len >= 5:
                    H = min(2 * q, p2 - 1)
                    et_sum = 0.0
                    for k in range(1, H + 1):
                        d = frac_dist(k * p1, p2)
                        require(d > 0.0, "k*p1/p2 integer for k < p2")
                        et_sum += 1.0 / (k * d)
                    et_ub = cf_len / q + cf_len / (H + 1) + 1.5 * et_sum
                    require(hits_cf <= et_ub + 1e-9, f"Erdős-Turán bound violated: {hits_cf} > {et_ub}")
                    et_chunk_checks += 1

        S0_test = 2
        Delta = S0_test * q * p1 * p2
        if 2 * Delta < p2 ** 3:
            for _ in range(40):
                a_rem = rng.randint(p2 * p2 - S0_test * q * p1, p2 * p2 - 1)
                m_hit = (rng.randint(0, 50) * (p2 ** 3)) + a_rem * p2 + (p2 - 1)
                require((m_hit // p2) % (p2 * p2) + S0_test * q * p1 >= p2 * p2, "not carry-hit")
                for sp in range(S0_test):
                    val = (m_hit + sp * q * p1 * p2) % (p2 ** 3)
                    require(val < Delta or val >= p2 ** 3 - Delta, f"Carry band failed: {val}, {Delta}")
                    carry_band_checks += 1

    require(id1_checks > 2000, f"Too few id1 checks: {id1_checks}")
    require(id2_checks > 100, f"Too few id2 checks: {id2_checks}")
    require(carry_band_checks > 100, f"Too few carry band checks: {carry_band_checks}")
    require(et_chunk_checks >= 20, f"Too few Erdős-Turán chunk checks: {et_chunk_checks}")

    return {
        "triples_tested": len(test_triples),
        "triples_with_q_dividing_p_minus_1": q_dvd_pm1_cases,
        "id1_checks": id1_checks,
        "unique_mod_checks": unique_mod_checks,
        "id2_checks": id2_checks,
        "equiv_checks": equiv_checks,
        "carry_band_checks": carry_band_checks,
        "erdos_turan_chunk_checks": et_chunk_checks,
    }


def audit_empirical_joint_counts(num_samples: int = 40_000) -> dict:
    """
    Direct finite-scale test of Steps 3-5 core count N(X; p2, p1, q):
    For 8 prime triples (q, p2, p1) with q < p2 << p1 (covering both q | (p_i - 1)
    and q ∤ (p_i - 1)), enumerate the first `num_samples` positive integers m with
    p1 * p2 | (m + 1), i.e., m = k * p1 * p2 - 1 (1 <= k <= num_samples, so
    X = num_samples * p1 * p2), and count exact simultaneous hits
    q | v_{p1}(m!) and q | v_{p2}(m!).
    Verify that the observed hit rate tracks 1/q^2 and strictly obeys the
    Step 5 main-term bound 2 * X / (p1 * p2 * q^2) = 2 * num_samples / q^2.
    """
    triples = [
        (3, 101, 2003),    # q ∤ (p_i - 1)
        (3, 103, 2017),    # 3 | 102 and 3 | 2016
        (5, 131, 3001),    # 5 | 130 and 5 | 3000
        (5, 137, 3019),    # q ∤ (p_i - 1)
        (7, 197, 5003),    # 7 | 196, 7 ∤ 5002
        (11, 211, 6007),   # 11 ∤ 210, 11 | 6006
        (13, 257, 7001),   # q ∤ (p_i - 1)
        (17, 307, 9001),   # 17 | 306, 17 ∤ 9000
    ]

    rows = []
    for q, p2, p1 in triples:
        step = p1 * p2
        joint_hits = 0
        p1_hits = 0
        p2_hits = 0
        for k in range(1, num_samples + 1):
            m = k * step - 1
            v1 = vp_fact(m, p1)
            if v1 % q == 0:
                p1_hits += 1
                v2 = vp_fact(m, p2)
                if v2 % q == 0:
                    joint_hits += 1
                    p2_hits += 1
            else:
                if vp_fact(m, p2) % q == 0:
                    p2_hits += 1

        observed_rate = joint_hits / num_samples
        expected_inv_q2 = 1.0 / (q * q)
        step5_main_bound = 2.0 * num_samples / (q * q)
        require(
            joint_hits <= step5_main_bound,
            f"Empirical joint count exceeded Step 5 main bound 2N/q^2 for {(q, p2, p1)}: "
            f"{joint_hits} > {step5_main_bound}",
        )
        # Also verify observed rate is reasonably close to 1/q^2 (within factor [0.6, 1.4] for 40k samples)
        require(
            0.6 * expected_inv_q2 <= observed_rate <= 1.4 * expected_inv_q2,
            f"Observed rate {observed_rate:.6f} far from 1/q^2={expected_inv_q2:.6f} for {(q, p2, p1)}",
        )
        rows.append({
            "q": q,
            "p2": p2,
            "p1": p1,
            "q_divides_p2_minus_1": ((p2 - 1) % q == 0),
            "q_divides_p1_minus_1": ((p1 - 1) % q == 0),
            "samples": num_samples,
            "p1_hits": p1_hits,
            "p2_hits": p2_hits,
            "joint_hits": joint_hits,
            "observed_joint_rate": round(observed_rate, 6),
            "expected_1_over_q2": round(expected_inv_q2, 6),
            "ratio_to_1_over_q2": round(observed_rate / expected_inv_q2, 4),
            "step5_main_bound_2N_over_q2": round(step5_main_bound, 2),
            "within_step5_main_bound": True,
        })

    return {
        "samples_per_triple": num_samples,
        "triples_tested": len(rows),
        "all_within_2X_over_p1p2q2": True,
        "rows": rows,
    }


def audit_finite_density_comparison(X_max: int = 200_000) -> dict:
    """Descriptive finite-scale comparison: G(m) = 1 vs Region A+B up to X_max."""
    n_lim = X_max + 1
    spf = list(range(n_lim + 1))
    for i in range(2, int(math.isqrt(n_lim)) + 1):
        if spf[i] == i:
            for j in range(i * i, n_lim + 1, i):
                if spf[j] == j:
                    spf[j] = i

    g1_count = 0
    reg_ab_count = 0
    reg_ab_g1 = 0
    non_ab_g1 = 0
    prime_succ = 0
    composite_g_gt1 = 0

    for m in range(1, X_max + 1):
        M = m + 1
        t = M
        pfs = []
        while t > 1:
            p = spf[t]
            pfs.append(p)
            while t % p == 0:
                t //= p
        if len(pfs) == 1 and pfs[0] == M:
            prime_succ += 1
            continue
        g = 0
        for p in pfs:
            g = math.gcd(g, vp_fact(m, p))
            if g == 1:
                break
        is_g1 = (g == 1)
        if is_g1:
            g1_count += 1
        else:
            composite_g_gt1 += 1

        in_ab = False
        if len(pfs) >= 2:
            p1 = pfs[-1]
            p2 = pfs[-2]
            if M % (p1 * p1) != 0 and M % (p2 * p2) != 0:
                b = M // (p1 * p2)
                if b < p2:
                    in_ab = True
        if in_ab:
            reg_ab_count += 1
            if is_g1:
                reg_ab_g1 += 1
        elif is_g1:
            non_ab_g1 += 1

    require(g1_count == reg_ab_g1 + non_ab_g1, "Count partition mismatch")
    require(g1_count + prime_succ + composite_g_gt1 == X_max, "Total count mismatch")
    return {
        "note": "Descriptive finite-scale diagnostic only; finite density at X=2e5 neither proves nor refutes asymptotic density 1.",
        "X_max": X_max,
        "g_eq_1_count": g1_count,
        "g_eq_1_fraction": round(g1_count / X_max, 6),
        "prime_m_plus_1_count": prime_succ,
        "composite_g_gt_1_count": composite_g_gt1,
        "region_AB_count": reg_ab_count,
        "region_AB_fraction": round(reg_ab_count / X_max, 6),
        "region_AB_g1_count": reg_ab_g1,
        "region_AB_g1_rate": round(reg_ab_g1 / reg_ab_count, 6),
        "outside_AB_g1_count": non_ab_g1,
        "outside_AB_g1_fraction": round(non_ab_g1 / X_max, 6),
    }


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Computational companion for the proposed Conjecture 4.1 proof (pending independent review)."
    )
    parser.add_argument(
        "--json-out",
        default=str(pathlib.Path(__file__).resolve().parent / "conjecture41_audit.json"),
        help="Path to write JSON summary.",
    )
    args = parser.parse_args()

    const_res = check_constant_arithmetic_consistency()
    id_res = audit_exact_identities()
    emp_res = audit_empirical_joint_counts(40_000)
    fin_res = audit_finite_density_comparison(200_000)

    summary = {
        "theorem": "Conjecture 4.1 (Proposed analytic proof of lim_{X->inf} #{m<=X : G(m)=1}/X = 1; Tier 2, pending independent review)",
        "constant_arithmetic_consistency": const_res,
        "exact_identity_audit": id_res,
        "empirical_joint_counts": emp_res,
        "finite_scale_comparison": fin_res,
        "status": "PASS",
    }

    out_path = pathlib.Path(args.json_out)
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"OK: Conjecture 4.1 companion audit passed -> {out_path}")
    print(f"    Constant arithmetic consistency: c0 in [{const_res['c0_band_product_lo']}, {const_res['c0_band_product_hi']}], "
          f"Chebyshev ratio <= {const_res['chebyshev_exact_ratio_hi']} (< 100)")
    print(f"    Exact identity checks: id1={id_res['id1_checks']}, unique_mod={id_res['unique_mod_checks']}, "
          f"id2={id_res['id2_checks']}, equiv={id_res['equiv_checks']}, "
          f"carry_band={id_res['carry_band_checks']}, et_chunks={id_res['erdos_turan_chunk_checks']}")
    print(f"    Empirical N(X; p2, p1, q) on {emp_res['triples_tested']} triples x {emp_res['samples_per_triple']} samples:")
    for r in emp_res["rows"]:
        print(f"      (q={r['q']:2d}, p2={r['p2']:3d}, p1={r['p1']:4d}): "
              f"hits={r['joint_hits']:4d} (rate={r['observed_joint_rate']:.5f}, "
              f"1/q^2={r['expected_1_over_q2']:.5f}, ratio={r['ratio_to_1_over_q2']:.4f}, "
              f"<= 2N/q^2={r['step5_main_bound_2N_over_q2']:.1f})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
