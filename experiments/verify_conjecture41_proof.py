#!/usr/bin/env python3
"""
Deterministic 80-digit interval arithmetic + exact integer audit for the
unconditional proof of Conjecture 4.1:
    lim_{X -> inf} #{1 <= m <= X : G(m) = 1} / X = 1.

Designed to be 100% fail-closed (no bare `assert`, safe under `python -O`).
Outputs machine-readable summary JSON to `experiments/conjecture41_audit.json`
(or `--json-out <path>`).
"""

import argparse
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


def audit_interval_constants() -> dict:
    # Startup self-check: verify mpmath.iv is genuinely at >= 75-digit precision
    probe = iv.log(iv.mpf(4000000))
    width = mp.mpf(probe.b) - mp.mpf(probe.a)
    require(probe.a < probe.b, "mpmath.iv lower endpoint not strictly below upper endpoint")
    require(width < mp.mpf("1e-75"), f"mpmath.iv precision degraded: width={width}")

    # Step 1: Mertens band constants for I_j = [L_j, L_j^1.2], J_j = [L_j^1.5, L_j^1.7]
    A_lim = iv.log(iv.mpf("12") / iv.mpf("10"))
    B_lim = iv.log(iv.mpf("17") / iv.mpf("15"))
    c0 = A_lim * B_lim
    var_coeff = c0 * (iv.mpf("1") + A_lim + B_lim)
    cheb_const = var_coeff / (c0 ** 2)

    require(c0.a > iv.mpf("0.022819"), f"c0 lower bound too small: {c0.a}")
    require(c0.b < iv.mpf("0.022821"), f"c0 upper bound too large: {c0.b}")
    require(var_coeff.b < iv.mpf("0.030"), f"variance coeff too large: {var_coeff.b}")
    require(cheb_const.b < iv.mpf("58"), f"Chebyshev constant unexpectedly large: {cheb_const.b}")
    # Also verify conservative proof constants: E[Z] >= 0.022 K, Var(Z) <= 0.04 K => 0.04 / 0.022^2 < 83 < 100
    cons_cheb = iv.mpf("0.04") / (iv.mpf("0.022") ** 2)
    require(cons_cheb.b < iv.mpf("83"), f"Conservative Chebyshev bound exceeded 83: {cons_cheb.b}")

    # Step 4: Erdős-Turán explicit constant 2 * (1 + 1/pi) < 3
    et_const = iv.mpf("2") * (iv.mpf("1") + iv.mpf("1") / iv.pi)
    require(et_const.b < iv.mpf("2.64"), f"Erdős-Turán constant exceeded 2.64: {et_const.b}")

    # Step 1-5 exponent margins (exact rational arithmetic via fractions.Fraction)
    from fractions import Fraction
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

    # Min p1/p2 exponent in ln(X): L0_exp * (1.5 - 1.2) = 15
    min_ratio_p1_p2 = L0_exp * (exp_J_lo - exp_I_hi)
    # Min p2^2/p1 exponent in ln(X): L0_exp * (2.0 - 1.7) = 15
    min_ratio_p2sq_p1 = L0_exp * (2 * exp_I_lo - exp_J_hi)
    require(min_ratio_p1_p2 == Fraction(15, 1), f"p1/p2 margin != 15: {min_ratio_p1_p2}")
    require(min_ratio_p2sq_p1 == Fraction(15, 1), f"p2^2/p1 margin != 15: {min_ratio_p2sq_p1}")

    # Remainder chunk margin: (p2/p1) * S0 <= (ln X)^(-15 + 6) = (ln X)^(-9); summed over q <= (ln X)^2 => (ln X)^(-7)
    rem_sum_exp = min_ratio_p1_p2 - S0_exp - q_exp
    require(rem_sum_exp == Fraction(7, 1), f"Remainder chunk decay margin != 7: {rem_sum_exp}")

    # Carry-hit band margin: (S0 * q * p1 / p2^2) <= (ln X)^(6 + 2 - 15) = (ln X)^(-7); summed over q => (ln X)^(-5)
    carry_sum_exp = min_ratio_p2sq_p1 - S0_exp - q_exp - q_exp
    require(carry_sum_exp == Fraction(5, 1), f"Carry-hit decay margin != 5: {carry_sum_exp}")

    # Erdős-Turán main/error separation: S0/q >= (ln X)^(6 - 2) = (ln X)^4 vs delta^-1 = (ln X)^3.5 => gap 0.5 > 0
    et_gap_exp = (S0_exp - q_exp) - ws_exp
    require(et_gap_exp == Fraction(1, 2), f"Erdős-Turán separation margin != 1/2: {et_gap_exp}")

    # Well-spaced bad-pair filter decay: (ln X)^(q_exp - ws_exp) = (ln X)^(-1.5)
    ws_filter_decay = ws_exp - q_exp
    require(ws_filter_decay == Fraction(3, 2), f"Well-spaced filter decay != 3/2: {ws_filter_decay}")

    return {
        "precision_digits": 80,
        "probe_width_lt_1e_75": True,
        "c0_band_product_lo": str(mp.nstr(mp.mpf(c0.a), 12)),
        "c0_band_product_hi": str(mp.nstr(mp.mpf(c0.b), 12)),
        "chebyshev_exact_ratio_hi": str(mp.nstr(mp.mpf(cheb_const.b), 10)),
        "chebyshev_conservative_ratio_hi": str(mp.nstr(mp.mpf(cons_cheb.b), 10)),
        "erdos_turan_vaaler_const_hi": str(mp.nstr(mp.mpf(et_const.b), 10)),
        "exponents": {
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
    # Include primes with q | (p1 - 1) and q | (p2 - 1) explicitly!
    test_triples = [
        (3, 19, 109),    # 3 | 18 and 3 | 108!
        (5, 31, 211),    # 5 | 30 and 5 | 210!
        (7, 29, 211),    # 7 | 28 and 7 | 210!
        (7, 43, 337),    # 7 | 42 and 7 | 336!
        (11, 23, 331),   # 11 | 22 and 11 | 330!
        (13, 53, 521),   # 13 | 52 and 13 | 520!
        (17, 103, 1223), # 17 | 102, 17 ∤ 1222
        (19, 101, 1601), # neither divides p_i - 1
        (3, 103, 503),   # band regime: 2 * Delta < p2^3
        (5, 131, 601),   # band regime + 5 | 130 & 5 | 600
        (7, 151, 607),   # band regime: 2 * Delta < p2^3
        (5, 101, 409),   # band regime + 5 | 100
        (3, 1009, 25013), # long carry-free chunks for Erdős-Turán test (3 | 1008)
        (5, 1601, 50021), # long carry-free chunks for Erdős-Turán test (5 | 1600 & 5 | 50020)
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

        # Test across 40 random p1^2 blocks (including p1^2 | (m0+1) edge cases)
        for blk_idx in range(40):
            if blk_idx == 0:
                M = 0
            elif blk_idx == 1:
                M = p2
            else:
                M = rng.randint(1, 500)
            block_start = M * p1 * p1
            # First m >= block_start with p1*p2 | (m+1)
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
                require(v1_t == v1_0 + t * p2, f"Identity 1 failed: {(q,p2,p1,m0,t)}")
                id1_checks += 1
                if v1_t % q == 0:
                    hit_ts.append(t)

            # Verify unique_mod_of_val_shift_p1
            if len(hit_ts) >= 2:
                r_mod = hit_ts[0] % q
                for t in hit_ts[1:]:
                    require(t % q == r_mod, f"Unique mod failed: {hit_ts}")
                    unique_mod_checks += 1

            # Test Identity 2, rational-rotation equivalence, and Erdős-Turán bound on sub-AP
            if hit_ts:
                m_sub = m0 + hit_ts[0] * step12
                a0 = m_sub // p2
                c0 = a0 % p2
                v2_0 = vp_fact(m_sub, p2)
                r0 = (-v2_0) % q
                S_len = len(hit_ts)

                # Check Identity 2 and equivalence on all carry-free s
                cf_len = 0
                hits_cf = 0
                for s in range(S_len):
                    if (a0 % (p2 * p2)) + q * p1 * s >= p2 * p2:
                        break
                    cf_len += 1
                    ms = m_sub + s * q * step12
                    v2_s = vp_fact(ms, p2)
                    pred = v2_0 + q * p1 * s + (c0 + q * p1 * s) // p2
                    require(v2_s == pred, f"Identity 2 failed: {(q,p2,p1,m_sub,s)}")
                    id2_checks += 1

                    lhs = (v2_s % q == 0)
                    rot_val = (c0 + q * p1 * s) % (q * p2)
                    rhs = (r0 * p2 <= rot_val < (r0 + 1) * p2)
                    require(lhs == rhs, f"Equivalence failed: {(q,p2,p1,m_sub,s)}")
                    equiv_checks += 1
                    if lhs:
                        hits_cf += 1

                # Verify explicit Erdős-Turán upper bound on carry-free prefix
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

        # Explicitly test carry_hit_mod_cube_band on carry-hit starting points
        S0_test = 2
        Delta = S0_test * q * p1 * p2
        if 2 * Delta < p2 ** 3:
            for trial in range(40):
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


def audit_finite_density_comparison(X_max: int = 200_000) -> dict:
    """Compare G(m) = 1 vs Region A+B (v4.1 61.4% proof) up to X_max."""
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
    parser = argparse.ArgumentParser(description="Audit Conjecture 4.1 density-1 proof constants and identities.")
    parser.add_argument(
        "--json-out",
        default=str(pathlib.Path(__file__).resolve().parent / "conjecture41_audit.json"),
        help="Path to write JSON summary.",
    )
    args = parser.parse_args()

    iv_res = audit_interval_constants()
    id_res = audit_exact_identities()
    fin_res = audit_finite_density_comparison(200_000)

    summary = {
        "theorem": "Conjecture 4.1 (Unconditional Density-1 All-Exponent Exclusion: lim_{X->inf} #{m<=X : G(m)=1}/X = 1)",
        "interval_audit": iv_res,
        "exact_identity_audit": id_res,
        "finite_scale_comparison": fin_res,
        "status": "PASS",
    }

    out_path = pathlib.Path(args.json_out)
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"OK: Conjecture 4.1 80-digit interval & exact identity audit passed -> {out_path}")
    print(f"    c0 in [{iv_res['c0_band_product_lo']}, {iv_res['c0_band_product_hi']}], "
          f"Chebyshev ratio <= {iv_res['chebyshev_exact_ratio_hi']} (< 100)")
    print(f"    Identities verified: id1={id_res['id1_checks']}, unique_mod={id_res['unique_mod_checks']}, "
          f"id2={id_res['id2_checks']}, equiv={id_res['equiv_checks']}, "
          f"carry_band={id_res['carry_band_checks']}, et_chunks={id_res['erdos_turan_chunk_checks']}")
    print(f"    X={fin_res['X_max']}: G(m)=1 is {fin_res['g_eq_1_fraction']:.6f} "
          f"(Region A+B covers {fin_res['region_AB_fraction']:.6f}; outside A+B contributes {fin_res['outside_AB_g1_fraction']:.6f})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
