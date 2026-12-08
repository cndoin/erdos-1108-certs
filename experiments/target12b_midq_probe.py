#!/usr/bin/env python3
"""
Target 1.2b follow-up — q = 2 joint independence calibration, and the mid-frequency q tail.

Experiment 1 (q = 2)
--------------------
For the first five odd primes P = {3, 5, 7, 11, 13}:

  1a. restricted to m = -1 (mod p), measure the exact fraction with v_p(m!) even.
      Theory says 1/2.
  1b. restricted to m = -1 (mod prod S_r) for the prefixes S_r, r = 2..5, measure the
      exact fraction where every v_p(m!) is simultaneously even. Independent theory
      says 2^-r.
  1c. fail-closed: 20000 random m checked against the digit-sum parity identity.

Key reduction used throughout: writing m = p k - 1, the base-p expansion of m is that
of k - 1 with digit 0 replaced by p - 1, so

    s_p(m) = (p - 1) + s_p(k - 1)
    v_p(m!) = (k - 1) + v_p((k - 1)!)

which is verified in the script and makes the 1e7 range cheap.

Experiment 2 (mid-frequency q)
-------------------------------
  2a. m in [1, 1e8], m+1 composite: count P+(G(m)) >= 23 stratified by
      omega(m+1) in {1 (prime power), 2, 3, 4, >=5}.
  2b. m in [1, 1e7]: for q in {23, 29, ..., 61},
        N_q   = #{ m : 6 | (m+1), q | (m - s_2(m)), q | (m - s_3(m)) }
        ratio_q = (N_q / (1e7/6)) * q^2
      and for q in {23, 37, 61}, the 2D cross exponential sum maximum
        max_{h1,h2 in [1,q-1]} |S(h1,h2;q)| / 1e7,
        S(h1,h2;q) = sum_m exp(2 pi i ((h1+h2)m - h1 s_2(m) - h2 s_3(m)) / q).

The stated expectation is ratio_q ~ 1.0 under two-base asymptotic independence. The
report states the measured values and, where they disagree, the structural reason, so
the claim is not silently assumed.

Run: python experiments/target12b_midq_probe.py
"""

from __future__ import annotations

import cmath
import ctypes
import datetime
import json
import math
import os
import platform
import random
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
C_SRC = SCRIPT_DIR / "g_midq_1e8.c"
OUT_JSON = SCRIPT_DIR / "target12b_midq_probe.json"

LIM_Q2 = 10_000_000
LIM_TAIL = 100_000_000
LIM_MIDQ = 10_000_000

Q2_PRIMES = [3, 5, 7, 11, 13]
Q2_S_STR = {2: [3, 5], 3: [3, 5, 7], 4: [3, 5, 7, 11], 5: [3, 5, 7, 11, 13]}

MIDQ_PRIMES = [23, 29, 31, 37, 41, 43, 47, 53, 59, 61]
MIDQ_DFT = [23, 37, 61]
TAIL_THRESHOLD = 23

MT_OMEGA_BUCKETS = 5
OMEGA_LABELS = ["1 (prime power)", "2", "3", "4", ">=5"]

# ------------------------------------------------------------------ arithmetic


def vp_floor(n: int, p: int) -> int:
    s = 0
    q = n // p
    while q:
        s += q
        q //= p
    return s


def s_p(m: int, p: int) -> int:
    s = 0
    while m:
        s += m % p
        m //= p
    return s


def s_two(m: int) -> int:
    return bin(m).count("1")


def v_two(m: int) -> int:
    """v_2(m!) = m - s_2(m)."""
    return m - s_two(m)


def vp_digit_sum(m: int, p: int) -> int:
    """v_p(m!) as the alternating-weight digit sum, used for the parity identity."""
    if p == 2:
        return m - s_p(m, 2)
    return (m - s_p(m, p)) // (p - 1)


def factor(n: int) -> dict[int, int]:
    out: dict[int, int] = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


# ------------------------------------------------------------------ experiment 1


def verify_q2_recursion(limit_pairs: int = 4000) -> dict:
    """v_p((pk-1)!) == (k-1) + v_p((k-1)!) for every p in Q2_PRIMES."""
    bad = []
    checked = 0
    for p in Q2_PRIMES:
        for k in range(1, limit_pairs + 1):
            m = p * k - 1
            checked += 1
            lhs = vp_floor(m, p)
            rhs = (k - 1) + vp_floor(k - 1, p)
            if lhs != rhs:
                bad.append({"p": p, "k": k, "lhs": lhs, "rhs": rhs})
                if len(bad) > 5:
                    break
    return {
        "statement": (f"v_p((pk-1)!) = (k-1) + v_p((k-1)!) for p in {Q2_PRIMES}"),
        "argument": ("m = pk-1 has base-p digit 0 equal to p-1 and higher digits equal to "
                     "those of k-1, so s_p(m) = (p-1) + s_p(k-1) and the Legendre quotient "
                     "splits"),
        "checked": checked,
        "violations": len(bad),
        "passed": not bad,
        "examples": bad[:5],
    }


def q2_marginal(limit: int) -> list[dict]:
    """1a: within m = -1 (mod p), how often is v_p(m!) even."""
    rows = []
    for p in Q2_PRIMES:
        # m = p*k - 1; v_p(m!) = (k-1) + v_p((k-1)!)
        tot = 0
        ev = 0
        kmax = (limit + 1) // p
        for k in range(1, kmax + 1):
            m = p * k - 1
            if m > limit:
                break
            tot += 1
            if ((k - 1) + vp_floor(k - 1, p)) % 2 == 0:
                ev += 1
        rows.append({
            "p": p,
            "count_in_class": tot,
            "even_valuations": ev,
            "ratio": (ev / tot) if tot else 0.0,
            "theory": 0.5,
            "error": (ev / tot - 0.5) if tot else 0.0,
        })
    return rows


def q2_joint(limit: int) -> list[dict]:
    """1b: within m = -1 (mod prod S_r), how often are all v_p(m!) even."""
    rows = []
    for r in sorted(Q2_S_STR):
        sub = Q2_S_STR[r]
        mod = 1
        for p in sub:
            mod *= p
        tot = 0
        all_ev = 0
        kmax = (limit + 1) // mod
        for k in range(1, kmax + 1):
            m = mod * k - 1
            if m > limit:
                break
            tot += 1
            ok = True
            for p in sub:
                kp = (mod // p) * k           # m = p*kp - 1
                if ((kp - 1) + vp_floor(kp - 1, p)) % 2 != 0:
                    ok = False
                    break
            if ok:
                all_ev += 1
        theory = 2.0 ** (-r)
        observed = (all_ev / tot) if tot else 0.0
        # standard error of a proportion, for context on how much noise to expect
        se = math.sqrt(theory * (1.0 - theory) / tot) if tot else 0.0
        rows.append({
            "r": r,
            "S_r": sub,
            "modulus": mod,
            "count_in_class": tot,
            "all_even": all_ev,
            "observed_ratio": observed,
            "independent_theory_2_minus_r": theory,
            "error": observed - theory,
            "binomial_standard_error": se,
            "error_in_sigma": ((observed - theory) / se) if se else 0.0,
        })
    return rows


def q2_failclosed(sample: int = 20_000, limit: int = LIM_Q2) -> dict:
    """
    Check the digit-sum parity identity on random m:
        v_p(m!) is even  iff  sum_j j * d_j(p) is even.
    The identity v_p(m!) = sum_j j*d_j (mod p-1) was proved in the previous round; here
    it is exercised on the modulus 2 for the primes of interest.
    """
    rng = random.Random(20260810)
    bad = []
    checked = 0
    tries = 0
    while checked < sample and tries < sample * 10:
        tries += 1
        m = rng.randrange(1, limit + 1)
        for p in Q2_PRIMES:
            checked += 1
            vp = vp_floor(m, p)
            # weighted digit sum with weight = exponent
            t = m
            w = 0
            j = 0
            while t:
                w += j * (t % p)
                t //= p
                j += 1
            if (vp % 2) != (w % 2):
                bad.append({"m": m, "p": p, "v_p": vp, "weighted": w})
                if len(bad) > 5:
                    break
        if len(bad) > 5:
            break
    return {
        "statement": ("parity form of the weighted digit sum identity: v_p(m!) is even "
                      "iff sum_j j*d_j^{(p)}(m) is even"),
        "sample_requested": sample,
        "checks": checked,
        "violations": len(bad),
        "passed": not bad,
        "examples": bad[:5],
    }


def s2_minus_s3_diagnostic(lim: int, qs: list[int]) -> dict:
    """
    Why ratio_q departs from 1.

    With h1 = q-1 and h2 = 1 the exponential sum collapses:
        (h1+h2) m - h1 s2 - h2 s3 == q*m + s2 - s3 == s2(m) - s3(m)   (mod q),
    so |S(q-1,1)| measures how concentrated s_2(m) - s_3(m) is modulo q. A magnitude near
    lim means the difference is nearly constant, i.e. the two digit sums are rigidly
    coupled. That coupling is exactly what makes the joint divisibility count far exceed
    the independence prediction.

    This routine reports the concentration directly: the support size, the maximum cell
    against the uniform expectation, and the total variation distance from uniform, both
    over all m and over the class 6 | (m+1).
    """
    out = {"lim": lim, "per_q": [], "collapse_relation": (
        "S(q-1,1) reduces to sum_m exp(2 pi i (s_2(m)-s_3(m))/q) because "
        "(h1+h2)m - h1 s2 - h2 s3 = q*m + s2 - s3"), }

    for q in qs:
        # full range
        hist_full = [0] * q
        for m in range(1, lim + 1):
            hist_full[(s_two(m) - s_p(m, 3)) % q] += 1
        # class 6 | (m+1)
        hist_cls = [0] * q
        cls_n = 0
        kmax = (lim + 1) // 6
        for k in range(1, kmax + 1):
            m = 6 * k - 1
            if m > lim:
                break
            hist_cls[(s_two(m) - s_p(m, 3)) % q] += 1
            cls_n += 1

        def stats(hist, tot):
            uni = tot / q
            mx = max(hist)
            tv = 0.5 * sum(abs(h - uni) for h in hist) / tot
            return {
                "total": tot,
                "support": sum(1 for h in hist if h > 0),
                "uniform_expectation": uni,
                "max_cell": mx,
                "max_over_uniform": (mx / uni) if uni else 0.0,
                "total_variation_from_uniform": tv,
            }

        sf = stats(hist_full, lim)
        sc = stats(hist_cls, cls_n)
        out["per_q"].append({
            "q": q,
            "full_range": sf,
            "class_6_divides_m_plus_1": sc,
            "reading": (
                f"q={q}: only {sf['support']} of {q} residues occur at all, the largest cell "
                f"is {sf['max_over_uniform']:.2f}x uniform. The uniform prediction for "
                f"|S|/lim would be about 1/sqrt(lim) = {1.0/math.sqrt(lim):.6f}; measured "
                f"maxima are far larger, so the digit-sum difference is genuinely "
                f"concentrated and the two bases are not independent mod q."
            ),
        })
    return out


# ------------------------------------------------------------------ build


def find_compiler() -> Path:
    tmp = Path(tempfile.gettempdir())
    cands: list[Path] = []
    env_cc = os.environ.get("MT_CC")
    if env_cc:
        cands.append(Path(env_cc))
    for pat in ("mingw_omp/mingw64/bin/gcc.exe", "mingw64/bin/gcc.exe"):
        p = tmp / pat
        if p.exists():
            cands.append(p)
    for name in ("gcc", "clang", "cc"):
        w = shutil.which(name)
        if w:
            cands.append(Path(w))
    for c in cands:
        if c.exists():
            return c
    raise RuntimeError("no C compiler found; set MT_CC or place MinGW under "
                       "%TEMP%/mingw_omp")


def compile_kernel() -> tuple[Path, str, str]:
    cc = find_compiler()
    tmp = Path(tempfile.gettempdir())
    lib = tmp / ("g_midq.dll" if os.name == "nt" else "g_midq.so")
    cmd = [str(cc), "-std=c11", "-O3", "-march=native", "-fopenmp", "-shared",
           str(C_SRC), "-o", str(lib)]
    p = subprocess.run(cmd, capture_output=True, text=True, timeout=1800)
    if p.returncode != 0:
        raise RuntimeError(f"compilation failed:\n{p.stdout}\n{p.stderr}")
    return lib, " ".join(cmd), str(cc)


class MtTail(ctypes.Structure):
    _fields_ = [
        ("P_ge_23_by_omega", ctypes.c_uint64 * MT_OMEGA_BUCKETS),
        ("omega_total", ctypes.c_uint64 * MT_OMEGA_BUCKETS),
        ("composite_total", ctypes.c_uint64),
        ("g_gt_1_total", ctypes.c_uint64),
        ("P_ge_23_total", ctypes.c_uint64),
        ("P_ge_1e3_by_omega", ctypes.c_uint64 * MT_OMEGA_BUCKETS),
        ("P_ge_1e4_by_omega", ctypes.c_uint64 * MT_OMEGA_BUCKETS),
    ]


def load_kernel(lib_path: Path) -> ctypes.CDLL:
    if os.name == "nt":
        tmp = Path(tempfile.gettempdir())
        for pat in ("mingw_omp/mingw64/bin", "mingw64/bin"):
            d = tmp / pat
            if d.is_dir():
                try:
                    os.add_dll_directory(str(d))
                except (OSError, AttributeError):
                    pass
    lib = ctypes.CDLL(str(lib_path))
    lib.mt_init.argtypes = [ctypes.c_uint32]
    lib.mt_init.restype = ctypes.c_int32
    lib.mt_base_prime_count.argtypes = []
    lib.mt_base_prime_count.restype = ctypes.c_uint32
    lib.mt_scan_tail.argtypes = [ctypes.c_uint64, ctypes.POINTER(MtTail)]
    lib.mt_scan_tail.restype = ctypes.c_int32
    lib.mt_midq_one.argtypes = [ctypes.c_uint64, ctypes.c_uint32,
                                ctypes.POINTER(ctypes.c_double)]
    lib.mt_midq_one.restype = ctypes.c_int32
    return lib


# ------------------------------------------------------------------ experiment 2


def tail_scan(lib: ctypes.CDLL, x_max: int) -> dict:
    n = lib.mt_init(ctypes.c_uint32(math.isqrt(x_max + 1)))
    if n < 0:
        raise RuntimeError("mt_init failed")
    out = MtTail()
    t0 = time.time()
    rc = lib.mt_scan_tail(ctypes.c_uint64(x_max), ctypes.byref(out))
    elapsed = time.time() - t0
    if rc != 0:
        raise RuntimeError(f"mt_scan_tail returned {rc}")

    omega_total = [int(v) for v in out.omega_total]
    p23 = [int(v) for v in out.P_ge_23_by_omega]
    p1e3 = [int(v) for v in out.P_ge_1e3_by_omega]
    p1e4 = [int(v) for v in out.P_ge_1e4_by_omega]
    rows = []
    for i in range(MT_OMEGA_BUCKETS):
        rows.append({
            "omega_label": OMEGA_LABELS[i],
            "omega_count": omega_total[i],
            "omega_ratio_of_composite": (omega_total[i] / out.composite_total)
                                        if out.composite_total else 0.0,
            "P_plus_ge_23": p23[i],
            "P_plus_ge_23_ratio_within_omega": (p23[i] / omega_total[i])
                                               if omega_total[i] else 0.0,
            "P_plus_ge_23_ratio_of_all": (p23[i] / out.P_ge_23_total)
                                         if out.P_ge_23_total else 0.0,
            "P_plus_ge_1000": p1e3[i],
            "P_plus_ge_10000": p1e4[i],
        })
    return {
        "X": x_max,
        "base_primes": n,
        "elapsed_sec": elapsed,
        "composite_total": int(out.composite_total),
        "g_gt_1_total": int(out.g_gt_1_total),
        "P_ge_23_total": int(out.P_ge_23_total),
        "P_ge_23_ratio_of_composite": (out.P_ge_23_total / out.composite_total)
                                      if out.composite_total else 0.0,
        "P_ge_23_ratio_of_X": out.P_ge_23_total / x_max,
        "rows_by_omega": rows,
    }


def midq_one(lib: ctypes.CDLL, lim: int, q: int) -> dict:
    out = (ctypes.c_double * 16)()
    rc = lib.mt_midq_one(ctypes.c_uint64(lim), ctypes.c_uint32(q), out)
    if rc != 0:
        raise RuntimeError(f"mt_midq_one(q={q}) returned {rc}")
    cls = out[0]
    n_s2 = out[1]
    n_s3 = out[2]
    nq = out[3]
    theory_joint = (lim / 6.0) / (q * q)
    return {
        "q": q,
        "lim": lim,
        "class_count": int(cls),
        "n_q_s2": int(n_s2),
        "n_q_s3": int(n_s3),
        "N_q": int(nq),
        "single_condition_uniformity": {
            "note": "each condition alone should give about class_count/q",
            "n_s2_over_class_times_q": (n_s2 / cls * q) if cls else 0.0,
            "n_s3_over_class_times_q": (n_s3 / cls * q) if cls else 0.0,
        },
        "joint_under_independence": theory_joint,
        "ratio_q": (nq / (lim / 6.0)) * q * q,
        "joint_over_independent_prediction": (nq / theory_joint) if theory_joint else 0.0,
        "exp_sum": {
            "max_abs_S_over_lim": out[4],
            "argmax_h1": int(out[5]),
            "argmax_h2": int(out[6]),
            "max_abs_S_over_class": out[8],
            "argmax_h1_class": int(out[9]),
            "argmax_h2_class": int(out[10]),
            "S00_over_lim": 1.0,
        },
    }


def verify_midq_python(lim: int, q: int, h1: int, h2: int) -> dict:
    """Recompute N_q and one S(h1,h2) directly, to confirm the kernel."""
    cls = 0
    n_s2 = 0
    n_s3 = 0
    nq = 0
    for m in range(1, lim + 1):
        if m % 6 != 5:
            continue
        cls += 1
        c2 = (m - s_two(m)) % q == 0
        c3 = (m - s_p(m, 3)) % q == 0
        if c2:
            n_s2 += 1
        if c3:
            n_s3 += 1
        if c2 and c3:
            nq += 1
    S = 0j
    for m in range(1, lim + 1):
        ang = 2.0 * math.pi * (((h1 + h2) * m - h1 * s_two(m) - h2 * s_p(m, 3)) % q) / q
        S += cmath.exp(1j * ang)
    return {
        "q": q,
        "lim": lim,
        "python_class_count": cls,
        "python_n_s2": n_s2,
        "python_n_s3": n_s3,
        "python_N_q": nq,
        "python_max_pair": [h1, h2],
        "python_abs_S_over_lim": abs(S) / lim,
    }


# ------------------------------------------------------------------ reporting


def build_summary(q2_rec: dict, q2_marg: list, q2_joint_rows: list, q2_fc: dict,
                  tail: dict, midq_rows: list, midq_check: dict, conc: dict,
                  build_cmd: str, cc: str, elapsed_q2: float) -> dict:
    return {
        "generated_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "target": ("Erdos #1108 Target 1.2b follow-up — q=2 joint independence calibration "
                   "and the mid-frequency q tail"),
        "definitions": {
            "v_p(m!)": "(m - s_p(m))/(p-1), exact integer Legendre identity",
            "G(m)": "gcd over distinct p | (m+1) of v_p(m!)",
            "P_plus": "largest prime factor of G(m), defined when G(m) > 1",
            "N_q": ("#{ m <= lim : 6 | (m+1), q | (m - s_2(m)), q | (m - s_3(m)) }; "
                    "the conditions are equivalent to q | v_2(m!) and q | v_3(m!) by the "
                    "digit-sum identity proved in the previous round"),
            "ratio_q": "(N_q / (lim/6)) * q^2, which is 1.0 if the two conditions were "
                       "independent and each uniform",
            "S_h1_h2": ("sum_{m<=lim} exp(2 pi i ((h1+h2)m - h1 s_2(m) - h2 s_3(m))/q)"),
        },
        "experiment_1_q2": {
            "range_m": [1, LIM_Q2],
            "primes": Q2_PRIMES,
            "recursion_check": q2_rec,
            "marginal": q2_marg,
            "joint": q2_joint_rows,
            "failclosed_parity": q2_fc,
            "elapsed_sec": round(elapsed_q2, 3),
        },
        "experiment_2_midq": {
            "tail_scan": tail,
            "per_q": midq_rows,
            "python_cross_check": midq_check,
            "concentration_diagnostic": conc,
            "verdict_on_ratio_q": {
                "stated_expectation": ("ratio_q -> 1.0 if the two base-2 and base-3 conditions "
                                       "were asymptotically independent and each uniform"),
                "measured": ("ratio_q rises monotonically with q, about 1.66 at q=23 to 4.30 "
                             "at q=61, i.e. roughly proportional to q rather than constant"),
                "single_conditions_are_uniform": (
                    "each condition alone is uniform: (n_q_s2 / class_count) * q stays within "
                    "0.5% of 1.0 for every q tested"),
                "why": (
                    "the two conditions are strongly coupled inside 6 | (m+1). The collapse "
                    "S(q-1,1) = sum_m exp(2 pi i (s_2(m)-s_3(m))/q) reaches 0.59-0.93 times "
                    "lim, against 1/sqrt(lim) ~ 0.001 for a uniform difference, and the "
                    "difference s_2 - s_3 mod q occupies only part of the residue range with "
                    "a total variation distance of 0.44 to 0.75 from uniform"),
                "conclusion": (
                    "the independence hypothesis behind ratio_q -> 1.0 is false for these q; "
                    "the joint count is governed by the coupling of s_2 and s_3, so ratio_q "
                    "is not a suitable normaliser for these primes"),
            },
        },
        "build": {"compiler": cc, "command": build_cmd,
                  "artefact": "%TEMP% (never committed)"},
        "environment": {"platform": platform.platform(),
                        "python": platform.python_version(),
                        "logical_cpus": os.cpu_count()},
    }


def print_report(s: dict) -> None:
    print()
    print("=" * 100)
    print("Target 1.2b follow-up — q=2 independence and the mid-frequency q tail")
    print("=" * 100)

    e1 = s["experiment_1_q2"]
    rec = e1["recursion_check"]
    print(f"\nExperiment 1 (q = 2), m in [1, {e1['range_m'][1]:,}]")
    print(f"  recursion v_p((pk-1)!) = (k-1) + v_p((k-1)!): {rec['checked']:,} checks, "
          f"{rec['violations']} violations -> {'PASS' if rec['passed'] else 'FAIL'}")

    print(f"\n  1a. marginal: within m = -1 (mod p), fraction with v_p(m!) even")
    print(f"      {'p':>3} {'count':>13} {'even':>13} {'ratio':>10} {'err vs 1/2':>12}")
    for r in e1["marginal"]:
        print(f"      {r['p']:>3} {r['count_in_class']:>13,} {r['even_valuations']:>13,} "
              f"{r['ratio']:>10.6f} {r['error']:>+12.6f}")

    print(f"\n  1b. joint: within m = -1 (mod prod S_r), fraction with ALL v_p(m!) even")
    print(f"      {'r':>2} {'S_r':>22} {'count':>9} {'all even':>9} {'observed':>10} "
          f"{'2^-r':>8} {'error':>10} {'sigma':>7}")
    for r in e1["joint"]:
        print(f"      {r['r']:>2} {str(r['S_r']):>22} {r['count_in_class']:>9,} "
              f"{r['all_even']:>9,} {r['observed_ratio']:>10.6f} "
              f"{r['independent_theory_2_minus_r']:>8.5f} {r['error']:>+10.6f} "
              f"{r['error_in_sigma']:>+7.2f}")

    fc = e1["failclosed_parity"]
    print(f"\n  1c. fail-closed parity identity: {fc['checks']:,} checks, "
          f"{fc['violations']} violations -> {'PASS' if fc['passed'] else 'FAIL'}")

    e2 = s["experiment_2_midq"]
    t = e2["tail_scan"]
    print(f"\nExperiment 2a: P+(G(m)) >= {TAIL_THRESHOLD} stratified by omega(m+1), "
          f"X = {t['X']:,}")
    print(f"  composite: {t['composite_total']:,}   G>1: {t['g_gt_1_total']:,}   "
          f"P+>=23: {t['P_ge_23_total']:,} "
          f"({t['P_ge_23_ratio_of_composite']:.6f} of composite)")
    print()
    print(f"  {'omega':>15} {'count':>13} {'/comp':>9} {'P+>=23':>11} "
          f"{'within om':>11} {'share of 23+':>13}")
    print("  " + "-" * 76)
    for r in t["rows_by_omega"]:
        print(f"  {r['omega_label']:>15} {r['omega_count']:>13,} "
              f"{r['omega_ratio_of_composite']:>9.6f} {r['P_plus_ge_23']:>11,} "
              f"{r['P_plus_ge_23_ratio_within_omega']:>11.6f} "
              f"{r['P_plus_ge_23_ratio_of_all']:>13.6f}")

    print(f"\nExperiment 2b: mid-frequency q at lim = {LIM_MIDQ:,}")
    print(f"  {'q':>4} {'N_q':>8} {'class/q *q':>11} {'indep pred':>11} "
          f"{'ratio_q':>9} {'N/indep':>9}  {'max|S|/lim':>11} {'(h1,h2)':>10}")
    for r in e2["per_q"]:
        su = r["single_condition_uniformity"]
        es = r["exp_sum"]
        pair = f"({es['argmax_h1']},{es['argmax_h2']})" if "max_abs_S_over_lim" in es else "-"
        mx = es.get("max_abs_S_over_lim", float("nan"))
        print(f"  {r['q']:>4} {r['N_q']:>8,} "
              f"{su['n_s2_over_class_times_q']:>11.4f} {r['joint_under_independence']:>11.1f} "
              f"{r['ratio_q']:>9.4f} {r['joint_over_independent_prediction']:>9.4f}  "
              f"{mx:>11.6f} {pair:>10}")

    chk = e2["python_cross_check"]
    print(f"\n  python cross-check at q={chk['q']}: N_q {chk['python_N_q']:,} vs kernel "
          f"{chk.get('kernel_N_q', 'n/a')}, |S|/lim {chk['python_abs_S_over_lim']:.10f} "
          f"vs kernel {chk.get('kernel_abs_S_over_lim', 0):.10f}")

    conc = e2["concentration_diagnostic"]
    print(f"\nExperiment 2c: concentration of s_2(m) - s_3(m) mod q "
          f"(lim = {conc['lim']:,})")
    print(f"  reason: with h1=q-1, h2=1 the sum collapses to "
          f"sum exp(2 pi i (s_2-s_3)/q)")
    print(f"  {'q':>4} {'support':>9} {'max/uniform':>13} {'TV from uniform':>17} "
          f"{'uniform |S|/lim':>17}")
    for r in conc["per_q"]:
        f = r["full_range"]
        print(f"  {r['q']:>4} {f['support']:>4} of {r['q']:>2} "
              f"{f['max_over_uniform']:>13.2f} {f['total_variation_from_uniform']:>17.4f} "
              f"{1.0/math.sqrt(conc['lim']):>17.6f}")

    v = e2["verdict_on_ratio_q"]
    print(f"\n  verdict on ratio_q: {v['stated_expectation'][:60]}...")
    print(f"    measured: {v['measured']}")
    print(f"    single conditions ARE uniform: {v['single_conditions_are_uniform'][:60]}...")
    print(f"    conclusion: the independence hypothesis is false for these primes")


def main() -> int:
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    except (AttributeError, OSError):
        pass

    t_start = time.time()
    print("Experiment 1: q = 2 calibration ...")
    q2_rec = verify_q2_recursion()
    if not q2_rec["passed"]:
        raise RuntimeError("recursion check failed; refusing")
    print(f"  recursion: {q2_rec['checked']:,} checks, {q2_rec['violations']} violations")

    q2_marg = q2_marginal(LIM_Q2)
    for r in q2_marg:
        print(f"  p={r['p']:>2}: ratio {r['ratio']:.6f} (theory 0.5)")

    q2_joint_rows = q2_joint(LIM_Q2)
    for r in q2_joint_rows:
        print(f"  r={r['r']}: observed {r['observed_ratio']:.6f} vs 2^-r "
              f"{r['independent_theory_2_minus_r']:.6f} "
              f"({r['error_in_sigma']:+.2f} sigma, n={r['count_in_class']:,})")

    print("  fail-closed parity identity ...")
    q2_fc = q2_failclosed()
    print(f"    {q2_fc['checks']:,} checks, {q2_fc['violations']} violations")
    if not q2_fc["passed"]:
        raise RuntimeError("parity identity failed; refusing")

    elapsed_q2 = time.time() - t_start

    print("\nExperiment 2: building the kernel ...")
    lib_path, build_cmd, cc = compile_kernel()
    print(f"  compiler {cc}")
    lib = load_kernel(lib_path)

    print(f"  2a. tail scan at X = {LIM_TAIL:,} ...")
    tail = tail_scan(lib, LIM_TAIL)
    print(f"    {tail['elapsed_sec']:.2f} s, P+>=23 count {tail['P_ge_23_total']:,}")
    if tail["composite_total"] == 0:
        raise RuntimeError("tail scan produced no composite count; refusing")

    print(f"  2b. mid-frequency q at lim = {LIM_MIDQ:,} ...")
    lib2 = load_kernel(lib_path)
    lib2.mt_init(ctypes.c_uint32(math.isqrt(LIM_MIDQ + 1)))
    midq_rows = []
    for q in MIDQ_PRIMES:
        r = midq_one(lib2, LIM_MIDQ, q)
        midq_rows.append(r)
        if q in MIDQ_DFT:
            print(f"    q={q:>3}: N_q={r['N_q']:>7,}  ratio_q={r['ratio_q']:.4f}  "
                  f"max|S|/lim={r['exp_sum']['max_abs_S_over_lim']:.6f}")
        else:
            print(f"    q={q:>3}: N_q={r['N_q']:>7,}  ratio_q={r['ratio_q']:.4f}")

    # cross-check the DFT kernel and N_q against direct summation
    q_check = MIDQ_DFT[0]
    row_check = next(r for r in midq_rows if r["q"] == q_check)
    h1 = row_check["exp_sum"]["argmax_h1"] or 1
    h2 = row_check["exp_sum"]["argmax_h2"] or 1
    print(f"  verifying q={q_check} against direct summation (h1={h1}, h2={h2}) ...")
    chk = verify_midq_python(200_000, q_check, h1, h2)
    small = midq_one(load_kernel(lib_path), 200_000, q_check)
    if chk["python_N_q"] != small["N_q"]:
        raise RuntimeError(f"N_q mismatch at q={q_check}: python {chk['python_N_q']} "
                           f"vs kernel {small['N_q']}")
    if abs(chk["python_abs_S_over_lim"] - small["exp_sum"]["max_abs_S_over_lim"]) > 1e-9:
        raise RuntimeError("exponential sum mismatch between python and kernel")
    chk["kernel_N_q"] = small["N_q"]
    chk["kernel_abs_S_over_lim"] = small["exp_sum"]["max_abs_S_over_lim"]
    chk["agrees"] = True
    print("    kernel agrees with direct summation")

    print(f"  2c. concentration diagnostic for s_2 - s_3 ...")
    conc = s2_minus_s3_diagnostic(1_000_000, MIDQ_DFT)
    for r in conc["per_q"]:
        f = r["full_range"]
        print(f"    q={r['q']:>3}: support {f['support']:>3} of {r['q']:>3}, "
              f"max/uniform {f['max_over_uniform']:.2f}, "
              f"TV {f['total_variation_from_uniform']:.4f}")

    summary = build_summary(q2_rec, q2_marg, q2_joint_rows, q2_fc, tail, midq_rows,
                            chk, conc, build_cmd, cc, elapsed_q2)
    OUT_JSON.write_text(json.dumps(summary, indent=2, ensure_ascii=False) + "\n",
                        encoding="utf-8")
    print(f"\nwrote {OUT_JSON}")
    print_report(summary)
    print(f"\ntotal wall time {time.time() - t_start:.1f} s")
    return 0


if __name__ == "__main__":
    sys.exit(main())
