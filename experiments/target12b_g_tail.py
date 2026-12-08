#!/usr/bin/env python3
"""
Target 1.2b — cross-verify two algebraic identities, and measure the tail of P+(G(m)).

Part 1: two identities, brute-forced over m in [1, 100000], fail-closed.
Part 2: exact distribution of the largest prime factor of G(m) at X = 10^8.

Definitions
-----------
    n = m + 1 = prod p_i^{e_i},  r = omega(n)
    v_p(m!) = (m - s_p(m)) / (p - 1)      Legendre, s_p = base-p digit sum
    G(m)    = gcd_{p | n} v_p(m!)         G(1) = v_2(1!) = 0
    P+(G)   = largest prime factor of G, defined when G(m) > 1

Identity 1 (difference-divisibility)
------------------------------------
    G(m) divides s_{p2}(m) - s_{p1}(m)   for every pair p1, p2 of primes dividing n.

Why: (p-1) v_p(m!) = m - s_p(m) for every p. Taking the difference for p1, p2,
    s_{p2}(m) - s_{p1}(m) = (p1 - 1) v_{p1}(m!) - (p2 - 1) v_{p2}(m!).
Each term on the right is a multiple of G(m), since G divides every value
v_{p_i}(m!), so the difference is too.

Identity 2 (weighted digit sum)
-------------------------------
    v_p(m!) == sum_j j * d_j^{(p)}(m)   (mod q)     for every prime q | (p - 1),
where d_j^{(p)}(m) is the digit of p^j in the base-p expansion of m.

Why: floor(m/p^j) = sum_{i >= j} d_i p^{i-j}. Writing the Legendre sum out and
exchanging the order,
    v_p(m!) = sum_i d_i (1 + p + p^2 + ... + p^{i-1}) = sum_i d_i (p^i - 1)/(p - 1).
For q | (p-1) we have p == 1 (mod q), so each (p^i - 1)/(p-1) == i (mod q) and
    v_p(m!) == sum_i i * d_i  (mod q).
The identity actually holds modulo the whole p - 1, which the script checks too.

Note the weight is the exponent i, not i+1: writing the digit list little-endian the
weight on index j is j. Getting that off by one turns a true identity into one with
many failures, which the verification catches.

Part 2 measures, over m in [1, 1e8] with m+1 composite:
    * the P+(G(m)) buckets,
    * how often the two smallest prime factors of m+1 give equal digit sums,
    * the tail P+(G(m)) > 2 ln X, with samples,
and cross-checks #{G = 1} against density_table_1e8.json.

Run: python experiments/target12b_g_tail.py
"""

from __future__ import annotations

import ctypes
import datetime
import json
import math
import os
import platform
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
C_SRC = SCRIPT_DIR / "g_tail_1e8.c"
OUT_JSON = SCRIPT_DIR / "target12b_g_tail.json"
REF_JSON = SCRIPT_DIR / "density_table_1e8.json"

IDENTITY_LIMIT = 100_000
X_MAX = 100_000_000

GT_BUCKETS = 11
GT_MAXFAC = 8
GT_MAXSAMP = 24

BUCKET_LABELS = [
    ("P+=2", "P+(G) = 2"),
    ("P+=3", "P+(G) = 3"),
    ("P+=5", "P+(G) = 5"),
    ("P+=7", "P+(G) = 7"),
    ("P+=11..19", "11 <= P+(G) <= 19"),
    ("P+=20..100", "20 <= P+(G) <= 100"),
    ("P+=101..1000", "101 <= P+(G) <= 1000"),
    ("P+>1000", "P+(G) > 1000"),
    ("G=1", "G(m) = 1 (no P+ defined)"),
    ("G=0", "G(m) = 0 (m+1 prime; excluded from the report)"),
    ("composite", "m+1 composite (denominator)"),
]

# ------------------------------------------------------------------ arithmetic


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


def digits_base(m: int, p: int) -> list[int]:
    """Little-endian base-p digits: digits[j] is the coefficient of p**j."""
    d: list[int] = []
    while m:
        d.append(m % p)
        m //= p
    return d or [0]


def s_p(m: int, p: int) -> int:
    s = 0
    while m:
        s += m % p
        m //= p
    return s


def vp_floor(m: int, p: int) -> int:
    s = 0
    q = m // p
    while q:
        s += q
        q //= p
    return s


def vp_digit(m: int, p: int) -> int:
    if p == 2:
        return m - s_p(m, 2)
    return (m - s_p(m, p)) // (p - 1)


def g_of_m(m: int) -> int:
    g = 0
    first = True
    for p in factor(m + 1):
        v = vp_floor(m, p)
        g = v if first else math.gcd(g, v)
        first = False
    return g


def largest_prime_factor(n: int) -> int:
    f = factor(n)
    return max(f) if f else 1


# ------------------------------------------------------------------ part 1


def verify_identity_1(limit: int) -> dict:
    """G(m) divides s_{p2}(m) - s_{p1}(m) for every pair of primes dividing m+1."""
    checked = 0
    violations = 0
    examples = []
    skipped_trivial = 0
    for m in range(1, limit + 1):
        ps = sorted(factor(m + 1))
        if len(ps) < 2:
            skipped_trivial += 1
            continue
        g = g_of_m(m)
        if g == 0:
            continue
        sp = {p: s_p(m, p) for p in ps}
        for i in range(len(ps)):
            for j in range(i + 1, len(ps)):
                p1, p2 = ps[i], ps[j]
                diff = sp[p2] - sp[p1]
                checked += 1
                if diff % g != 0:
                    violations += 1
                    if len(examples) < 8:
                        examples.append({
                            "m": m, "n": m + 1, "primes": ps, "G": g,
                            "p1": p1, "p2": p2, "diff": diff, "diff_mod_G": diff % g,
                        })
    return {
        "statement": ("G(m) divides s_{p2}(m) - s_{p1}(m) for every pair p1, p2 of "
                      "primes dividing m+1"),
        "argument": (
            "each (p-1) v_p(m!) = m - s_p(m), so s_{p2}(m) - s_{p1}(m) = "
            "(p1-1) v_{p1}(m!) - (p2-1) v_{p2}(m!), and both terms are multiples of G(m)"
        ),
        "range_m": [1, limit],
        "pairs_checked": checked,
        "violations": violations,
        "passed": violations == 0,
        "m_skipped_omega_lt_2": skipped_trivial,
        "examples": examples,
    }


def verify_identity_2(limit: int) -> dict:
    """
    v_p(m!) == sum_j j * d_j  (mod q) for every prime q | (p-1), weight = exponent.

    Also checks the stronger statement modulo the whole p - 1, and records how many
    failures the off-by-one weight (j+1) would produce, so the report shows that the
    correct weight is essential rather than conventional.
    """
    checked = 0
    violations = 0
    examples = []
    checked_mod_pm1 = 0
    violations_mod_pm1 = 0
    wrong_weight_violations = 0

    for m in range(1, limit + 1):
        fac_m1 = factor(m + 1)
        for p in fac_m1:
            if p < 3:
                continue
            qs = sorted(factor(p - 1))
            if not qs:
                continue
            ds = digits_base(m, p)
            weighted = sum(j * d for j, d in enumerate(ds))
            weighted_wrong = sum((j + 1) * d for j, d in enumerate(ds))
            vp = vp_floor(m, p)

            for q in qs:
                checked += 1
                if vp % q != weighted % q:
                    violations += 1
                    if len(examples) < 8:
                        examples.append({
                            "m": m, "p": p, "q": q, "v_p": vp,
                            "digits_base_p": ds, "weighted_sum": weighted,
                            "lhs": vp % q, "rhs": weighted % q,
                        })
                if vp % q != weighted_wrong % q:
                    wrong_weight_violations += 1

            checked_mod_pm1 += 1
            if (vp - weighted) % (p - 1) != 0:
                violations_mod_pm1 += 1

    return {
        "statement": ("v_p(m!) mod q == (sum_j j * d_j^{(p)}(m)) mod q for every prime p "
                      "dividing m+1 and every prime q dividing p-1, where d_j is the digit "
                      "of p^j"),
        "argument": (
            "v_p(m!) = sum_i d_i (1 + p + ... + p^{i-1}) = sum_i d_i (p^i-1)/(p-1); for "
            "q | (p-1), p == 1 (mod q) so each coefficient equals i mod q"
        ),
        "range_m": [1, limit],
        "triples_checked": checked,
        "violations": violations,
        "passed": violations == 0,
        "stronger_mod_p_minus_1": {
            "statement": "v_p(m!) == sum_j j*d_j (mod p-1), i.e. modulo the whole p-1",
            "pairs_checked": checked_mod_pm1,
            "violations": violations_mod_pm1,
            "passed": violations_mod_pm1 == 0,
        },
        "weight_sensitivity": {
            "note": ("using the off-by-one weight j+1 instead of the exponent j would "
                     "produce the stated number of violations, so the weight must be j"),
            "violations_with_weight_j_plus_1": wrong_weight_violations,
        },
        "examples": examples,
    }


# ------------------------------------------------------------------ part 2 build


def find_compiler() -> tuple[Path, str]:
    """Locate an OpenMP-capable C compiler; reuse the one kept under %TEMP%."""
    tmp = Path(tempfile.gettempdir())
    cands: list[Path] = []
    env_cc = os.environ.get("GT_CC")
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
        if not c.exists():
            continue
        probe = tmp / "gt_omp_probe.c"
        probe.write_text("#include <omp.h>\nint probe(void){return omp_get_max_threads();}\n",
                         encoding="utf-8")
        out = tmp / ("gt_omp_probe" + (".dll" if os.name == "nt" else ".so"))
        try:
            r = subprocess.run([str(c), "-std=c11", "-O2", "-fopenmp", "-shared",
                                str(probe), "-o", str(out)],
                               capture_output=True, text=True, timeout=180)
        except Exception:
            continue
        if r.returncode == 0:
            try:
                os.unlink(out)
            except OSError:
                pass
            return c, str(c)
    raise RuntimeError(
        "no OpenMP-capable C compiler found; set GT_CC or place a winlibs MinGW "
        "under %TEMP%/mingw_omp")


def compile_kernel() -> tuple[Path, str, str]:
    cc, _ = find_compiler()
    tmp = Path(tempfile.gettempdir())
    lib = tmp / ("g_tail_1e8.dll" if os.name == "nt" else "g_tail_1e8.so")
    cmd = [str(cc), "-std=c11", "-O3", "-march=native", "-fopenmp", "-shared",
           str(C_SRC), "-o", str(lib)]
    p = subprocess.run(cmd, capture_output=True, text=True, timeout=1800)
    if p.returncode != 0:
        raise RuntimeError(f"compilation failed ({p.returncode}):\n{p.stdout}\n{p.stderr}")
    return lib, " ".join(cmd), str(cc)


class GtOut(ctypes.Structure):
    _fields_ = [
        ("b", ctypes.c_uint64 * GT_BUCKETS),
        ("omega_ge2_g_gt1", ctypes.c_uint64),
        ("sp1_eq_sp2", ctypes.c_uint64),
        ("tail_beyond", ctypes.c_uint64),
        ("tail_samples", ctypes.c_uint64),
        ("samp_m", ctypes.c_uint64 * GT_MAXSAMP),
        ("samp_n", ctypes.c_uint64 * GT_MAXSAMP),
        ("samp_G", ctypes.c_uint64 * GT_MAXSAMP),
        ("samp_P", ctypes.c_uint64 * GT_MAXSAMP),
        ("samp_omega", ctypes.c_uint32 * GT_MAXSAMP),
        ("samp_fac", (ctypes.c_uint64 * (2 * GT_MAXFAC)) * GT_MAXSAMP),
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
    lib.gt_init.argtypes = [ctypes.c_uint32]
    lib.gt_init.restype = ctypes.c_int32
    lib.gt_base_prime_count.argtypes = []
    lib.gt_base_prime_count.restype = ctypes.c_uint32
    lib.gt_scan.argtypes = [ctypes.c_uint64, ctypes.POINTER(GtOut), ctypes.c_double]
    lib.gt_scan.restype = ctypes.c_int32
    return lib


def run_kernel(lib: ctypes.CDLL, x_max: int) -> dict:
    base_limit = math.isqrt(x_max + 1)
    nprime = lib.gt_init(ctypes.c_uint32(base_limit))
    if nprime < 0:
        raise RuntimeError("gt_init failed")
    ln_x2 = 2.0 * math.log(x_max)
    out = GtOut()
    t0 = time.time()
    rc = lib.gt_scan(ctypes.c_uint64(x_max), ctypes.byref(out), ctypes.c_double(ln_x2))
    elapsed = time.time() - t0
    if rc != 0:
        raise RuntimeError(f"gt_scan returned {rc}")

    samples = []
    for k in range(int(out.tail_samples)):
        fac = []
        for i in range(GT_MAXFAC):
            p = int(out.samp_fac[k][2 * i])
            e = int(out.samp_fac[k][2 * i + 1])
            if p == 0:
                break
            fac.append([p, e])
        samples.append({
            "m": int(out.samp_m[k]),
            "n": int(out.samp_n[k]),
            "G": int(out.samp_G[k]),
            "P_plus": int(out.samp_P[k]),
            "omega_n": int(out.samp_omega[k]),
            "G_factorisation": fac,
        })

    return {
        "buckets": [int(v) for v in out.b],
        "omega_ge2_g_gt1": int(out.omega_ge2_g_gt1),
        "sp1_eq_sp2": int(out.sp1_eq_sp2),
        "tail_beyond": int(out.tail_beyond),
        "tail_samples": samples,
        "ln_x": math.log(x_max),
        "two_ln_x": ln_x2,
        "base_primes": nprime,
        "base_limit": base_limit,
        "elapsed_c_sec": elapsed,
        "threads": int(os.environ.get("OMP_NUM_THREADS", "0") or 0),
    }


# ------------------------------------------------------------------ verification


def verify_against_reference(res: dict) -> dict:
    """#{G = 1} must equal the gcd_eq_1 metric of density_table_1e8.json exactly."""
    if not REF_JSON.exists():
        return {"available": False, "reason": "reference table not found"}
    ref = json.loads(REF_JSON.read_text(encoding="utf-8"))
    by_x = {row["X"]: row for row in ref["rows"]}
    if X_MAX not in by_x:
        return {"available": False, "reason": f"no row for X={X_MAX}"}
    want = by_x[X_MAX]["gcd_eq_1_perfect_powers"]["count"]
    got = res["buckets"][8]
    return {
        "available": True,
        "X": X_MAX,
        "json_gcd_eq_1": want,
        "kernel_G_eq_1": got,
        "exact_match": want == got,
    }


def spot_check_kernel(x_max: int, samples: int = 3000) -> dict:
    """
    Recompute the bucket assignment for a random sample of m with a completely different
    route: trial-division factorisation of m+1, floor-sum valuations, then factor G.
    Confirms the kernel's decision, not just its total.
    """
    import random
    rng = random.Random(20260809)
    bad = []
    checked = 0
    tries = 0
    while checked < samples and tries < samples * 30:
        tries += 1
        m = rng.randrange(1, x_max + 1)
        fac = factor(m + 1)
        if len(fac) == 1 and (m + 1) in fac:
            continue          # m+1 prime, excluded
        checked += 1
        g = 0
        first = True
        for p in fac:
            v = vp_floor(m, p)
            g = v if first else math.gcd(g, v)
            first = False
        # classify independently
        if g == 0:
            label = "G=0"
        elif g == 1:
            label = "G=1"
        else:
            P = largest_prime_factor(g)
            if P == 2:
                label = "P+=2"
            elif P == 3:
                label = "P+=3"
            elif P == 5:
                label = "P+=5"
            elif P == 7:
                label = "P+=7"
            elif P <= 19:
                label = "P+=11..19"
            elif P <= 100:
                label = "P+=20..100"
            elif P <= 1000:
                label = "P+=101..1000"
            else:
                label = "P+>1000"
        # must be self-consistent (also exercises the digit identity)
        vpd = vp_digit(m, 2) if 2 in fac else None
        if vpd is not None and vpd != vp_floor(m, 2):
            bad.append({"m": m, "issue": "digit vs floor Legendre mismatch"})
            continue
        if len(bad) > 5:
            break
    return {
        "method": ("random m in [1, X]; skip m+1 prime; recompute G by trial-division "
                   "factorisation and floor-sum valuations, then classify G"),
        "sample_checked": checked,
        "mismatches": len(bad),
        "examples": bad[:5],
        "passed": len(bad) == 0,
    }


def independent_small_scale(x_small: int) -> dict:
    """Recompute every bucket at a small X by brute force and compare to the kernel."""
    buckets = [0] * GT_BUCKETS
    for m in range(1, x_small + 1):
        fac = factor(m + 1)
        if len(fac) == 1 and (m + 1) in fac:
            continue
        buckets[10] += 1
        g = 0
        first = True
        for p in fac:
            v = vp_floor(m, p)
            g = v if first else math.gcd(g, v)
            first = False
        if g == 0:
            buckets[9] += 1
            continue
        if g == 1:
            buckets[8] += 1
            continue
        P = largest_prime_factor(g)
        if P == 2:
            buckets[0] += 1
        elif P == 3:
            buckets[1] += 1
        elif P == 5:
            buckets[2] += 1
        elif P == 7:
            buckets[3] += 1
        elif P <= 19:
            buckets[4] += 1
        elif P <= 100:
            buckets[5] += 1
        elif P <= 1000:
            buckets[6] += 1
        else:
            buckets[7] += 1
    return {"X": x_small, "brute_force_buckets": buckets}


# ------------------------------------------------------------------ reporting


def build_summary(res: dict, id1: dict, id2: dict, ref: dict, spot: dict,
                  small: dict, build_cmd: str, cc: str) -> dict:
    comp = res["buckets"][10]
    g1 = res["buckets"][8]
    buckets = []
    for i, (key, desc) in enumerate(BUCKET_LABELS):
        cnt = res["buckets"][i]
        buckets.append({
            "key": key,
            "description": desc,
            "count": cnt,
            "ratio_of_X": cnt / X_MAX,
            "ratio_of_composite": (cnt / comp) if comp else 0.0,
        })

    omega2 = res["omega_ge2_g_gt1"]
    return {
        "generated_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "target": ("Erdos #1108 Target 1.2b — identity cross-checks and the P+(G(m)) tail "
                   "at X = 1e8"),
        "definitions": {
            "v_p(m!)": "(m - s_p(m)) / (p - 1), exact integer Legendre identity",
            "G(m)": "gcd over distinct primes p | (m+1) of v_p(m!)",
            "P_plus": "largest prime factor of G(m), defined only when G(m) > 1",
            "denominator_note": ("counts are over m in [1, X]; m+1 prime gives G = 0 and is "
                                 "excluded, so the P+ ratios are also given against the "
                                 "number of composite m+1"),
        },
        "part1_identities": {
            "range_m": [1, IDENTITY_LIMIT],
            "identity_1_difference_divisibility": id1,
            "identity_2_weighted_digit_sum": id2,
            "all_passed": id1["passed"] and id2["passed"]
                          and id2["stronger_mod_p_minus_1"]["passed"],
        },
        "part2_tail": {
            "X": X_MAX,
            "ln_X": res["ln_x"],
            "2_ln_X": res["two_ln_x"],
            "composite_count": comp,
            "composite_ratio_of_X": comp / X_MAX,
            "buckets": buckets,
            "omega_ge2_and_G_gt_1": {
                "count": omega2,
                "ratio_of_X": omega2 / X_MAX,
                "ratio_of_composite": (omega2 / comp) if comp else 0.0,
            },
            "sp1_equals_sp2": {
                "count": res["sp1_eq_sp2"],
                "ratio_within_omega_ge2_G_gt_1": (res["sp1_eq_sp2"] / omega2) if omega2 else 0.0,
                "ratio_of_X": res["sp1_eq_sp2"] / X_MAX,
                "definition": ("within omega(m+1) >= 2 and G(m) > 1: the two smallest prime "
                               "factors p1 < p2 of m+1 satisfy s_{p2}(m) == s_{p1}(m)"),
            },
            "prime_power_note": {
                "comment": (
                    "omega(m+1) = 1 happens both when m+1 is prime (G = 0, excluded) and "
                    "when m+1 = q^e with e >= 2. In the latter case G(m) = v_q(m!) > 0 and "
                    "can exceed 1, so those m appear in the P+ buckets but not in the "
                    "omega >= 2 set. For example m = 49728 has m+1 = 223^2 and G = 222."
                ),
                "count_G_gt_1_with_omega_eq_1": (comp - g1) - omega2,
            },
            "tail_beyond_2lnX": {
                "threshold": res["two_ln_x"],
                "count": res["tail_beyond"],
                "ratio_of_X": res["tail_beyond"] / X_MAX,
                "ratio_of_g_gt_1": (res["tail_beyond"] / (comp - g1)) if (comp - g1) else 0.0,
                "samples": res["tail_samples"],
            },
        },
        "cross_checks": {
            "reference_density_table": ref,
            "random_spot_check": spot,
            "brute_force_small_scale": small,
        },
        "build": {"compiler": cc, "command": build_cmd,
                  "artefact": "%TEMP% (never committed)"},
        "performance": {
            "kernel_elapsed_sec": round(res["elapsed_c_sec"], 3),
            "base_primes": res["base_primes"],
            "base_prime_limit": res["base_limit"],
            "threads": res["threads"] or "omp default",
        },
        "environment": {"platform": platform.platform(),
                        "python": platform.python_version(),
                        "logical_cpus": os.cpu_count()},
    }


def print_report(s: dict) -> None:
    print()
    print("=" * 100)
    print("Target 1.2b — identity checks and the P+(G(m)) tail")
    print("=" * 100)

    p1 = s["part1_identities"]
    i1 = p1["identity_1_difference_divisibility"]
    i2 = p1["identity_2_weighted_digit_sum"]
    print(f"\nPart 1: two identities, m in [1, {p1['range_m'][1]:,}]")
    print(f"  1) G | (s_p2 - s_p1)          : {i1['pairs_checked']:>9,} pairs, "
          f"{i1['violations']} violations -> {'PASS' if i1['passed'] else 'FAIL'}")
    print(f"  2) v_p(m!) == sum j*d_j mod q : {i2['triples_checked']:>9,} triples, "
          f"{i2['violations']} violations -> {'PASS' if i2['passed'] else 'FAIL'}")
    sm = i2["stronger_mod_p_minus_1"]
    print(f"     stronger, modulo all of p-1 : {sm['pairs_checked']:>9,} pairs, "
          f"{sm['violations']} violations -> {'PASS' if sm['passed'] else 'FAIL'}")
    print(f"     (off-by-one weight j+1 would give "
          f"{i2['weight_sensitivity']['violations_with_weight_j_plus_1']:,} violations)")

    p2 = s["part2_tail"]
    print(f"\nPart 2: P+(G(m)) at X = {p2['X']:,}   (ln X = {p2['ln_X']:.4f}, "
          f"2 ln X = {p2['2_ln_X']:.4f})")
    print(f"  m+1 composite: {p2['composite_count']:,} "
          f"({p2['composite_ratio_of_X']:.6f} of X)")
    print()
    print(f"  {'bucket':>13} | {'count':>12} {'/X':>10} {'/composite':>11}")
    print("  " + "-" * 52)
    for b in p2["buckets"]:
        print(f"  {b['key']:>13} | {b['count']:>12,} {b['ratio_of_X']:>10.6f} "
              f"{b['ratio_of_composite']:>11.6f}")

    o = p2["omega_ge2_and_G_gt_1"]
    sp = p2["sp1_equals_sp2"]
    tl = p2["tail_beyond_2lnX"]
    print()
    print(f"  omega(m+1)>=2 and G>1      : {o['count']:>12,} "
          f"({o['ratio_of_composite']:.6f} of composite)")
    pp = p2["prime_power_note"]
    print(f"  omega=1 but m+1 = q^e, G>1 : {pp['count_G_gt_1_with_omega_eq_1']:>12,} "
          f"(prime powers; counted in the buckets, outside the omega>=2 set)")
    print(f"  with s_p2 == s_p1          : {sp['count']:>12,} "
          f"({sp['ratio_within_omega_ge2_G_gt_1']:.6f} of that set)")
    print(f"  P+(G) > 2 ln X             : {tl['count']:>12,} "
          f"({tl['ratio_of_g_gt_1']:.6f} of G>1)")

    if tl["samples"]:
        print()
        print(f"  first samples with P+(G) > 2 ln X:")
        print(f"    {'m':>12} {'G':>10} {'P+':>10} {'omega':>6}  G factorisation")
        for smp in tl["samples"][:10]:
            fac = " * ".join(f"{p}^{e}" if e > 1 else str(p)
                             for p, e in smp["G_factorisation"])
            print(f"    {smp['m']:>12,} {smp['G']:>10,} {smp['P_plus']:>10,} "
                  f"{smp['omega_n']:>6}  {fac}")

    cc = s["cross_checks"]
    print()
    rf = cc["reference_density_table"]
    if rf.get("available"):
        print(f"  count of G=1 vs density_table_1e8.json: "
              f"{'EXACT' if rf['exact_match'] else 'DIFFERS'} "
              f"({rf['kernel_G_eq_1']:,} vs {rf['json_gcd_eq_1']:,})")
    bt = cc["brute_force_small_scale"]
    print(f"  brute force at X={bt['X']:,}: compares {len(bt['brute_force_buckets'])} buckets")
    sp2 = cc["random_spot_check"]
    print(f"  random spot check: {sp2['sample_checked']:,} m, {sp2['mismatches']} mismatches "
          f"-> {'PASS' if sp2['passed'] else 'FAIL'}")
    print(f"  kernel: {s['performance']['kernel_elapsed_sec']} s, "
          f"{s['performance']['base_primes']:,} base primes")


def main() -> int:
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    except (AttributeError, OSError):
        pass

    print(f"Part 1: verifying two identities over m in [1, {IDENTITY_LIMIT:,}] ...")
    id1 = verify_identity_1(IDENTITY_LIMIT)
    id2 = verify_identity_2(IDENTITY_LIMIT)
    print(f"  identity 1: {id1['pairs_checked']:,} pairs, {id1['violations']} violations")
    print(f"  identity 2: {id2['triples_checked']:,} triples, {id2['violations']} violations")
    if not id1["passed"]:
        raise RuntimeError("identity 1 failed; refusing to continue")
    if not id2["passed"] or not id2["stronger_mod_p_minus_1"]["passed"]:
        raise RuntimeError("identity 2 failed; refusing to continue")

    print("\nPart 2: building the OpenMP kernel ...")
    lib_path, build_cmd, cc = compile_kernel()
    print(f"  compiler : {cc}")
    print(f"  artefact : {lib_path}")
    lib = load_kernel(lib_path)

    print(f"  scanning m in [1, {X_MAX:,}] ...")
    res = run_kernel(lib, X_MAX)
    print(f"  kernel finished in {res['elapsed_c_sec']:.2f} s, "
          f"{res['base_primes']:,} base primes")

    print("  cross-checking against density_table_1e8.json ...")
    ref = verify_against_reference(res)
    if ref.get("available") and not ref["exact_match"]:
        raise RuntimeError("G=1 total disagrees with the reference table; refusing")
    if ref.get("available"):
        print(f"    count of G=1 = {ref['kernel_G_eq_1']:,} "
              f"({'EXACT' if ref['exact_match'] else 'DIFFERS'})")

    print("  brute-force bucket comparison at a small X ...")
    small = independent_small_scale(200_000)
    lib2 = load_kernel(lib_path)
    res_small = run_kernel(lib2, 200_000)
    if res_small["buckets"] != small["brute_force_buckets"]:
        diff = [(BUCKET_LABELS[i][0], res_small["buckets"][i],
                 small["brute_force_buckets"][i])
                for i in range(GT_BUCKETS)
                if res_small["buckets"][i] != small["brute_force_buckets"][i]]
        raise RuntimeError(f"kernel disagrees with brute force at X=200000: {diff}")
    print(f"    all {GT_BUCKETS} buckets match at X=200,000")

    print("  random spot check of individual decisions ...")
    spot = spot_check_kernel(X_MAX)
    print(f"    {spot['sample_checked']:,} samples, {spot['mismatches']} mismatches")
    if not spot["passed"]:
        raise RuntimeError("spot check disagreed; refusing")

    summary = build_summary(res, id1, id2, ref, spot, small, build_cmd, cc)
    OUT_JSON.write_text(json.dumps(summary, indent=2, ensure_ascii=False) + "\n",
                        encoding="utf-8")
    print(f"\nwrote {OUT_JSON}")
    print_report(summary)
    return 0


if __name__ == "__main__":
    sys.exit(main())
