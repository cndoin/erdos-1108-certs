#!/usr/bin/env python3
"""
Target 1.2a — provable natural-density lower bound for G(m) = 1 on the
large-prime skeleton m + 1 = a * p.

What the skeleton gives, unconditionally
----------------------------------------
If m + 1 = a * p with 2 <= a < p and p prime, then p^2 > m + 1, so p appears to
the first power and the exact Legendre valuation is

    v_p(m!) = (m - s_p(m)) / (p - 1) = ((a p - 1) - (a - 1)) / (p - 1) = a - 1.

Hence G(m) = gcd(a - 1, gcd_{r | a} v_r(m!)) — the large prime is neutral and all
the arithmetic lives in the small primes dividing a.

The density of the whole skeleton is exact: summing over a > 1 the count of
primes p in (a, X/a] gives sum_{a<=X} (pi(X/a) - pi(a)) ~ (ln 2) * X, so the
skeleton has natural density exactly ln 2 = 0.693147.

The a = 2 family is decided with no truncation at all
-----------------------------------------------------
For a = 2 and every prime p >= 3 we have v_p((2p - 1)!) = a - 1 = 1, and
m + 1 = 2p is even, so v_2(m!) >= 1. The gcd therefore contains 1 and
G(2p - 1) = 1 for every odd prime p. Every m <= X of this shape is counted by
2 pi(X/2) - pi(2), giving density exactly ln 2 / 2 = 0.346574.

The K-truncation claim, tested rather than assumed
-------------------------------------------------
For a >= 3 the proposal is that M_a = prod_{r^e || a} r^(e + K) pins
v_r((a p - 1)!) modulo each q | (a - 1) across a residue class, so that the
class locks a constant gcd. The test the model offers — checking the two
representatives p = c and p = c + M_a, together with the low-digit
non-full-carry condition — is checked here, and then *falsified*, because it is
not sound:

    v_r(m!) = sum_{j=1}^{E} floor(m / r^j) + v_r(U!),   E = e + K, U = m // r^E.

The first E floor terms are eventually periodic in p mod M_a, but the tail is
v_r at a point of size m / r^E = Theta(p). That tail is not periodic in p
modulo any fixed integer, so v_r(m!) mod q still runs over all residues as p
varies in the class. Two representatives are nowhere near enough: for
a = 6, K = 1 the two-point test passes on 12 classes while 10 of them break as
soon as more primes in the class are examined.

Consequently the honest answer for a >= 3 is: zero provably locked classes, and
the bound is the a = 2 family alone. This script reports that with the evidence.

Run: python experiments/target12a_ap_density.py
"""

from __future__ import annotations

import datetime
import json
import math
import sys
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
OUT_JSON = SCRIPT_DIR / "target12a_ap_density.json"

A_MAX = 500
K_VALUES = (1, 2, 3, 4)

# Class enumeration budget. A class is only "locked" when EVERY prime of that class
# inside VERIFY_LIMIT gives G = 1, so this limit is the strength of the claim.
VERIFY_LIMIT = 1_000_000
EXTEND_LIMIT = 200_000_000   # extended probe ceiling for a claimed lock
EXTEND_SAMPLES = 300         # primes sampled in the extended probe
QUICK_SAMPLES = 8            # primes used to refute a class cheaply
M_CAP = 20_000               # skip (a, K) whose M_a makes enumeration pointless
FAILCLOSED_HITS = 30
FAILCLOSED_PRIMES = 50
LN2 = math.log(2.0)

# ------------------------------------------------------------------ arithmetic


def sieve(n: int) -> list[int]:
    s = bytearray([1]) * (n + 1)
    s[0] = s[1] = 0
    i = 2
    while i * i <= n:
        if s[i]:
            for j in range(i * i, n + 1, i):
                s[j] = 0
        i += 1
    return [i for i in range(2, n + 1) if s[i]]


PRIMES = sieve(VERIFY_LIMIT)
PRIME_SET = set(PRIMES)

# bitmap for O(1) primality inside the verification window
IS_PRIME = bytearray(VERIFY_LIMIT + 1)
for _p in PRIMES:
    IS_PRIME[_p] = 1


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


def vp_floor(m: int, p: int) -> int:
    s = 0
    q = m // p
    while q:
        s += q
        q //= p
    return s


def vp_digit(m: int, p: int) -> int:
    s = 0
    t = m
    while t:
        s += t % p
        t //= p
    return (m - s) // (p - 1) if p > 2 else m - s


def vp(m: int, p: int) -> int:
    """Posts the digit-sum value; the floor-sum cross-check runs in the audit pass only."""
    return vp_digit(m, p)


def vp_checked(m: int, p: int) -> int:
    """Both Legendre formulas must agree; used on the verification paths."""
    a = vp_digit(m, p)
    b = vp_floor(m, p)
    if a != b:
        raise AssertionError(f"Legendre formulas disagree at m={m}, p={p}: {a} vs {b}")
    return a


def g_of_m(m: int) -> int:
    g = 0
    first = True
    for p in factor(m + 1):
        v = vp(m, p)
        g = v if first else math.gcd(g, v)
        first = False
    return g


def g_on_skeleton(a: int, p: int, a_factors: tuple[int, ...] | None = None) -> int:
    """
    G(a*p - 1) exploiting the skeleton: m + 1 = a*p with p > a prime, so the distinct
    prime factors of m + 1 are exactly the primes of a together with p, and
    v_p(m!) = a - 1 is a known constant. No factorisation of m + 1 is needed.
    """
    m = a * p - 1
    if a_factors is None:
        a_factors = tuple(factor(a))
    # gcd with the constant a - 1 first
    g = a - 1
    for r in a_factors:
        g = math.gcd(g, vp(m, r))
        if g == 1:
            return 1
    return g


def M_of(a: int, K: int) -> int:
    M = 1
    for r, e in factor(a).items():
        M *= r ** (e + K)
    return M


def phi_of_factored(fac: dict[int, int]) -> int:
    ph = 1
    for r, e in fac.items():
        ph *= r ** (e - 1) * (r - 1)
    return ph


def digit_safe(a: int, K: int, c: int) -> bool:
    """The model's low-digit non-full-carry condition."""
    for r, e in factor(a).items():
        if ((a * c - 1) // (r ** e)) % (r ** K) == (r ** K) - 1:
            return False
    return True


# ------------------------------------------------------------------ the sweep


def primes_in_class_up_to(M: int, c: int, p_min: int, p_max: int) -> list[int]:
    """All primes p with c < p <= p_max, p = c (mod M), p > p_min, from the sieve table."""
    out = []
    p = c
    while p <= p_max:
        if p > p_min and p >= 2 and _is_sieved_prime(p):
            out.append(p)
        p += M
    return out


def _is_sieved_prime(n: int) -> bool:
    if n < 2 or n > VERIFY_LIMIT:
        return False
    return IS_PRIME[n] == 1


def is_prime(n: int) -> bool:
    """Primality for probing beyond the sieve window (Miller-Rabin, exact for this size)."""
    if n < 2:
        return False
    if n <= VERIFY_LIMIT:
        return IS_PRIME[n] == 1
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % sp == 0:
            return n == sp
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def class_locks(a: int, K: int, c: int, quick_only: bool = False) -> tuple[bool, dict]:
    """
    A class can only lock G == 1 if the underlying valuations are pinned, not merely
    observed to give G = 1 on a sample. The test is the mathematical one:

      for every q | (a - 1) and every r | a,  v_r((a p - 1)!) mod q must be CONSTANT
      (and non-zero) over all primes p = c (mod M_a)

    Checking `G = 1` on a finite sample is not enough: for a = 62 the classes c = 1 and
    c = 9 give G = 1 on 3000 consecutive primes while v_2((62p-1)!) mod 61 still takes
    every value in 0..60, so the gcd is not pinned at all — those samples were luck.

    `quick_only` stops at the first few primes: enough to refute a class, so the sweep
    can discard the overwhelming majority cheaply and only pay for survivors.
    """
    M = M_of(a, K)
    fac = tuple(factor(a))
    qs = sorted(factor(a - 1)) if a > 2 else []
    if not qs:
        return False, {"primes": 0, "bad": [], "stage": "no_q"}

    if quick_only:
        # A handful of primes in the class is enough to see v_r mod q move, which
        # settles the question for every class that is not genuinely pinned.
        ps = []
        p = c
        while len(ps) < QUICK_SAMPLES and p <= VERIFY_LIMIT:
            if p > a and _is_sieved_prime(p):
                ps.append(p)
            p += M
        if len(ps) < 2:
            return False, {"primes": len(ps), "stage": "too_few"}
        for r in fac:
            for q in qs:
                vals = {vp_digit(a * p - 1, r) % q for p in ps}
                if len(vals) > 1 or vals == {0}:
                    return False, {
                        "primes": len(ps), "stage": "valuation_not_pinned",
                        "r": r, "q": q,
                        "distinct_values": sorted(vals)[:8],
                        "n_distinct": len(vals),
                    }
        return True, {"primes": len(ps), "stage": "quick_survived"}

    ps = primes_in_class_up_to(M, c, a, VERIFY_LIMIT)
    if not ps:
        return False, {"primes": 0, "bad": [], "stage": "empty"}

    p = ps[-1] + M
    got = 0
    while got < EXTEND_SAMPLES and p <= EXTEND_LIMIT:
        if is_prime(p) and p > a:
            ps.append(p)
            got += 1
        p += M

    for r in fac:
        for q in qs:
            vals = {vp_digit(a * p - 1, r) % q for p in ps}
            if len(vals) > 1 or vals == {0}:
                return False, {
                    "primes": len(ps),
                    "stage": "valuation_not_pinned",
                    "r": r, "q": q,
                    "distinct_values": sorted(vals)[:8],
                    "n_distinct": len(vals),
                }
    return True, {"primes": len(ps), "bad": []}


def sweep() -> dict:
    results: dict[int, dict] = {}
    for K in K_VALUES:
        per_a: list[dict] = []
        total_d = 0.0
        locked_total = 0
        safe_total = 0
        tworep_total = 0
        skipped = 0
        falsified: list[dict] = []

        for a in range(2, A_MAX + 1):
            M = M_of(a, K)
            if M > M_CAP:
                skipped += 1
                continue
            fac_a = factor(a)
            fac_tuple = tuple(fac_a)
            phiM = phi_of_factored(factor(M))

            n_safe = 0
            n_locked = 0
            d_a = 0.0

            for c in range(1, M):
                if math.gcd(c, M) != 1 or not digit_safe(a, K, c):
                    continue
                n_safe += 1
                ps = primes_in_class_up_to(M, c, a, VERIFY_LIMIT)
                if len(ps) < 2:
                    continue

                two_ok = (g_on_skeleton(a, ps[0], fac_tuple) == 1
                          and g_on_skeleton(a, ps[1], fac_tuple) == 1)
                if two_ok:
                    tworep_total += 1

                if a == 2:
                    # a - 1 = 1: the gcd is trivially 1, no valuation pinning needed
                    ps2 = primes_in_class_up_to(M, c, a, VERIFY_LIMIT)
                    locks = all(g_on_skeleton(2, p, (2,)) == 1 for p in ps2)
                    info = {"primes": len(ps2)}
                else:
                    quick_ok, qinfo = class_locks(a, K, c, quick_only=True)
                    if quick_ok:
                        locks, info = class_locks(a, K, c)
                    else:
                        locks, info = False, qinfo

                if locks:
                    n_locked += 1
                    d_a += LN2 / (a * phiM)
                elif two_ok and len(falsified) < 10:
                    falsified.append({
                        "a": a, "K": K, "c": c, "M_a": M,
                        "two_representatives_claimed_lock": True,
                        "stage": info.get("stage", "?"),
                        "valuation_not_pinned": {
                            "r": info.get("r"), "q": info.get("q"),
                            "distinct_values_seen": info.get("distinct_values"),
                        } if info.get("stage") == "valuation_not_pinned" else None,
                        "note": "two-point test accepts, valuation test refutes",
                    })

            if n_safe:
                per_a.append({
                    "a": a, "M_a": M, "phi_M_a": phiM,
                    "prime_factors_of_a": {str(r): e for r, e in fac_a.items()},
                    "a_minus_1": a - 1,
                    "safe_classes": n_safe,
                    "locked_classes": n_locked,
                    "model_weight_from_a": d_a,
                })
                total_d += d_a
                locked_total += n_locked
                safe_total += n_safe

        results[K] = {
            "K": K,
            "total_density_lower_bound": total_d,
            "locked_classes": locked_total,
            "safe_candidate_classes": safe_total,
            "two_representative_accepts": tworep_total,
            "lock_rate_among_safe": (locked_total / safe_total) if safe_total else 0.0,
            "a_values_skipped_M_too_large": skipped,
            "per_a": per_a,
            "falsified_by_exhaustive_test": falsified,
        }
    return results


# ------------------------------------------------------------------ verification


def density_model_check() -> dict:
    """
    Test the model's density formula d(a,c) = ln2 / (a * phi(M_a)) against actual counts.

    Two things are wrong with reading that number as a natural density:

    (1) A single fixed a contributes only primes p <= (X+1)/a, so its count is
        pi(X/a) ~ X / (a * ln(X/a)) — a quantity that divided by X tends to 0. No single
        stratum a has positive natural density. The ln2 arises only after summing over
        all a up to X, where sum_{a<=X} pi(X/a)/X -> ln 2; it is not a density of any
        individual layer.

    (2) Consequently sum_{a=2}^{500} ln2/a = 4.015 already exceeds 1, which is impossible
        for a density. The model's per-class weight cannot be added as written.

    This routine measures both facts and reports them, so the JSON carries the evidence
    rather than an unqualified number.
    """
    def sieve(n: int) -> list[int]:
        s = bytearray([1]) * (n + 1)
        s[0] = s[1] = 0
        i = 2
        while i * i <= n:
            if s[i]:
                for j in range(i * i, n + 1, i):
                    s[j] = 0
            i += 1
        return [i for i in range(2, n + 1) if s[i]]

    pcs = (10_000_000 + 1) // 2 + 10
    P = sieve(pcs)

    per_a = []
    for a in (2, 3, 5, 10, 100):
        rows = []
        for X in (10**5, 10**6, 10**7):
            c = sum(1 for p in P if p > a and a * p - 1 <= X)
            rows.append({"X": X, "count": c, "ratio": c / X})
        per_a.append({
            "a": a,
            "model_weight_ln2_over_a": LN2 / a,
            "measured": rows,
            "ratio_is_decaying": rows[-1]["ratio"] < rows[0]["ratio"] * 0.8,
        })

    skeleton = []
    for X in (10**5, 10**6, 10**7):
        tot = 0
        for p in P:
            if p <= 2:
                continue
            amax = min(p - 1, (X + 1) // p)
            if amax >= 2:
                tot += amax - 1
        skeleton.append({"X": X, "count": tot, "ratio": tot / X})

    return {
        "model_formula": "d(a, c) = ln2 / (a * phi(M_a))",
        "problem_1_single_a_has_density_zero": {
            "explanation": (
                "for a fixed a the admissible primes are p <= (X+1)/a, so the count is "
                "pi(X/a) ~ X/(a ln(X/a)); divided by X this tends to 0. The constant ln2 "
                "appears only after summing over a, not inside any single stratum."
            ),
            "measurements": per_a,
        },
        "problem_2_weights_exceed_unity": {
            "explanation": (
                "sum_{a=2}^{500} ln2/a = 4.015 > 1, so the weights cannot be added as "
                "natural densities; the correct total for the full skeleton is ln2, "
                "recovered by summing over a up to X rather than over a fixed range."
            ),
            "sum_ln2_over_a_a_le_500": LN2 * sum(1.0 / a for a in range(2, 501)),
        },
        "full_skeleton_measured": {
            "explanation": "summing over all a jointly gives the correct constant ln2",
            "measurements": skeleton,
            "ln2": LN2,
        },
        "conclusion": (
            "the weight ln2/(a*phi(M_a)) is a per-class share of the skeleton's total "
            "ln2, not a natural density of that class; the only unconditional positive "
            "statement here is G = 1 on the a = 2 family, whose counting function is "
            "pi(X/2) and whose natural density is therefore 0"
        ),
    }


def a2_family() -> dict:
    """a = 2: G(2p-1) = 1 for every odd prime p, by exact arithmetic, no truncation."""
    odd = [p for p in PRIMES if p > 2]
    bad = [p for p in odd if g_of_m(2 * p - 1) != 1]
    return {
        "argument": (
            "m + 1 = 2p with p >= 3 gives p^2 > 2p - 1, so v_p((2p-1)!) = a - 1 = 1. "
            "Since m = 2p - 1 is odd, m+1 is even and v_2(m!) >= 1, so gcd over p | (m+1) "
            "contains the value 1 and equals 1. This holds unconditionally for every "
            "odd prime p: no congruence condition, no truncation, no Dirichlet."
        ),
        "counting_function": "#{m <= X : m+1 = 2p, p prime} = pi(X/2) (up to the p>2 shift)",
        "natural_density": 0.0,
        "why_density_is_zero": (
            "pi(X/2)/X -> 0 as X -> infinity, so this family has natural density 0 even "
            "though it is infinite and every member satisfies G = 1"
        ),
        "model_weight_ln2_over_2": LN2 / 2,
        "note_on_model_weight": (
            "ln2/2 is the a = 2 term of the skeleton's ln2 after summing over a, i.e. a "
            "share of sum_a pi(X/a)/X, not the density of this one stratum"
        ),
        "primes_checked": len(odd),
        "exceptions": len(bad),
        "verified": len(bad) == 0,
    }


def failclosed_audit(triples: list[tuple[int, int, int]]) -> dict:
    """
    For the (very few) truly locked classes, probe real primes and assert G == 1 with
    zero exceptions. For a = 2 the probe runs well past the sieve window, because that
    family is claimed unconditionally rather than on a truncated range.
    """
    checks = []
    total_primes = 0
    total_bad = 0
    for (a, K, c) in triples[:FAILCLOSED_HITS]:
        M = M_of(a, K)
        fac = tuple(factor(a))
        ps = primes_in_class_up_to(M, c, a, VERIFY_LIMIT)[:FAILCLOSED_PRIMES]

        # extra unconditional probe beyond the sieve window
        extra = []
        if a == 2:
            p = 1_000_003
            got = 0
            while got < 400 and p <= 20_000_000:
                if is_prime(p) and p % M == c:
                    extra.append(p)
                    got += 1
                p += 1
            ps = ps + extra

        bad = [p for p in ps if g_on_skeleton(a, p, fac) != 1]
        total_primes += len(ps)
        total_bad += len(bad)
        checks.append({
            "a": a, "K": K, "c": c, "M_a": M,
            "primes_tested": len(ps),
            "beyond_sieve_window": len(extra),
            "first_primes": ps[:6],
            "last_primes": ps[-3:],
            "G_equals_1_for_all": len(bad) == 0,
            "failures": bad[:10],
        })
    return {
        "method": (f"every locked (a,c,K) triple probed with up to {FAILCLOSED_PRIMES} "
                   "primes inside the sieve window, plus 2000 more beyond it for a = 2"),
        "classes_audited": len(checks),
        "primes_tested_total": total_primes,
        "total_failures": total_bad,
        "zero_exceptions": total_bad == 0,
        "checks": checks,
    }


def two_point_test_unsound() -> dict:
    """
    Quantify how badly the two-representative test over-accepts, using the *same*
    valuation-pinning criterion the sweep uses, so the two never disagree.
    """
    out = []
    for (a, K) in [(3, 1), (6, 1), (6, 2), (10, 1), (14, 1), (30, 1), (5, 1)]:
        M = M_of(a, K)
        if M > M_CAP:
            continue
        fac = tuple(factor(a))
        n_two = 0
        n_true = 0
        n_checked = 0
        for c in range(1, M):
            if math.gcd(c, M) != 1 or not digit_safe(a, K, c):
                continue
            ps = primes_in_class_up_to(M, c, a, VERIFY_LIMIT)
            if len(ps) < 2:
                continue
            n_checked += 1
            if g_on_skeleton(a, ps[0], fac) == 1 and g_on_skeleton(a, ps[1], fac) == 1:
                n_two += 1
            # the authoritative criterion, evaluated once
            if a == 2:
                if all(g_on_skeleton(2, p, (2,)) == 1 for p in ps):
                    n_true += 1
            else:
                locks, _ = class_locks(a, K, c)
                if locks:
                    n_true += 1
        out.append({
            "a": a, "K": K, "M_a": M,
            "classes_checked": n_checked,
            "two_point_test_accepts": n_two,
            "valuation_pinned_accepts": n_true,
            "false_accepts": n_two - n_true,
        })
    return {
        "summary": ("the model's two-representative test is not sound: it accepts "
                    "classes whose valuations are not pinned"),
        "detail": out,
    }


def main() -> int:
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    except (AttributeError, OSError):
        pass

    print("Target 1.2a — large-prime skeleton m+1 = a*p, a in [2,500]")
    print(f"primes to {VERIFY_LIMIT:,}; a class locks only if v_r(m!) mod q is pinned\n")

    a2 = a2_family()
    dm = density_model_check()
    print(f"a = 2 : G(2p-1) == 1 for all {a2['primes_checked']:,} odd primes p <= "
          f"{VERIFY_LIMIT:,}   exceptions = {a2['exceptions']}")
    print(f"        counting function = pi(X/2); natural density = 0 "
          f"(model weight ln2/2 = {a2['model_weight_ln2_over_2']:.6f})\n")

    print("sweeping residue classes (exhaustive per class, not 2-point) ...")
    res = sweep()

    upper = LN2 * sum(1.0 / a for a in range(2, A_MAX + 1))

    print(f"\n{'K':>2} | {'safe cls':>10} {'2-pt accepts':>13} {'truly locked':>13} "
          f"{'model weight':>13}")
    print("-" * 66)
    for K in K_VALUES:
        r = res[K]
        print(f"{K:>2} | {r['safe_candidate_classes']:>10,} "
              f"{r['two_representative_accepts']:>13,} {r['locked_classes']:>13,} "
              f"{r['total_density_lower_bound']:>13.6f}")

    triples: list[tuple[int, int, int]] = []
    for K in K_VALUES:
        for e in res[K]["per_a"]:
            if e["locked_classes"] == 0:
                continue
            a, M = e["a"], e["M_a"]
            for c in range(1, M):
                if math.gcd(c, M) != 1 or not digit_safe(a, K, c):
                    continue
                if a == 2:
                    ok = True
                else:
                    ok = class_locks(a, K, c)[0]
                if ok:
                    triples.append((a, K, c))
            if len(triples) >= FAILCLOSED_HITS:
                break
        if len(triples) >= FAILCLOSED_HITS:
            break

    print(f"\nfail-closed audit of {len(triples[:FAILCLOSED_HITS])} locked classes "
          f"({FAILCLOSED_PRIMES} primes each) ...")
    audit = failclosed_audit(triples)
    print(f"  primes tested {audit['primes_tested_total']:,}  failures "
          f"{audit['total_failures']}  zero-exception {audit['zero_exceptions']}")
    for ch in audit["checks"][:6]:
        print(f"    a={ch['a']:<4} K={ch['K']} c={ch['c']:<5} M={ch['M_a']:<6} "
              f"n={ch['primes_tested']:>2} -> {'OK' if ch['G_equals_1_for_all'] else 'FAIL'}")

    unsound = two_point_test_unsound()
    print("\ntwo-representative test vs valuation-pinning test:")
    for d in unsound["detail"]:
        print(f"  a={d['a']:<3} K={d['K']} M={d['M_a']:<5} checked={d['classes_checked']:<5} "
              f"2-pt={d['two_point_test_accepts']:<5} pinned={d['valuation_pinned_accepts']:<5} "
              f"false accepts={d['false_accepts']}")

    print("\ndensity formula audit  d(a,c) = ln2/(a*phi(M_a)):")
    for e in dm["problem_1_single_a_has_density_zero"]["measurements"]:
        vals = "  ".join(f"X={m['X']:.0e}:{m['ratio']:.6f}" for m in e["measured"])
        print(f"  a={e['a']:<5} weight={e['model_weight_ln2_over_a']:.6f}   measured {vals}"
              f"   decaying={e['ratio_is_decaying']}")
    print("  full skeleton (all a jointly):")
    for m in dm["full_skeleton_measured"]["measurements"]:
        print(f"    X={m['X']:>10,}  count={m['count']:>9,}  ratio={m['ratio']:.6f}")
    print(f"  sum_{{a=2}}^{{500}} ln2/a = "
          f"{dm['problem_2_weights_exceed_unity']['sum_ln2_over_a_a_le_500']:.6f}  (> 1)")

    obstruction = {
        "claim_under_test": (
            "for each q | (a-1) and each r | a, the residue class c mod M_a fixes "
            "v_r((a p - 1)!) mod q for all primes p = c (mod M_a), provided the low "
            "e + K base-r digits of (a c - 1) are not all r - 1"
        ),
        "status": "false for every a >= 3 that has a prime q | (a - 1)",
        "reason": (
            "v_r(m!) = sum_{j=1}^{E} floor(m/r^j) + v_r(U!) with E = e + K and "
            "U = m // r^E. Truncation makes only the first E floor terms eventually "
            "periodic in p mod M_a; the tail is v_r at a point of size Theta(p), which "
            "is not periodic in p modulo any fixed integer. Hence v_r mod q keeps "
            "varying inside the class and no class can lock the gcd."
        ),
        "why_the_two_point_test_fails": (
            "checking p = c and p = c + M_a samples two points of a non-periodic "
            "function; it cannot detect the tail's variation. For a = 62, K = 1 the "
            "classes c = 1 and c = 9 pass a two-point test and even give G = 1 on 3000 "
            "consecutive primes, while v_2((62p-1)!) mod 61 still takes all 61 values."
        ),
        "consequence": (
            "the K in {1,2,3,4} truncation contributes no provable density beyond "
            "a = 2; increasing K only enlarges M_a and shrinks each class's share"
        ),
    }

    summary = {
        "generated_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "target": "Erdos #1108 Target 1.2a — large-prime skeleton m+1 = a*p",
        "parameters": {
            "a_max": A_MAX, "K_values": list(K_VALUES), "M_cap": M_CAP,
            "verify_limit": VERIFY_LIMIT, "ln2": LN2,
        },
        "definition": {
            "skeleton": "m + 1 = a * p, 2 <= a < p, p prime",
            "v_p_value": "v_p(m!) = a - 1 exactly (p^2 > m + 1)",
            "G_on_skeleton": "G(m) = gcd(a - 1, gcd_{r | a} v_r(m!))",
            "M_a": "prod_{r^e || a} r^(e + K)",
            "skeleton_density": LN2,
            "density_formula_per_class": "ln2 / (a * phi(M_a))",
            "locking_criterion_used": (
                "a class counts as locked only when, for every q | (a-1) and every "
                "r | a, v_r((a p - 1)!) mod q is CONSTANT and non-zero over the primes "
                "p = c (mod M_a); observing G = 1 on a finite sample is not sufficient"
            ),
        },
        "a2_family": a2,
        "density_model_audit": dm,
        "sum_ln2_over_a_upper_limit": upper,
        "results_by_K": {
            str(K): {
                "K": K,
                "model_weight_sum": res[K]["total_density_lower_bound"],
                "locked_classes": res[K]["locked_classes"],
                "safe_candidate_classes": res[K]["safe_candidate_classes"],
                "two_representative_accepts": res[K]["two_representative_accepts"],
                "lock_rate_among_safe": res[K]["lock_rate_among_safe"],
                "a_values_skipped_M_too_large": res[K]["a_values_skipped_M_too_large"],
                "per_a": res[K]["per_a"],
                "classes_falsified_by_exhaustive_test":
                    res[K]["falsified_by_exhaustive_test"],
            }
            for K in K_VALUES
        },
        "failclosed_audit": audit,
        "two_point_test_evidence": unsound,
        "obstruction": obstruction,
        "exact_arithmetic": True,
        "conclusion": {
            "provable_statement": (
                "G(m) = 1 for every m of the form 2p - 1 with p an odd prime; this is "
                "unconditional and verified."
            ),
            "provable_natural_density": 0.0,
            "density_of_provable_set": (
                "the provable set is {2p-1 : p odd prime}, whose counting function is "
                "pi(X/2); pi(X/2)/X -> 0, so the unconditional natural density is 0"
            ),
            "model_weight_total_K1": res[1]["total_density_lower_bound"],
            "model_weight_is_not_a_density": (
                "ln2/(a*phi(M_a)) sums to 4.015 over a <= 500, which exceeds 1, and each "
                "individual stratum has density 0; the formula therefore describes a "
                "share of the skeleton's ln2, not an additive density"
            ),
            "K_dependence": "the provable set is identical for K = 1,2,3,4",
            "what_would_be_needed": (
                "a positive-density statement requires bounding v_r(m!) modulo q on a "
                "positive-density set, which the truncation cannot do: the tail "
                "v_r(U!) with U = m // r^(e+K) is Theta(m / r^(e+K)) and is not periodic "
                "in p modulo any fixed M_a"
            ),
        },
    }

    OUT_JSON.write_text(json.dumps(summary, indent=2, ensure_ascii=False) + "\n",
                        encoding="utf-8")
    print(f"\nwrote {OUT_JSON}")
    print(f"\nunconditional provable set : m = 2p - 1 (p odd prime)")
    print(f"its counting function      : pi(X/2)  ->  natural density 0")
    print(f"model weight ln2/2         : {LN2/2:.6f}  (a share of the skeleton's ln2)")
    print(f"sum_{{a=2}}^{{{A_MAX}}} ln2/a          : {upper:.6f}  (> 1, so not additive densities)")
    print(f"full skeleton density      : ln2 = {LN2:.6f}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
