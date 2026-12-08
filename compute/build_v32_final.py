#!/usr/bin/env python3
"""
Strict Release Assembler & Integrity Verifier for Erdős #1108 v3.2.1.

Guarantees (even under `python -O`, zero `assert` statements used):
1. Verifies `core_version == 321` across regression, Track 1, Track 2, and every per-N row.
2. Recomputes and verifies expected `num_chunks` for every row of Track 1 and Track 2.
3. Recomputes and verifies exact B_N = floor(S_N^(1/5)) for every Track 2 row.
4. Verifies all 3 DFS tree-conservation equations on every Track 1 subtree and Track 2 row.
5. Verifies continuous coverage [1, t1_end] and [1, t2_end] matching `completed_range`.
6. Verifies per-row hit concatenation strictly equals top-level `all_hits` and `new_hits_ge_16`.
7. Computes real SHA-256 hashes of source, compiled DLL, Python driver, assembler, and all
   raw track JSONs, plus real compiler version output and executed command line.
"""
import argparse
import datetime
import hashlib
import json
import math
import os
import platform
import shutil
import subprocess
import sys
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from hunt_1108_fast import (
    DEFAULT_DLL_PATH,
    EXPECTED_CORE_VERSION,
    MAX_N_TRACK1, MAX_N_TRACK2, is_prime_deterministic,
    assert_tree_conservation,
    exact_kth_root,
    expected_track1_prefix_len,
    expected_track2_prefix_len,
)


def sha256_file(path: Path) -> str:
    if not path.exists():
        raise RuntimeError(f"Cannot hash missing file: {path}")
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def detect_compiler_version(compiler_cmd: str | None = None) -> dict:
    candidates = []
    if compiler_cmd:
        candidates.append(compiler_cmd)
    for env_key in ("CC", "CLANG"):
        if os.environ.get(env_key):
            candidates.append(os.environ[env_key])
    for name in ("clang", "gcc", "cc"):
        found = shutil.which(name)
        if found:
            candidates.append(found)
    # Also check Lean 4 bundled clang on Windows
    home = Path.home()
    for rel in (
        ".elan/toolchains/leanprover--lean4---v4.36.0/bin/clang.exe",
        ".lean4/toolchain/lean-4.36.0-windows/bin/clang.exe",
    ):
        p = home / rel
        if p.exists():
            candidates.append(str(p))

    for cmd in candidates:
        try:
            proc = subprocess.run(
                [cmd, "--version"],
                capture_output=True,
                text=True,
                timeout=10,
                check=False,
            )
            if proc.returncode == 0 and proc.stdout.strip():
                return {
                    "executable": cmd,
                    "version_output": proc.stdout.strip().splitlines(),
                }
        except OSError:
            continue
    return {"executable": None, "version_output": ["<compiler not detected at assembly time>"]}


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def unique_object(pairs):
    obj = {}
    for key, value in pairs:
        _require(key not in obj, f"Duplicate JSON key: {key}")
        obj[key] = value
    return obj


def verify_witnesses(hits, track, end, seen, row_n=None):
    _require(isinstance(hits, list), "Missing hit list")
    for hit in hits:
        _require(isinstance(hit, dict), "Invalid witness")
        subset = hit.get("subset")
        _require(isinstance(subset, list) and subset and
                 all(type(i) is int and 1 <= i <= end for i in subset) and
                 subset == sorted(set(subset)), "Invalid factorial subset")
        _require(row_n is None or subset[-1] == row_n, "Wrong maximum index")
        key = tuple(subset)
        _require(key not in seen, "Duplicate factorial subset")
        seen.add(key)
        value = sum(math.factorial(i) for i in subset)
        _require(hit.get("value") == str(value), "Factorial sum mismatch")
        if track == 1:
            base, exp = hit.get("base"), hit.get("exp")
            _require(type(base) is int and 1 <= base <= value and type(exp) is int and exp >= 2
                     and (base == 1 or exp <= value.bit_length())
                     and base ** exp == value, "Invalid power witness")
        else:
            factors = hit.get("factors")
            _require(isinstance(factors, dict), "Invalid factor map")
            product = 1
            for raw, exp in factors.items():
                _require(raw.isascii() and raw.isdecimal() and len(raw) <= len(str(value)),
                         "Invalid prime factor")
                prime = int(raw)
                _require(str(prime) == raw and 2 <= prime <= value and type(exp) is int
                         and 2 <= exp <= value.bit_length() and is_prime_deterministic(prime),
                         "Invalid prime or exponent")
                product *= prime ** exp
            _require(product == value, "Factor product mismatch")


def assemble_release(
    out_dir: Path,
    output_name: str = "result_1108_release_v321.json",
    expected_t1_end: int | None = None,
    expected_t2_end: int | None = None,
    dll_path: Path | None = None,
    command_line: str | None = None,
    compiler_cmd: str | None = None,
) -> Path:
    out_dir = Path(out_dir).resolve()
    reg_path = out_dir / "result_1108_v321_regression.json"
    t1_path = out_dir / "result_1108_v321_track1.json"
    t2_path = out_dir / "result_1108_v321_track2.json"

    for p in (reg_path, t1_path, t2_path):
        _require(p.exists(), f"Required input artifact missing: {p}")

    reg = json.loads(reg_path.read_text(encoding="utf-8"), object_pairs_hook=unique_object)
    t1 = json.loads(t1_path.read_text(encoding="utf-8"), object_pairs_hook=unique_object)
    t2 = json.loads(t2_path.read_text(encoding="utf-8"), object_pairs_hook=unique_object)

    # 1. Version & regression verification
    _require(reg.get("core_version") == EXPECTED_CORE_VERSION, f"Regression core_version mismatch: {reg.get('core_version')}")
    _require(t1.get("core_version") == EXPECTED_CORE_VERSION, f"Track 1 core_version mismatch: {t1.get('core_version')}")
    _require(t2.get("core_version") == EXPECTED_CORE_VERSION, f"Track 2 core_version mismatch: {t2.get('core_version')}")

    _require(reg.get("regression_passed") is True, "Regression did not pass")
    _require(reg.get("perfect_power_count") == 19, f"Regression perfect_power_count != 19: {reg.get('perfect_power_count')}")
    _require(reg.get("powerful_count") == 26, f"Regression powerful_count != 26: {reg.get('powerful_count')}")
    _require(reg.get("verification_failures") == 0, f"Regression verification_failures != 0")
    _require(reg.get("max_value") == "1401602635449", f"Regression max_value mismatch: {reg.get('max_value')}")

    # 2. Track 1 full row-by-row integrity verification
    t1_rows = t1.get("per_n", [])
    _require(isinstance(t1_rows, list) and len(t1_rows) > 0, "Track 1 per_n is empty")
    t1_end = expected_t1_end if expected_t1_end is not None else len(t1_rows)
    _require(
        [r.get("N") for r in t1_rows] == list(range(1, t1_end + 1)),
        f"Track 1 N range mismatch: got {[r.get('N') for r in t1_rows[:5]]}..{[r.get('N') for r in t1_rows[-3:]]}, expected 1..{t1_end}",
    )
    _require(
        t1.get("completed_range") == [1, t1_end],
        f"Track 1 completed_range mismatch: {t1.get('completed_range')} != [1, {t1_end}]",
    )

    _require(1 <= t1_end <= MAX_N_TRACK1 and t1.get("complete") is True
             and t1.get("stop_reason") == "completed" and t1.get("requested_range") == [1, t1_end],
             "Incomplete Track 1 run")
    seen1 = set()
    verify_witnesses(t1.get("all_hits"), 1, t1_end, set())
    t1_checks = 0
    t1_row_hits = []
    for r in t1_rows:
        N = r["N"]
        _require(r.get("core_version") == EXPECTED_CORE_VERSION, f"Track 1 N={N} core_version mismatch: {r.get('core_version')}")
        exp_chunks = 1 << expected_track1_prefix_len(N)
        _require(r.get("num_chunks") == exp_chunks, f"Track 1 N={N} num_chunks={r.get('num_chunks')} != expected {exp_chunks}")
        for sub_k in ("squares", "cubes", "fifths"):
            s = r.get(sub_k)
            _require(isinstance(s, dict), f"Track 1 N={N} missing {sub_k}")
            assert_tree_conservation(
                f"T1_{sub_k}", N, exp_chunks,
                s["nodes_visited"], s["nodes_pruned"], s["leaves_checked"],
                s["nodes_forced"], s["nodes_branched"],
                leaves_rejected=s["leaves_rejected_in_c"],
                survivors=s["survivors_py"],
            )
            t1_checks += 1
        row_hits = r.get("hits", [])
        _require(isinstance(row_hits, list), f"Track 1 N={N} hits must be list")
        verify_witnesses(row_hits, 1, t1_end, seen1, N)
        t1_row_hits.extend(row_hits)

    _require(t1.get("all_hits") == t1_row_hits, "Track 1 top-level all_hits does not match per-row hits concatenation")
    t1_expected_ge16 = [h for h in t1_row_hits if h["subset"][-1] >= 16]
    _require(t1.get("new_hits_ge_16") == t1_expected_ge16, "Track 1 new_hits_ge_16 mismatch")

    # 3. Track 2 full row-by-row integrity verification (including exact B_N = floor(S_N^(1/5)))
    t2_rows = t2.get("per_n", [])
    _require(isinstance(t2_rows, list) and len(t2_rows) > 0, "Track 2 per_n is empty")
    t2_end = expected_t2_end if expected_t2_end is not None else len(t2_rows)
    _require(
        [r.get("N") for r in t2_rows] == list(range(1, t2_end + 1)),
        f"Track 2 N range mismatch: expected 1..{t2_end}",
    )
    _require(
        t2.get("completed_range") == [1, t2_end],
        f"Track 2 completed_range mismatch: {t2.get('completed_range')} != [1, {t2_end}]",
    )
    _require(t2.get("verification_failures") == 0, f"Track 2 verification_failures != 0: {t2.get('verification_failures')}")

    _require(1 <= t2_end <= MAX_N_TRACK2 and t2.get("complete") is True
             and t2.get("stop_reason") == "completed" and t2.get("requested_range") == [1, t2_end],
             "Incomplete Track 2 run")
    seen2 = set()
    verify_witnesses(t2.get("all_hits"), 2, t2_end, set())
    t2_checks = 0
    t2_row_hits = []
    running_sn = 0
    for r in t2_rows:
        N = r["N"]
        running_sn += math.factorial(N)
        _require(r.get("core_version") == EXPECTED_CORE_VERSION, f"Track 2 N={N} core_version mismatch: {r.get('core_version')}")
        exp_chunks = 1 << expected_track2_prefix_len(N)
        _require(r.get("num_chunks") == exp_chunks, f"Track 2 N={N} num_chunks={r.get('num_chunks')} != expected {exp_chunks}")
        exp_b5 = exact_kth_root(running_sn, 5)
        _require(exp_b5 ** 5 <= running_sn < (exp_b5 + 1) ** 5, f"Internal B5 root error at N={N}")
        _require(r.get("b5_bound") == exp_b5, f"Track 2 N={N} b5_bound={r.get('b5_bound')} != exact {exp_b5}")
        _require(r.get("verification_failures") == 0, f"Track 2 N={N} verification_failures != 0")
        assert_tree_conservation(
            "T2_pw", N, exp_chunks,
            r["nodes_visited"], r["nodes_pruned"], r["leaves_checked"],
            r["nodes_forced"], r["nodes_branched"],
            leaves_rejected=r["leaves_provably_rejected_in_c"],
            survivors=r["survivors_sent_to_python"],
        )
        t2_checks += 1
        row_hits = r.get("hits", [])
        _require(isinstance(row_hits, list), f"Track 2 N={N} hits must be list")
        verify_witnesses(row_hits, 2, t2_end, seen2, N)
        filtered = r.get("expected_python_filtered")
        _require(r.get("unexpected_verification_failures") == 0 and type(filtered) is int
                 and filtered >= 0 and (N >= 30 or filtered == 0)
                 and len(row_hits) + filtered == r["survivors_sent_to_python"], "Invalid Track 2 verification counters")
        t2_row_hits.extend(row_hits)

    _require(t2.get("all_hits") == t2_row_hits, "Track 2 top-level all_hits does not match per-row hits concatenation")
    t2_expected_ge16 = [h for h in t2_row_hits if h["subset"][-1] >= 16]
    _require(t2.get("new_hits_ge_16") == t2_expected_ge16, "Track 2 new_hits_ge_16 mismatch")

    _require(t2.get("unexpected_verification_failures") == 0 and
             t2.get("expected_python_filtered") == sum(r["expected_python_filtered"] for r in t2_rows),
             "Invalid Track 2 aggregate counters")

    # 4. Compute real SHA-256 provenance
    dll_actual = Path(dll_path).resolve() if dll_path is not None else DEFAULT_DLL_PATH.resolve()
    c_src_path = SCRIPT_DIR / "hunt_1108_core.c"
    driver_path = SCRIPT_DIR / "hunt_1108_fast.py"
    assembler_path = Path(__file__).resolve()

    provenance = {
        "generated_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "command_line": command_line or " ".join([sys.executable, *sys.argv]),
        "python_version": sys.version,
        "platform": platform.platform(),
        "compiler": detect_compiler_version(compiler_cmd),
        "sha256": {
            "hunt_1108_core.c": sha256_file(c_src_path),
            dll_actual.name: sha256_file(dll_actual),
            "hunt_1108_fast.py": sha256_file(driver_path),
            "build_v32_final.py": sha256_file(assembler_path),
            reg_path.name: sha256_file(reg_path),
            t1_path.name: sha256_file(t1_path),
            t2_path.name: sha256_file(t2_path),
        },
    }

    final_doc = {
        "problem": 1108,
        "release_version": "v3.2.1",
        "core_version": EXPECTED_CORE_VERSION,
        "single_version_provenance": True,
        "legacy_json_patched": False,
        "provenance": provenance,
        "self_check_summary": {
            "python_optimize_safe": True,
            "track1_rows_verified": len(t1_rows),
            "track1_conservation_checks_passed": t1_checks,
            "track2_rows_verified": len(t2_rows),
            "track2_conservation_checks_passed": t2_checks,
            "total_rows_verified": len(t1_rows) + len(t2_rows),
            "all_rows_single_core_version": EXPECTED_CORE_VERSION,
            "all_num_chunks_verified": True,
            "all_b5_bounds_verified": True,
            "all_hit_lists_cross_verified": True,
            "zero_tree_conservation_violations": True,
            "zero_verification_failures": True,
        },
        "verification_contract": {
            "subset_domain": (
                "All non-empty finite subsets S of {1, 2, ..., N} "
                "(strictly positive factorials; 0! = 1! excluded per Erdős #1108)"
            ),
            "track1_scope": {
                "implemented_range": (
                    "1 <= N <= 60 (unlimited-precision multi-mod C DFS + "
                    "arbitrary-precision Python root verification)"
                ),
                "completed_exhaustive_range": [1, t1_end],
                "exponents_covered": (
                    "All integers k >= 2 (k=2 via 18-prime CRT leaf sieve, "
                    "k=3 via 12-prime CRT leaf sieve, k=5 via 12-prime CRT leaf sieve, "
                    "all odd primes k >= 7 via exact factorial-base inversion)"
                ),
            },
            "track2_scope": {
                "implemented_range": (
                    "1 <= N <= 33 (exact unsigned __int128 arithmetic; sum_{i=1}^{33} i! < 2^128; "
                    "C prime sieve covers B_N = floor(S_N^(1/5)) completely for 1 <= N <= 29)"
                ),
                "completed_exhaustive_range": [1, t2_end],
                "algorithm": (
                    "100% deterministic factorization-free B = floor(S_N^(1/5)) engine: "
                    "strip all primes p <= 5000 (reject on v_p == 1), strip all primes "
                    "5000 < p <= B_N via packed 64-bit product chunks + gcd64 (reject on v_p == 1), "
                    "then remaining cofactor R has all prime factors > B_N so R is powerful IFF "
                    "R is a perfect square or perfect cube (verified by overflow-free isqrt_u128 / icbrt_u128). "
                    "Zero Pollard-rho, zero probabilistic Miller-Rabin."
                ),
            },
            "primality_certification_for_hit_factorization": {
                "tier_1": "p < 2^64: Sinclair (2011) 7-base deterministic MR",
                "tier_2": "p < 3,317,044,064,679,887,385,961,981: Sorenson-Webster (2017) 13-base deterministic MR",
                "tier_3": "p >= 3.317044e24: Pratt/Lucas primality certificate searching the first 10,000 primes",
            },
            "concurrency_and_mask_invariants": {
                "init_all": "C11 atomic_flag spinlock + acquire/release TABLES_READY",
                "per_chunk_mask_ownership": (
                    "Every chunk verifies mask > 0, (mask & 1) == 0, (mask >> N) == 1, "
                    "(mask & prefix_bitmask) == expected_pmask, and zero duplicates"
                ),
                "tree_conservation": (
                    "Every row satisfies nodes_visited == nodes_pruned + leaves_checked + "
                    "nodes_forced + nodes_branched, nodes_visited == num_chunks + nodes_forced + "
                    "2*nodes_branched, and leaves_checked == leaves_rejected + survivors"
                ),
            },
        },
        "regression_N_1_to_19": reg,
        "track1_perfect_powers": {
            "requested_range": t1["requested_range"],
            "complete": True,
            "stop_reason": "completed",
            "completed_range": [1, t1_end],
            "total_subsets_covered": (1 << t1_end) - 1,
            "total_elapsed_sec": t1["total_elapsed_sec"],
            "total_hits": len(t1_row_hits),
            "new_hits_ge_16": t1_expected_ge16,
            "all_hits": t1_row_hits,
            "per_n": t1_rows,
        },
        "track2_powerful": {
            "requested_range": t2["requested_range"],
            "complete": True,
            "stop_reason": "completed",
            "completed_range": [1, t2_end],
            "total_subsets_covered": (1 << t2_end) - 1,
            "total_elapsed_sec": t2["total_elapsed_sec"],
            "unexpected_verification_failures": 0,
            "expected_python_filtered": t2["expected_python_filtered"],
            "verification_failures": 0,
            "total_hits": len(t2_row_hits),
            "new_hits_ge_16": t2_expected_ge16,
            "all_hits": t2_row_hits,
            "per_n": t2_rows,
        },
    }

    out_path = out_dir / output_name
    out_path.write_text(json.dumps(final_doc, indent=2), encoding="utf-8")
    return out_path


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--out-dir", type=Path, default=SCRIPT_DIR)
    parser.add_argument("--output-name", type=str, default="result_1108_release_v321.json")
    parser.add_argument("--expected-t1-end", type=int, default=None)
    parser.add_argument("--expected-t2-end", type=int, default=None)
    parser.add_argument("--dll-path", type=Path, default=DEFAULT_DLL_PATH)
    parser.add_argument("--compiler-cmd", type=str, default=None)
    args = parser.parse_args()

    out_path = assemble_release(
        out_dir=args.out_dir,
        output_name=args.output_name,
        expected_t1_end=args.expected_t1_end,
        expected_t2_end=args.expected_t2_end,
        dll_path=args.dll_path,
        compiler_cmd=args.compiler_cmd,
    )
    print(f"SUCCESS: Verified and wrote {out_path}")


if __name__ == "__main__":
    main()
