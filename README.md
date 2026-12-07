# Erdős Problem #1108: Lean 4 certificates and exact search

This repository contains partial results on [Erdős Problem #1108](https://www.erdosproblems.com/1108). It studies sums over nonempty finite sets of distinct **positive** factorial indices. Thus the summands are drawn from $1!,2!,\ldots$, with $0!$ excluded. The positive-index convention agrees with [Brindza and Erdős (1991)](https://doi.org/10.1017/S1446788700033255) and the [DeepMind formalization](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1108.lean). The nonempty condition applies to the finite search and classifications here.

The results are infinite-family exclusions, complete Lean classifications at specified finite bounds, and deterministic computations at larger finite bounds. Both global finiteness questions remain open.

The [inherited module overview](lean/Erdos1108Certs.lean#L22-L34) groups the case
$m=q-1$ with the exclusion families. For that case the lemma establishes zero valuation at $q$
for $(q-1)!$, and sums with that minimum have the same valuation. The two proved exclusion
families are listed below. The `locked_range_iff_family` equivalence concerns valuation one
under the locking condition. References to conjecture templates in source comments point to
the research workspace.

| Result | Scope | Outcome |
| --- | --- | --- |
| Lean, infinite-family exclusions | Minimum index $2p-1$ for prime $p$ | No powerful sums or perfect powers of exponent at least two |
| Lean, infinite-family exclusion for squares | Minimum index $2tp-1$ for prime $p$, $t\ge 1$, $2t<p$ | No square sums |
| Lean, complete classifications | All nonempty subsets of $\{1,\ldots,N\}$ | 20, 23 and 24 powerful subsets at $N=8,10,12$ respectively, and 15 square subsets at $N=15$ |
| v3.2.1, perfect powers of any exponent at least two | Maximum index $N\le45$ | 19 hits, all with $N\le15$ |
| v3.2.1, powerful numbers | Maximum index $N\le26$ | 26 hits, all with $N\le15$ |

The $N=15$ square classification includes $1183893^2=1401602635449$, from the index set
$\{1,2,3,7,8,9,10,11,12,13,14,15\}$. The larger computational bounds are recorded in the C/Python release artifacts.

## Lean 4

Install [Elan](https://github.com/leanprover/elan). The toolchain is Lean v4.36.0. Lake obtains Mathlib from its official GitHub repository at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The checked-in manifest also locks the transitive dependencies.

From the repository root:

```sh
cd lean
lake exe cache get
lake build Erdos1108Core
```

`Erdos1108Core` is also the default `lake build` target. It includes the definitions, infinite-family exclusions and complete $N=8$ classification. On the Windows acceptance host, the first core build took 242 s after
Mathlib cache extraction, and a subsequent default build took 5.6 s. Cache retrieval
adds to initial setup time.

Build the heavy modules in separate Lake invocations before building the full entry point:

```sh
lake build Erdos1108Certs.SquareClosure15Full
lake build Erdos1108Certs.PowerfulClosure12
lake build Erdos1108Certs
lake env lean AuditCheck.lean
```

The full entry point includes all 17 certificate modules. `AuditCheck.lean` reports types and transitive axioms for seven declarations. The expected reports contain `propext`, `Classical.choice` and `Quot.sound`.

[PowerfulReduction.lean](lean/Erdos1108Certs/PowerfulReduction.lean) proves the remainder criterion used by Track 2. If $R>0$ and $R<p^5$ for every prime divisor $p$ of $R$, then $R$ is powerful exactly when it is a square or a cube. A remainder $R\le S$ after stripping all prime factors at most $\lfloor S^{1/5}\rfloor$ satisfies this fifth-power condition.

The following measurements are from separate Windows compilations of the two heavyweight source modules with dependency artifacts already present.

| Module | Wall time | Peak working set | Peak committed memory |
| --- | ---: | ---: | ---: |
| `SquareClosure15Full` | 335 s | 19.7 GiB | 65.0 GiB |
| `PowerfulClosure12` | 737 s | 21.1 GiB | 29.6 GiB |

Reserve physical memory and page-file or swap space, especially for the square certificate. Commit and resident memory are different measurements. The measured Windows host had about 32 GiB of RAM and an enabled page file. Build the two heavyweight targets sequentially on machines with similar resources.
The corresponding Lake targets in the fresh release tree took 352 s and 1,014 s,
respectively, including Lake artifact generation and any local dependencies.

## Reproduce the computation

Use 64-bit Python 3.10 or newer with SymPy and a C11 compiler that supports `unsigned __int128`. The published run used Windows, Python 3.14.5 and Clang. The examples write the new binary and results under the ignored `repro/` directory.

### Windows PowerShell

The following uses the compiler and import libraries supplied with the Lean v4.36.0 Windows toolchain. Run it from the repository root after setting up Lean.

```powershell
cd compute
python -m pip install sympy==1.14.0
New-Item -ItemType Directory -Force repro | Out-Null
$toolchain = (elan run leanprover/lean4:v4.36.0 lean --print-prefix).Trim()
$clang = Join-Path $toolchain 'bin/clang.exe'
$dll = Join-Path (Resolve-Path repro).Path 'hunt_1108_core.dll'
& $clang -std=c11 -O3 -march=native -shared --sysroot "$toolchain" -isystem "$toolchain/include/clang" -B "$toolchain/lib" -L "$toolchain/lib" -o $dll hunt_1108_core.c
if ($LASTEXITCODE -ne 0) { throw 'C compilation failed' }
$env:PYTHONIOENCODING = 'utf-8'
python -X utf8 test_hunt_1108.py --dll-path $dll
if ($LASTEXITCODE -ne 0) { throw 'Regression failed' }
python -X utf8 hunt_1108_fast.py --mode full_v32 --t1-end 45 --t2-end 26 --workers 24 --time-limit 600 --dll-path $dll --compiler-cmd $clang --out-dir repro
```

### Linux shell

Run from the repository root with Clang and Python available. Use a virtual environment if required by your distribution.

```sh
cd compute
python3 -m venv repro/.venv
. repro/.venv/bin/activate
python -m pip install sympy==1.14.0
clang -std=c11 -O3 -march=native -fPIC -shared hunt_1108_core.c -o repro/hunt_1108_core.so
export PYTHONIOENCODING=utf-8
python -X utf8 test_hunt_1108.py --dll-path repro/hunt_1108_core.so
python -X utf8 hunt_1108_fast.py --mode full_v32 --t1-end 45 --t2-end 26 --workers 24 --time-limit 600 --dll-path repro/hunt_1108_core.so --compiler-cmd clang --out-dir repro
```

The test suite reports 11 tests, including a small end-to-end run, malformed-input checks under `python -O`, and a Track 2 injection test at $N=29$ and $N=30$. The full command runs the $N\le19$ regression, completes both search ranges and assembles `repro/result_1108_release_v321.json`. Adjust the worker count and time limit for the host. Compare the reproduced search bounds, results and exact counts against the published JSON. Timings, system metadata and locally rebuilt binary hashes can differ.

### Sealed SHA-256 values

These are the seven provenance entries recorded in [the published result](compute/result_1108_release_v321.json). The DLL hash identifies the locally rebuilt library used for the v1.0.1 run. The repository ships C source for rebuilding the shared library.

| File | SHA-256 |
| --- | --- |
| `hunt_1108_core.c` | `f11a84433f2e026c8205f6b6a062ef320776b53ba528f71eaac15c1e412e00b9` |
| `hunt_1108_core.dll` (local run binary) | `ec429ba902a1679be3c30e697f47b02872b9596007d68b056884109b929845f5` |
| `hunt_1108_fast.py` | `d4e2b4adf9c4dd2f0622043821db07330aba145bdb4549cfb4257d2675f5d757` |
| `build_v32_final.py` | `440546ec506f4bdb93ba5afa7451f61f82ce9962972c5407414552b3ada608bc` |
| `result_1108_v321_regression.json` | `e54206a3ccd394ea41bb7ef85e32f1c62f64a6256e6dcaafc10d601b56d76dfc` |
| `result_1108_v321_track1.json` | `f5320588fd34c0b5c2f0782cea5acc3f6580aec4f7f483696f64378824d3a754` |
| `result_1108_v321_track2.json` | `6946459160c9bbfa03af92abadced2b2adbc23e6854e469b4681010802f5d67c` |

The containing `result_1108_release_v321.json` has SHA-256
`ca12bfa2453a3e6959079f4924823e41d217149c45158b27bf379f54291c7116`.
Track 2 counts each survivor rejected by exact Python verification and aborts if this count is nonzero at $N\le29$, where the C prime sieve covers the complete fifth-root bound. The v1.0.1 run completed with zero verification failures.

## References and license

- B. Brindza and P. Erdős, [On some diophantine problems involving powers and factorials](https://doi.org/10.1017/S1446788700033255), *Journal of the Australian Mathematical Society, Series A* **51** (1991), 1–7.
- [Erdős Problem #1108 discussion](https://www.erdosproblems.com/forum/thread/1108).

The repository is distributed under the [MIT License](LICENSE).
