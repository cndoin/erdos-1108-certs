# Erdős Problem #1108: Lean 4 certificates and exact search

This repository contains partial results on [Erdős Problem #1108](https://www.erdosproblems.com/1108). It studies sums over nonempty finite sets of distinct **positive** factorial indices. Thus the summands are drawn from $1!,2!,\ldots$, with $0!$ excluded. The positive-index convention agrees with [Brindza and Erdős (1991)](https://doi.org/10.1017/S1446788700033255) and the [DeepMind formalization](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1108.lean). The nonempty condition applies to the finite search and classifications here.

The results are infinite-family exclusions, complete Lean classifications at specified finite bounds, and deterministic computations at larger finite bounds. Both global finiteness questions remain open.

The [inherited module overview](lean/Erdos1108Certs.lean#L21-L33) groups the case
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

The full entry point includes all 16 certificate modules. `AuditCheck.lean` reports types and transitive axioms for six flagship declarations. The expected reports contain `propext`, `Classical.choice` and `Quot.sound`.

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

The test suite reports 10 tests, including a small end-to-end run and malformed-input checks under `python -O`. The full command runs the $N\le19$ regression, completes both search ranges and assembles `repro/result_1108_release_v321.json`. Adjust the worker count and time limit for the host. Compare the reproduced search bounds, results and exact counts against the published JSON. Timings, system metadata and locally rebuilt binary hashes can differ.

### Sealed SHA-256 values

These are the seven provenance entries recorded in [the published result](compute/result_1108_release_v321.json). The historical DLL hash documents the original run. The repository ships C source for rebuilding the shared library.

| File | SHA-256 |
| --- | --- |
| `hunt_1108_core.c` | `f11a84433f2e026c8205f6b6a062ef320776b53ba528f71eaac15c1e412e00b9` |
| `hunt_1108_core.dll` (historical binary) | `96c1ce23bd637f35678643a6dd013f6601cf2c64293fe7634dbff9d7faba1195` |
| `hunt_1108_fast.py` | `ed8fe9be5c895aaf13a9ce2bf1ec7961ea9c3e9f83e1694996f04b3b16a51bce` |
| `build_v32_final.py` | `440546ec506f4bdb93ba5afa7451f61f82ce9962972c5407414552b3ada608bc` |
| `result_1108_v321_regression.json` | `0e54e90c089d89f48dfb19c69e1978b4cc8e5fc4c3552e0536eb831d95d85470` |
| `result_1108_v321_track1.json` | `c889863b0a1f1ca8fb0ba5ae576a6b02e89f22dc235eb3b9656b2b7ca3d8ad7f` |
| `result_1108_v321_track2.json` | `8a74df7ea1be5dc8844fe708ebef8c0ca92ef1ef6b8ddd1e653f007e93ed3d8f` |

The containing `result_1108_release_v321.json` has SHA-256
`7355d8dcc60b1c7b82fc1aaccb40515c9f531027460592a44a050eafe94f45cc`.
The release regression script includes a Windows UTF-8 fix and checks the expected rejection messages.

## References and license

- B. Brindza and P. Erdős, [On some diophantine problems involving powers and factorials](https://doi.org/10.1017/S1446788700033255), *Journal of the Australian Mathematical Society, Series A* **51** (1991), 1–7.
- [Erdős Problem #1108 discussion](https://www.erdosproblems.com/forum/thread/1108).

The repository is distributed under the [MIT License](LICENSE).
