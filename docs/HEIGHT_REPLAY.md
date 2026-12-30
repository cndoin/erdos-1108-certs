# Independent replay of the two external height inputs

The [scale proof](SCALE_HEIGHT.md) and [multiple gap proof](MULTIPLE_GAPS.md) use two different height inequalities. This separate replay targets their declarations in [openai/math at 0364b3e](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean). It does not compile the geometric applications to factorial sums.

| Declaration | Use |
|---|---|
| [`truncated_height_inequality`](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Vojta/Main.lean#L44-L65) | Truncated Vojta input for the resolved torus argument |
| [`sharp_higher_abc`](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Vojta/Unbounded/SharpHigherAbc.lean#L9-L25) | Rational specialization for several gaps |

## Local result

**Passed on Windows with Lean 4.34.1** at compiler commit `5045d0056413266e57c625dcd7c365b10e377c52`. The [two lines of output](../spectral/height-axioms.txt) are the final `#print axioms` report. Both declarations depend only on `propext`, `Classical.choice` and `Quot.sound`. The 1,507 modules in the OAI dependency closure were compiled from the pinned sources against cached Mathlib and package libraries.

The build used `--resume` after interruptions. A first combined import detected a damaged `Tensor.ir.sig` in the local artifacts. The driver now checks the headers of all five outputs for each module. It recompiled the affected module from its source, after which the combined import, both axiom queries and the report checks succeeded. A new checkout and output directory are recommended for an independent repeat. The normal project CI runs the recovery and parser tests only.

## Reproduction

The height development uses Lean 4.34.1, separately from the Lean 4.36.0 spectral build. Use Python 3.10 or later, Git with support for partial clones and Elan. Run the following from the root of this project, using new directories.

```sh
set -eu
src=../height-input
ml=../height-mathlib
rev=0364b3e06d1c3b91010358658966a9ae79491f15
mrev=d13f23b723b8a846827a245b89c10fc7d3f11612
git init "$src"
git -C "$src" remote add origin https://github.com/openai/math.git
git -C "$src" config remote.origin.promisor true
git -C "$src" config remote.origin.partialclonefilter blob:none
git -C "$src" fetch --depth=1 --filter=blob:none origin "$rev"
git -C "$src" sparse-checkout set --no-cone --stdin < spectral/height-paths.txt
git -C "$src" checkout --detach "$rev"
git init "$ml"
git -C "$ml" remote add origin https://github.com/leanprover-community/mathlib4.git
git -C "$ml" fetch --depth=1 origin "$mrev"
git -C "$ml" checkout --detach "$mrev"
(cd "$ml" && lake exe cache get)
exe="$(cd "$ml" && lean --print-prefix)/bin/lean"
python3 -B spectral/height_replay.py "$src" "$ml" ../height-output --lean "$exe" -j 3
```

On Windows use the executable ending in `.exe` and enable long paths in Git for these new checkouts. If a partial clone fetch fails, the same driver also accepts a complete clean checkout of the pinned revision.

The [path list](../spectral/height-paths.txt) is a sparse checkout specification. It includes three project files and 1,507 Lean modules. The [driver](../spectral/height_replay.py) reconstructs the dependency graph from the two imports. It checks the Git revisions and working trees of the source, Mathlib and its eight dependencies, compares the manifests and verifies the Lean build identifier. It puts only the new output directory and the selected package libraries on `LEAN_PATH`. All OAI modules are compiled from source on a fresh run. The comparator challenges are outside the graph.

Use `--plan` to stop after the graph checks. Use `--resume` only with your own interrupted build on the same machine. It checks source fingerprints and the file headers of all five module outputs, including the IR signature. It still trusts the rest of the local artifacts. A damaged header triggers recompilation of that module. For independent verification start with a new output directory. The paths to the compiler and sources must remain fixed throughout.

## Reading the result

At the end the driver imports both targets, runs `#print axioms` and checks both lists against `propext`, `Classical.choice` and `Quot.sound`. It writes `height-axioms.txt` in the output directory only after the checks pass. The module count alone does not establish success. If the final import fails, inspect `height-check.log` in the output directory. Run `python -B -S -O spectral/test_height_replay.py` for synthetic file-header and report-parser tests.

This is an ordinary Lean rebuild against cached dependencies. It does not run a comparator, replay Mathlib from source or independently certify that the formal definitions match the intended geometry. The specialization to rational points, boundary comparisons, transfer to factorials and asymptotic estimates in the linked notes still need mathematical review.
