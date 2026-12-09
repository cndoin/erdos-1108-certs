# Origin 分支盘点

基准提交 `c4021fdcfa65847907bdfcdda0f82765381b92b1`。快照含 10 个分支，排除符号引用 `origin/HEAD`。

合并状态取自 `git branch -r --merged origin/main` 的提交可达性。文件差异使用 `git diff --stat=200 origin/main <ref>`，比较两端完整树。

| 分支 | 已合并 | 领先提交 | 最后提交日期 | SHA | 提交说明 |
|---|---|---:|---|---|---|
| `origin/feat/complete-boundary-v4` | 是 | 0 | 2026-12-09T01:42:29+08:00 | `ae211d4` | feat(v4-boundary): complete unconditional r=3 (k>=3) cube-tail closure, hereditary prefix locking, and general-r Lean 4 engine |
| `origin/feat/conjecture41-density-one` | 是 | 0 | 2026-12-09T11:09:51+08:00 | `ad43985` | v4.2: unconditional proof of Conjecture 4.1 (dens{G(m)=1}=1), TwoScaleDensityOne.lean (70/70 Core), and 80-digit audit |
| `origin/feat/g1-positive-density-61pct` | 是 | 0 | 2026-12-09T10:38:39+08:00 | `3274f0a` | feat(v4.1): unconditional >61.4% density for G(m)=1 via two-large-prime Brun-Titchmarsh + Lean 4 65/65 audit |
| `origin/feat/m2-m3-m4-extensions` | 是 | 0 | 2026-12-09T01:11:41+08:00 | `e2efc3f` | feat(m2-m4): formal Lean 4 extensions for shifted tails, ABC barriers, and analytic bridges |
| `origin/feat/stage0-1-2-review-and-congruence` | 是 | 0 | 2026-12-09T17:48:31+08:00 | `9eabcd5` | Stage 1 precision polish: disclose p2>=q^25 scale benchmark, clarify cofactor_lt_p2 & ABC quality fields, add Berend-Kolesnik link |
| `origin/feat/stage4-abc-and-open-problems` | 否 | 1 | 2026-12-09T18:05:39+08:00 | `838420c` | Stage 4: standalone ABC conditional gap-finiteness section and 4-part open frontier separating n1=1, r>=3 |
| `origin/feat/v2-density-paper` | 是 | 0 | 2026-12-08T20:46:31+08:00 | `e6eed0d` | docs(meta): set author metadata (Dezhao Lin, ORCID, email) and v2.0.0 release fields |
| `origin/feat/v3-g-density` | 是 | 0 | 2026-12-09T00:55:47+08:00 | `f6543c1` | chore(meta): bump CITATION.cff to v3.0.0 for Milestone 1 release |
| `origin/feat/v5-analytic-frontier` | 否 | 1 | 2026-12-09T17:50:38+08:00 | `a6ad3b1` | v5 research draft: split BROCARD_PELL_STRUCTURE.md, analytic frontier drafts (pending review), pell_partition_sieve, and 2e8 shifted-tails sieve |
| `origin/main` | 是 | 0 | 2026-12-09T18:03:45+08:00 | `c4021fd` | Merge pull request #7 from cndoin/feat/stage0-1-2-review-and-congruence |

## origin/feat/complete-boundary-v4

```text
 .github/workflows/ci.yml                        |   7 +--
 .gitignore                                      |   1 -
 docs/CONGRUENCE_OBSTRUCTIONS.md                 |  62 --------------------
 docs/CONJECTURE_41_PROOF.md                     | 402 -----------------------------------------------------------------------------------------------------------------------------
 docs/G1_POSITIVE_DENSITY_PROOF.md               | 111 -----------------------------------
 docs/STATEMENT_AUDIT.md                         |  17 ++----
 experiments/abc_clustering_audit.py             |  22 ++++---
 experiments/congruence_strip_1e8.json           | 152 ------------------------------------------------
 experiments/congruence_strip_scan.c             | 329 ------------------------------------------------------------------------------------------------------
 experiments/conjecture41_audit.json             | 191 ------------------------------------------------------------
 experiments/g1_positive_density_audit.json      |  19 ------
 experiments/run_congruence_strip_scan.py        | 297 --------------------------------------------------------------------------------------------
 experiments/verify_conjecture41_proof.py        | 462 ------------------------------------------------------------------------------------------------------------------------------------------------
 experiments/verify_g1_positive_density.py       | 179 --------------------------------------------------------
 lean/AuditCheck.lean                            |  37 ------------
 lean/AuditCoreCheck.lean                        |  37 ------------
 lean/Erdos1108Certs.lean                        |   3 -
 lean/Erdos1108Certs/CongruenceObstructions.lean | 355 --------------------------------------------------------------------------------------------------------------
 lean/Erdos1108Certs/TwoLargePrimeDensity.lean   | 277 --------------------------------------------------------------------------------------
 lean/Erdos1108Certs/TwoScaleDensityOne.lean     | 299 ---------------------------------------------------------------------------------------------
 lean/Erdos1108Core.lean                         |   3 -
 21 files changed, 22 insertions(+), 3240 deletions(-)
```

## origin/feat/conjecture41-density-one

```text
 .github/workflows/ci.yml                        |   5 +--
 .gitignore                                      |   1 -
 docs/CONGRUENCE_OBSTRUCTIONS.md                 |  62 -------------------------
 docs/CONJECTURE_41_PROOF.md                     | 216 ++++++++++++++++++----------------------------------------------------------------------
 docs/STATEMENT_AUDIT.md                         |  17 +++----
 experiments/abc_clustering_audit.py             |  22 ++++++---
 experiments/congruence_strip_1e8.json           | 152 --------------------------------------------------------------
 experiments/congruence_strip_scan.c             | 329 -------------------------------------------------------------------------------------------------------------------------------------
 experiments/conjecture41_audit.json             | 174 ++++++-----------------------------------------------------------------
 experiments/run_congruence_strip_scan.py        | 297 ------------------------------------------------------------------------------------------------------------------------
 experiments/verify_conjecture41_proof.py        | 265 ++++++++++++++++++++++++++++++++++++-----------------------------------------------------------------------
 lean/AuditCheck.lean                            |  13 ------
 lean/AuditCoreCheck.lean                        |  13 ------
 lean/Erdos1108Certs.lean                        |   1 -
 lean/Erdos1108Certs/CongruenceObstructions.lean | 355 ------------------------------------------------------------------------------------------------------------------------------------------------
 lean/Erdos1108Certs/TwoScaleDensityOne.lean     |   4 +-
 lean/Erdos1108Core.lean                         |   1 -
 17 files changed, 171 insertions(+), 1756 deletions(-)
```

## origin/feat/g1-positive-density-61pct

```text
 .github/workflows/ci.yml                        |   6 +-
 .gitignore                                      |   1 -
 docs/CONGRUENCE_OBSTRUCTIONS.md                 |  62 --------------------
 docs/CONJECTURE_41_PROOF.md                     | 402 -----------------------------------------------------------------------------------------------------------------------------
 docs/STATEMENT_AUDIT.md                         |  17 ++----
 experiments/abc_clustering_audit.py             |  22 ++++---
 experiments/congruence_strip_1e8.json           | 152 ------------------------------------------------
 experiments/congruence_strip_scan.c             | 329 ------------------------------------------------------------------------------------------------------
 experiments/conjecture41_audit.json             | 191 ------------------------------------------------------------
 experiments/run_congruence_strip_scan.py        | 297 --------------------------------------------------------------------------------------------
 experiments/verify_conjecture41_proof.py        | 462 ------------------------------------------------------------------------------------------------------------------------------------------------
 lean/AuditCheck.lean                            |  24 --------
 lean/AuditCoreCheck.lean                        |  24 --------
 lean/Erdos1108Certs.lean                        |   2 -
 lean/Erdos1108Certs/CongruenceObstructions.lean | 355 --------------------------------------------------------------------------------------------------------------
 lean/Erdos1108Certs/TwoLargePrimeDensity.lean   |   2 +-
 lean/Erdos1108Certs/TwoScaleDensityOne.lean     | 299 ---------------------------------------------------------------------------------------------
 lean/Erdos1108Core.lean                         |   2 -
 18 files changed, 24 insertions(+), 2625 deletions(-)
```

## origin/feat/m2-m3-m4-extensions

```text
 .github/workflows/ci.yml                        |   8 +--
 .gitignore                                      |   1 -
 CITATION.cff                                    |  15 +----
 docs/COMPLETE_BOUNDARY_THEOREMS.md              | 156 -------------------------------------------------
 docs/CONGRUENCE_OBSTRUCTIONS.md                 |  62 --------------------
 docs/CONJECTURE_41_PROOF.md                     | 402 -----------------------------------------------------------------------------------------------------------------------------
 docs/G1_POSITIVE_DENSITY_PROOF.md               | 111 -----------------------------------
 docs/STATEMENT_AUDIT.md                         |  26 ++-------
 experiments/abc_clustering_audit.py             |  22 ++++---
 experiments/boundary_constants_audit.json       |  29 ---------
 experiments/congruence_strip_1e8.json           | 152 ------------------------------------------------
 experiments/congruence_strip_scan.c             | 329 ------------------------------------------------------------------------------------------------------
 experiments/conjecture41_audit.json             | 191 ------------------------------------------------------------
 experiments/g1_positive_density_audit.json      |  19 ------
 experiments/run_congruence_strip_scan.py        | 297 --------------------------------------------------------------------------------------------
 experiments/verify_boundary_constants.py        | 207 -----------------------------------------------------------------
 experiments/verify_conjecture41_proof.py        | 462 ------------------------------------------------------------------------------------------------------------------------------------------------
 experiments/verify_g1_positive_density.py       | 179 --------------------------------------------------------
 lean/AuditCheck.lean                            |  74 -----------------------
 lean/AuditCoreCheck.lean                        |  74 -----------------------
 lean/Erdos1108Certs.lean                        |   6 --
 lean/Erdos1108Certs/CongruenceObstructions.lean | 355 --------------------------------------------------------------------------------------------------------------
 lean/Erdos1108Certs/CubeTailClosure.lean        | 416 ---------------------------------------------------------------------------------------------------------------------------------
 lean/Erdos1108Certs/GeneralREffective.lean      | 227 -----------------------------------------------------------------------
 lean/Erdos1108Certs/PrefixLocking.lean          | 201 ---------------------------------------------------------------
 lean/Erdos1108Certs/TwoLargePrimeDensity.lean   | 277 --------------------------------------------------------------------------------------
 lean/Erdos1108Certs/TwoScaleDensityOne.lean     | 299 ---------------------------------------------------------------------------------------------
 lean/Erdos1108Core.lean                         |   6 --
 28 files changed, 23 insertions(+), 4580 deletions(-)
```

## origin/feat/stage0-1-2-review-and-congruence

```text
无差异文件
```

## origin/feat/stage4-abc-and-open-problems

```text
 docs/STAGE4_ABC_AND_OPEN_FRONTIER.md | 94 ++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++
 docs/STATEMENT_AUDIT.md              |  2 +-
 2 files changed, 95 insertions(+), 1 deletion(-)
```

## origin/feat/v2-density-paper

```text
 .github/workflows/ci.yml                        |  107 +--
 .gitignore                                      |    1 -
 CITATION.cff                                    |   19 +-
 docs/COMPLETE_BOUNDARY_THEOREMS.md              |  156 ----
 docs/CONGRUENCE_OBSTRUCTIONS.md                 |   62 --
 docs/CONJECTURE_41_PROOF.md                     |  402 ----------
 docs/G1_POSITIVE_DENSITY_PROOF.md               |  111 ---
 docs/MILESTONES_2_3_4_REPORT.md                 |  169 -----
 docs/STATEMENT_AUDIT.md                         |   49 +-
 experiments/abc_clustering_audit.py             |  136 ----
 experiments/abc_clustering_summary.json         |  355 ---------
 experiments/boundary_constants_audit.json       |   29 -
 experiments/congruence_strip_1e8.json           |  152 ----
 experiments/congruence_strip_scan.c             |  329 --------
 experiments/conjecture41_audit.json             |  191 -----
 experiments/g1_positive_density_audit.json      |   19 -
 experiments/g_density_1e9.c                     |  452 -----------
 experiments/g_density_1e9_summary.json          |  717 ------------------
 experiments/g_midq_1e8.c                        |  412 ----------
 experiments/g_offdiag_1e9.c                     |  277 -------
 experiments/g_tail_1e8.c                        |  347 ---------
 experiments/run_congruence_strip_scan.py        |  297 --------
 experiments/run_g_density_1e9.py                |  709 ------------------
 experiments/run_shifted_tails_sieve.py          |  180 -----
 experiments/shifted_tails_1e6_summary.json      |   53 --
 experiments/shifted_tails_sieve.c               |   98 ---
 experiments/target12_aeven_density.json         |  422 -----------
 experiments/target12_aeven_density.py           |  637 ----------------
 experiments/target12a_ap_density.json           | 5857 -----------------------------------------------------------------------------------------------------------------------------------------------
 experiments/target12a_ap_density.py             |  799 --------------------
 experiments/target12b_g_tail.json               |  625 ----------------
 experiments/target12b_g_tail.py                 |  761 -------------------
 experiments/target12b_midq_probe.json           |  567 --------------
 experiments/target12b_midq_probe.py             |  761 -------------------
 experiments/target12b_offdiag_verify.json       |  460 ------------
 experiments/target12b_offdiag_verify.py         |  578 ---------------
 experiments/verify_boundary_constants.py        |  207 ------
 experiments/verify_conjecture41_proof.py        |  462 ------------
 experiments/verify_g1_positive_density.py       |  179 -----
 lean/AuditCheck.lean                            |  124 ----
 lean/AuditCoreCheck.lean                        |  123 ---
 lean/Erdos1108Certs.lean                        |    9 -
 lean/Erdos1108Certs/ABCBoundary.lean            |  124 ----
 lean/Erdos1108Certs/AnalyticBridge.lean         |  268 -------
 lean/Erdos1108Certs/CongruenceObstructions.lean |  355 ---------
 lean/Erdos1108Certs/CubeTailClosure.lean        |  416 -----------
 lean/Erdos1108Certs/GDensityReduction.lean      |  213 ------
 lean/Erdos1108Certs/GeneralREffective.lean      |  227 ------
 lean/Erdos1108Certs/PrefixLocking.lean          |  201 -----
 lean/Erdos1108Certs/ShiftedTails.lean           |  207 ------
 lean/Erdos1108Certs/TwoLargePrimeDensity.lean   |  277 -------
 lean/Erdos1108Certs/TwoScaleDensityOne.lean     |  299 --------
 lean/Erdos1108Core.lean                         |   10 -
 paper_v3/erdos1108_v3.tex                       |  647 ----------------
 paper_v3/references_v3.bib                      |   98 ---
 55 files changed, 10 insertions(+), 21732 deletions(-)
```

## origin/feat/v3-g-density

```text
 .github/workflows/ci.yml                        |  31 +---------
 .gitignore                                      |   1 -
 CITATION.cff                                    |  15 +----
 docs/COMPLETE_BOUNDARY_THEOREMS.md              | 156 -------------------------------------------------
 docs/CONGRUENCE_OBSTRUCTIONS.md                 |  62 --------------------
 docs/CONJECTURE_41_PROOF.md                     | 402 -----------------------------------------------------------------------------------------------------------------------------
 docs/G1_POSITIVE_DENSITY_PROOF.md               | 111 -----------------------------------
 docs/MILESTONES_2_3_4_REPORT.md                 | 169 -----------------------------------------------------
 docs/STATEMENT_AUDIT.md                         |  43 ++------------
 experiments/abc_clustering_audit.py             | 136 -------------------------------------------
 experiments/abc_clustering_summary.json         | 355 --------------------------------------------------------------------------------------------------------------
 experiments/boundary_constants_audit.json       |  29 ---------
 experiments/congruence_strip_1e8.json           | 152 ------------------------------------------------
 experiments/congruence_strip_scan.c             | 329 ------------------------------------------------------------------------------------------------------
 experiments/conjecture41_audit.json             | 191 ------------------------------------------------------------
 experiments/g1_positive_density_audit.json      |  19 ------
 experiments/run_congruence_strip_scan.py        | 297 --------------------------------------------------------------------------------------------
 experiments/run_shifted_tails_sieve.py          | 180 --------------------------------------------------------
 experiments/shifted_tails_1e6_summary.json      |  53 -----------------
 experiments/shifted_tails_sieve.c               |  98 -------------------------------
 experiments/verify_boundary_constants.py        | 207 -----------------------------------------------------------------
 experiments/verify_conjecture41_proof.py        | 462 ------------------------------------------------------------------------------------------------------------------------------------------------
 experiments/verify_g1_positive_density.py       | 179 --------------------------------------------------------
 lean/AuditCheck.lean                            | 109 ----------------------------------
 lean/AuditCoreCheck.lean                        | 109 ----------------------------------
 lean/Erdos1108Certs.lean                        |   9 ---
 lean/Erdos1108Certs/ABCBoundary.lean            | 124 ---------------------------------------
 lean/Erdos1108Certs/AnalyticBridge.lean         | 268 -----------------------------------------------------------------------------------
 lean/Erdos1108Certs/CongruenceObstructions.lean | 355 --------------------------------------------------------------------------------------------------------------
 lean/Erdos1108Certs/CubeTailClosure.lean        | 416 ---------------------------------------------------------------------------------------------------------------------------------
 lean/Erdos1108Certs/GeneralREffective.lean      | 227 -----------------------------------------------------------------------
 lean/Erdos1108Certs/PrefixLocking.lean          | 201 ---------------------------------------------------------------
 lean/Erdos1108Certs/ShiftedTails.lean           | 207 -----------------------------------------------------------------
 lean/Erdos1108Certs/TwoLargePrimeDensity.lean   | 277 --------------------------------------------------------------------------------------
 lean/Erdos1108Certs/TwoScaleDensityOne.lean     | 299 ---------------------------------------------------------------------------------------------
 lean/Erdos1108Core.lean                         |   9 ---
 36 files changed, 7 insertions(+), 6280 deletions(-)
```

## origin/feat/v5-analytic-frontier

```text
 docs/BROCARD_PELL_STRUCTURE.md             | 298 ++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++
 docs/COMPLETE_BOUNDARY_THEOREMS.md         | 737 ++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++---------
 docs/CONJECTURE_41_PROOF.md                |   2 +
 docs/G1_POSITIVE_DENSITY_PROOF.md          |   2 +
 docs/MILESTONES_2_3_4_REPORT.md            |  48 +++++-----
 docs/STATEMENT_AUDIT.md                    |  37 ++++++--
 experiments/pell_partition_sieve.py        | 166 ++++++++++++++++++++++++++++++++++
 experiments/run_shifted_tails_sieve.py     |  48 +++++-----
 experiments/shifted_tails_1e8_summary.json |  59 ++++++++++++
 experiments/shifted_tails_2e8_summary.json |  60 +++++++++++++
 experiments/shifted_tails_sieve.c          |   6 +-
 11 files changed, 1370 insertions(+), 93 deletions(-)
```

## origin/main

```text
无差异文件
```
