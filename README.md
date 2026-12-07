# Lean formalizations of published mathematical papers

This repository is a curated companion to published papers. Each formalization is associated with an identifiable public manuscript and contains the proof sources, attribution, dependencies and verification material necessary to reproduce its stated results. Additional formalizations are added only after the corresponding paper has been publicly released and the formalization has been checked.

## Published-paper formalizations

| Paper | Public source | Formalized scope | Verified source commit |
|---|---|---|---|
| [Sharp Bounds and Extremal Configurations for Divisible-Sum-Free Sets in the Upper Half](https://doi.org/10.5281/zenodo.24760882) | Paper 1, DOI 10.5281/zenodo.24760882 | Theorems 1 and 2 | [545a9cd](https://github.com/PabloPoletti/Erdos-13-Lean/commit/545a9cd2c11a72be6cc1fa634ea565380eb7e20c) |

## Paper 1 — Sharp bounds and extremal configurations for divisible-sum-free sets in the upper half

Public formalization of Paper 1, Theorems 1 and 2. Code licensed under Apache-2.0. Not yet registered with Palomar.

This development formalizes Theorems 1 and 2 of Pablo Poletti, [Sharp Bounds and Extremal Configurations for Divisible-Sum-Free Sets in the Upper Half](https://doi.org/10.5281/zenodo.24760882), in the exactly-r generalization of Erdős Problem 13. It is not a solution of the original two-summand problem.

For r >= 3, A a nonempty finite set of positive integers with actual maximum M, all members in (M/2,M], and no member dividing a sum of exactly r strictly larger members (repetitions allowed), the sharp bound for M >= 128*r^2*(r+1) is ceil(M/(r+1)). The formalization proves the density gap, exact bound, equality classification, stability, and attainment of both extremal families. If f=floor(r*M/(r+1)), equality occurs exactly for [f+1,M] or, when M mod (r+1)=r, [f,M] with M-1 removed. The density hypothesis is written with its positive denominator cleared. See FIDELITY.md for the source-to-statement correspondence.

## Verification
- Lean 4.35.0-rc2; Mathlib and all transitive Git dependencies pinned by lake-manifest.json.
- 51 audited proof declarations, one of which is the imported Kneser theorem.
- Local Comparator accepted five headline theorems and three definitions in two hosted CI environments on 2026-12-07. Lean, NanoDa and con-ron accepted the exported solution. The evidence is not a Palomar registration or peer review.
- Challenge.lean deliberately contains five sorry placeholders; Solution.lean does not import Challenge. Only standard axioms propext, Classical.choice and Quot.sound are permitted.

From an authorized Linux checkout with the pinned Lean toolchain and bubblewrap installed:
```sh
lake exe cache get
lake build
python3 comparator_local.py
lake comparator --config comparator-local.json
```
The generated local config registers the bundled kernels; it is not the submitted comparator.json.

## Scope and credits
Theorem 4, Corollary 3, subsequent papers and the unrestricted eventual bound are outside this snapshot. Substantial GPT-6.2 assistance is disclosed in formalization.yaml. Imported Kneser and stabilizer files retain their original Apache-2.0 notices; see ErdosProblems/PROVENANCE.md and ErdosProblems/LICENSE. No claim of ownership of those earlier proofs.

The companion preprints are available at https://github.com/PabloPoletti/Erdos-13. Palomar Registry determines admissibility and runs its own verification of an exact submitted commit. This repository does not claim acceptance or registration.

## Reproducibility
The initial public snapshot is based on the proof development verified in two hosted CI environments on 2026-12-07. The public workflow in this repository independently replays Comparator with the pinned toolchain. See the Actions tab for results.
