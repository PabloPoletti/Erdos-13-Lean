# Source-to-statement audit — iteration 09 (2026-12-07)

Source re-read in this iteration: published seven-page PDF https://github.com/PabloPoletti/Erdos-13/blob/main/paper-1/Poletti-sharp-bounds.pdf, DOI https://doi.org/10.5281/zenodo.24760882. This is an AI-assisted fidelity review, not independent human review. The PDF hash was not recomputed in this iteration.

## Correspondence
- Section 2, p.2: P_r quantifies exactly r strictly larger members with repetition. E13Paper1.Pr quantifies b : Fin r → Nat, with membership and strict inequalities, no injectivity condition. The paper requires positive integers. The theorem domain M < 2*x ensures x>0, and M∈A plus x≤M expresses nonemptiness and the actual maximum, not an ambient maximum.
- p.2: delta = 1/[2 r^2(r+1)], alpha=1/(r+1)-delta, T=128 r^2(r+1). For r≥3 the denominator D=2r^2(r+1)>0, alpha=(2r^2-1)/D. Therefore |A|≥alpha*M iff D*|A|+M≥2r^2*M, the exact Dense definition. This is an algebraic equivalence reviewed here; no separately compiled iff lemma claimed.
- Theorem 1, p.3: min A > (r-1)M/r. Because r>0 and A is nonempty, this is equivalent to ∀ x∈A, (r-1)*M<r*x, the advertised density_gap conclusion.
- Theorem 2(1), p.5: f=floor(rM/(r+1)), Q=M-f=ceil(M/(r+1)), |A|≤Q. Natural division agrees with the floor; the compiled sharp_size_arithmetic proves Q=(M+r)/(r+1), the ordinary integer ceiling identity.
- Theorem 2(2), p.5: equality iff top interval [f+1,M] or M mod (r+1)=r and [f,M] minus M-1. equality_classification has exactly this iff with identical domain. The separate exceptional_interval_pr is accepted in both Lean versions; attainment makes the original domain and cardinality explicit for both sets.
- Theorem 2(3), p.5: under |A|≥alpha*M, holes in [min A,M] ≤2d+1 where d=Q-|A|. The encoded Finset difference counts precisely those holes; natural subtraction agrees with nonnegative d due to the first conjunct |A|≤Q.
- Explicit exclusions: Corollary 3 (p.5), Theorem 4 (p.6) and the unrestricted eventual exact bound are not included in this first registry package. It is not a new solution of original two-summand E13.

## Proof-method differences
Same statements and threshold; implementation uses saturated periodic Kneser rather than direct iterated quotient, a uniform 2M/3 two-case arithmetic argument instead of the published three cases, successive minimum removal up to r times instead of explicitly enumerating ceil(log2(r+1)) pivots, and a reflection injection rather than counting orbits. These changes require no additional mathematical hypotheses. Kneser source attributed separately in ErdosProblems/PROVENANCE.md. 

## Limits
The five headline statements and three definitions were accepted by Comparator, Lean, NanoDa and con-ron on 2026-12-07 in two hosted CI environments. This is a mathematical and AI-assisted source-fidelity check, not a human peer review or Palomar registration.
