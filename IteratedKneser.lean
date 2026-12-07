module

public import ErdosProblems.Erdos13.Erdos13Kneser

@[expose] public section

open scoped Pointwise

namespace E13Palomar

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Aperiodic two-set growth, from the licensed Kneser theorem. -/
theorem aperiodic_add_growth (S T : Finset G)
    (h : (S+T).addStab = (0 : Finset G)) :
    S.card+T.card ≤ (S+T).card+1 := by
  simpa [h] using Finset.add_kneser S T

/-- Exact k-fold sumset, including repeated choices; not pointwise scalar multiplication. -/
def repeatedSum (C : Finset G) : ℕ → Finset G
  | 0 => 0
  | k+1 => repeatedSum C k + C

theorem repeatedSum_nonempty (C : Finset G) (hC : C.Nonempty) (k : ℕ) :
    (repeatedSum C k).Nonempty := by
  induction k with
  | zero => simp [repeatedSum]
  | succ k ih => exact ih.add hC

theorem repeatedSum_stab_step (C : Finset G) (hC : C.Nonempty) (k : ℕ) :
    (repeatedSum C k).addStab ⊆ (repeatedSum C (k+1)).addStab :=
  Finset.subset_addStab_add_left hC

/-- Paper 1, Theorem 1, Step 1: the iterated aperiodic Kneser inequality.
The final sumset being aperiodic forces all preceding sumsets to be aperiodic. -/
theorem repeatedSum_growth (C : Finset G) (hC : C.Nonempty) (k : ℕ)
    (h : (repeatedSum C k).addStab = (0 : Finset G)) :
    k*C.card+1 ≤ (repeatedSum C k).card+k := by
  induction k with
  | zero => simp [repeatedSum]
  | succ k ih =>
      have hs := repeatedSum_stab_step C hC k
      rw [h] at hs
      have hz : (0 : G) ∈ (repeatedSum C k).addStab :=
        Finset.zero_mem_addStab.mpr (repeatedSum_nonempty C hC k)
      have hp : (repeatedSum C k).addStab = (0 : Finset G) := by
        apply Finset.Subset.antisymm hs
        intro x hx
        have hx0 : x = 0 := by simpa using hx
        subst x
        exact hz
      have hi := ih hp
      have hj := aperiodic_add_growth (repeatedSum C k) C
        (show (repeatedSum C k+C).addStab = 0 from h)
      change (k+1)*C.card+1 ≤ (repeatedSum C k+C).card+(k+1)
      rw [Nat.add_mul, Nat.one_mul]
      omega

end E13Palomar

#print axioms Finset.add_kneser
#print axioms E13Palomar.aperiodic_add_growth
#print axioms E13Palomar.repeatedSum_nonempty
#print axioms E13Palomar.repeatedSum_stab_step
#print axioms E13Palomar.repeatedSum_growth
