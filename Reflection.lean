module

public import Construction

@[expose] public section

open scoped BigOperators

namespace E13Palomar

/-- The two variable summands and n copies of the maximum. This is the
load-bearing forbidden-pair implication in Paper 1, Theorem 2, Step 2.
The two variable summands may coincide. -/
theorem reflection_pair_forbidden (n : ℕ) (A : Finset ℕ)
    (hA : Pr (n+2) A) (a x y M : ℕ)
    (ha : a ∈ A) (hx : x ∈ A) (hM : M ∈ A)
    (hax : a < x) (hay : a < y) (haM : a < M)
    (he : x+y+n*M = (n+3)*a) : y ∉ A := by
  intro hy
  let b : Fin (n+2) → ℕ := Fin.cases x (Fin.cases y (fun _ : Fin n => M))
  have hb : ∀ i, b i ∈ A := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [b, Fin.cases_zero] using hx
    · refine Fin.cases ?_ (fun _ => ?_) j
      · simpa only [b, Fin.cases_zero, Fin.cases_succ] using hy
      · simpa only [b, Fin.cases_succ] using hM
  have hgt : ∀ i, a < b i := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [b, Fin.cases_zero] using hax
    · refine Fin.cases ?_ (fun _ => ?_) j
      · simpa only [b, Fin.cases_zero, Fin.cases_succ] using hay
      · simpa only [b, Fin.cases_succ] using haM
  have hs : (∑ i, b i) = x+y+n*M := by
    simp [b, Fin.sum_univ_succ, Nat.add_assoc]
  apply hA a ha b hb hgt
  refine ⟨n+3, ?_⟩
  rw [hs, he, Nat.mul_comm (n+3) a]

end E13Palomar

#print axioms E13Palomar.reflection_pair_forbidden
