module

public import HoleCount

@[expose] public section

namespace E13Palomar

/-- Sharp bound and quantitative hole control from the geometric conclusion
of Paper 1 Theorem 1. This is a conditional transfer, not the full T2:
the density gap remains to be proved separately. -/
theorem sharp_bound_of_gap (n a M : ℕ) (A : Finset ℕ)
    (hn : 1 ≤ n) (hA : Pr (n+2) A)
    (ha : a ∈ A) (hM : M ∈ A)
    (hsub : A ⊆ Finset.Icc a M)
    (hgap : (n+1)*M < (n+2)*a) :
    let f := (n+2)*M/(n+3)
    A.card ≤ M-f ∧
      ((Finset.Icc a M : Finset ℕ) \ A).card ≤ 2*(M-f-A.card)+1 := by
  dsimp only
  let f := (n+2)*M/(n+3)
  change A.card ≤ M-f ∧
      ((Finset.Icc a M : Finset ℕ) \ A).card ≤ 2*(M-f-A.card)+1
  have haM := (Finset.mem_Icc.mp (hsub ha)).2
  have hf : (n+3)*f ≤ (n+2)*M := by
    dsimp [f]
    rw [Nat.mul_comm (n+3)]
    exact Nat.div_mul_le_self _ _
  have hfM : f ≤ M := by
    by_contra h
    have h' : M+1 ≤ f := by omega
    have hle := Nat.mul_le_mul_left (n+3) h'
    have hexpand : (n+3)*(M+1) = (n+2)*M + M + (n+3) := by
      rw [Nat.mul_add, Nat.mul_one]
      simp only [Nat.add_mul]
      omega
    omega
  by_cases haf : a ≤ f
  · have hle := Nat.mul_le_mul_left (n+3) haf
    let D := (n+2)*M-(n+3)*a
    have hD : D+(n+3)*a = (n+2)*M := Nat.sub_add_cancel (le_trans hle hf)
    have hg : a < M-D := by
      simp only [Nat.add_mul] at hD hgap
      omega
    obtain ⟨hc, _, hh⟩ :=
      reflection_bound n a M D f A hn hA ha hM hsub haf hfM hf hD hg
    exact ⟨hc, hh⟩
  · have hc := Finset.card_sdiff_add_card_eq_card hsub
    rw [Nat.card_Icc] at hc
    omega

end E13Palomar

#print axioms E13Palomar.sharp_bound_of_gap
