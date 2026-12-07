module

public import Transfer
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace E13Palomar

/-- Equality in the reflection argument, expressed with the exact
remainder identity rather than a congruence. No density assumption is
added to the geometric premise already used by Transfer. -/
theorem equality_of_gap (n a M : ℕ) (A : Finset ℕ)
    (hn : 1 ≤ n) (hA : Pr (n+2) A)
    (ha : a ∈ A) (hM : M ∈ A)
    (hsub : A ⊆ Finset.Icc a M)
    (hgap : (n+1)*M < (n+2)*a)
    (heq : A.card = M-(n+2)*M/(n+3)) :
    A = sharpInterval (n+2) M ∨
    (let f := (n+2)*M/(n+3)
     (n+2)*M = (n+3)*f+1 ∧
       A = (Finset.Icc f M).erase (M-1)) := by
  let f := (n+2)*M/(n+3)
  have hf : (n+3)*f ≤ (n+2)*M := by
    dsimp [f]
    rw [Nat.mul_comm (n+3)]
    exact Nat.div_mul_le_self _ _
  have hfM : f ≤ M := by
    apply Nat.div_le_of_le_mul
    simp only [Nat.add_mul]
    omega
  have haM := (Finset.mem_Icc.mp (hsub ha)).2
  by_cases haf : a ≤ f
  · right
    change (n+2)*M=(n+3)*f+1 ∧ A=(Finset.Icc f M).erase (M-1)
    let D := (n+2)*M-(n+3)*a
    have hD : D+(n+3)*a=(n+2)*M :=
      Nat.sub_add_cancel ((Nat.mul_le_mul_left (n+3) haf).trans hf)
    have hg : a < M-D := by
      simp only [Nat.add_mul] at hD hgap
      omega
    obtain ⟨_,hk,hh⟩ := reflection_bound n a M D f A hn hA ha hM hsub haf hfM hf hD hg
    change A.card=M-f at heq
    have haf' : a=f := by omega
    have hholes := whole_interval_holes n a M D A hA ha hM hD hg
    have hD1 : D ≤ 1 := by omega
    have hmiss : M-D ∉ A := by
      apply reflection_pair_forbidden n A hA a M (M-D) M ha hM hM
        (by omega) hg (by omega)
      simp only [Nat.add_mul] at hD ⊢
      omega
    have hDpos : 0 < D := by
      by_contra h
      have hz : D=0 := Nat.eq_zero_of_not_pos h
      apply hmiss
      simpa [hz] using hM
    have hDone : D=1 := by omega
    have hmiss' : M-1 ∉ A := by simpa [hDone] using hmiss
    have hsub' : A ⊆ (Finset.Icc f M).erase (M-1) := by
      intro x hx
      apply Finset.mem_erase.mpr
      exact ⟨fun he => hmiss' (he ▸ hx), by simpa [haf'] using hsub hx⟩
    have hmem : M-1 ∈ Finset.Icc f M := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    have hcard : ((Finset.Icc f M).erase (M-1)).card = M-f := by
      rw [Finset.card_erase_of_mem hmem,Nat.card_Icc]
      omega
    exact ⟨by rw [haf',hDone] at hD; omega,
      Finset.eq_of_subset_of_card_le hsub' (by rw [hcard,heq])⟩
  · left
    have hsub' : A ⊆ sharpInterval (n+2) M := by
      intro x hx
      have hx' := Finset.mem_Icc.mp (hsub hx)
      apply Finset.mem_Icc.mpr
      change f+1 ≤ x ∧ x ≤ M
      exact ⟨by omega,hx'.2⟩
    apply Finset.eq_of_subset_of_card_le hsub'
    rw [sharpInterval_card]
    exact heq.ge

end E13Palomar

#print axioms E13Palomar.equality_of_gap
