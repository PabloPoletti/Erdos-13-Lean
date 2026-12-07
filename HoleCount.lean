module

public import Reflection

@[expose] public section

namespace E13Palomar

/-- Reflection sends each occupied point of the top window into a
distinct hole of the same window, including at the fixed point.
This is the exact counting step, with no asymptotics or certificates. -/
theorem reflection_holes (n a M D : ℕ) (A : Finset ℕ)
    (hA : Pr (n+2) A) (ha : a ∈ A) (hM : M ∈ A)
    (hD : D + (n+3)*a = (n+2)*M)
    (hgap : a < M-D) :
    D+1 ≤ 2*((Finset.Icc (M-D) M : Finset ℕ) \ A).card := by
  let J : Finset ℕ := Finset.Icc (M-D) M
  have hDM : D ≤ M := by omega
  have hJ : J.card = D+1 := by
    simp only [J, Nat.card_Icc]
    omega
  have hAM : a < M := by omega
  have hlin : D + n*a + 3*a = n*M + 2*M := by
    simp only [Nat.add_mul] at hD
    omega
  have hcount : (J ∩ A).card ≤ (J \ A).card := by
    apply Finset.card_le_card_of_injOn (fun x => 2*M-D-x)
    · intro x hx
      have hx' : x ∈ J ∩ A := hx
      have hxJ := (Finset.mem_inter.mp hx').1
      have hxA := (Finset.mem_inter.mp hx').2
      have hxb := Finset.mem_Icc.mp (show x ∈ Finset.Icc (M-D) M from hxJ)
      change 2*M-D-x ∈ J \ A
      apply Finset.mem_sdiff.mpr
      constructor
      · change 2*M-D-x ∈ Finset.Icc (M-D) M
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · apply reflection_pair_forbidden n A hA a x (2*M-D-x) M ha hxA hM
          (by omega) (by omega) hAM
        have hsum : x+(2*M-D-x)+n*M = n*a+3*a := by omega
        rw [Nat.add_mul]
        omega
    · intro x hx y hy he
      have hx' : x ∈ J ∩ A := hx
      have hy' : y ∈ J ∩ A := hy
      have hxb := Finset.mem_Icc.mp
        (show x ∈ Finset.Icc (M-D) M from (Finset.mem_inter.mp hx').1)
      have hyb := Finset.mem_Icc.mp
        (show y ∈ Finset.Icc (M-D) M from (Finset.mem_inter.mp hy').1)
      change 2*M-D-x = 2*M-D-y at he
      omega
  have hpartition := Finset.card_sdiff_add_card_inter J A
  change D+1 ≤ 2*(J \ A).card
  omega

/-- Extend the top-window hole budget to the whole occupied interval. -/
theorem whole_interval_holes (n a M D : ℕ) (A : Finset ℕ)
    (hA : Pr (n+2) A) (ha : a ∈ A) (hM : M ∈ A)
    (hD : D + (n+3)*a = (n+2)*M)
    (hgap : a < M-D) :
    D+1 ≤ 2*((Finset.Icc a M : Finset ℕ) \ A).card := by
  have h := reflection_holes n a M D A hA ha hM hD hgap
  have hs : (Finset.Icc (M-D) M : Finset ℕ) \ A ⊆ Finset.Icc a M \ A := by
    intro x hx
    obtain ⟨hxJ, hxA⟩ := Finset.mem_sdiff.mp hx
    have hb := Finset.mem_Icc.mp hxJ
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hb.2⟩, hxA⟩
  have hc := Finset.card_le_card hs
  omega

/-- Pure arithmetic closing the reflection branch of the sharp bound.
Here Q is the target cardinality, k the distance below the top window,
H the hole count and D the reflection diameter. -/
theorem reflection_arithmetic (Q k H D c : ℕ)
    (hsize : c+H = Q+k+1) (hD : 4*k ≤ D)
    (hholes : D+1 ≤ 2*H) :
    c ≤ Q ∧ k ≤ Q-c ∧ H ≤ 2*(Q-c)+1 := by
  omega

/-- The full reflection branch with explicit numerical hypotheses.
The density-gap theorem will discharge the geometric hypothesis. -/
theorem reflection_bound (n a M D f : ℕ) (A : Finset ℕ)
    (hn : 1 ≤ n) (hA : Pr (n+2) A)
    (ha : a ∈ A) (hM : M ∈ A)
    (hsub : A ⊆ Finset.Icc a M)
    (haf : a ≤ f) (hfM : f ≤ M)
    (hf : (n+3)*f ≤ (n+2)*M)
    (hD : D + (n+3)*a = (n+2)*M)
    (hgap : a < M-D) :
    A.card ≤ M-f ∧ f-a ≤ M-f-A.card ∧
      ((Finset.Icc a M : Finset ℕ) \ A).card ≤ 2*(M-f-A.card)+1 := by
  have hh := whole_interval_holes n a M D A hA ha hM hD hgap
  have hmul : (n+3)*(f-a) + (n+3)*a = (n+3)*f := by
    rw [← Nat.mul_add, Nat.sub_add_cancel haf]
  have hd : (n+3)*(f-a) ≤ D := by omega
  have hd4 : 4*(f-a) ≤ D :=
    le_trans (Nat.mul_le_mul_right (f-a) (by omega : 4 ≤ n+3)) hd
  have hc := Finset.card_sdiff_add_card_eq_card hsub
  have hI : (Finset.Icc a M : Finset ℕ).card = M-a+1 := by
    simp only [Nat.card_Icc]
    omega
  have hsize : A.card+((Finset.Icc a M : Finset ℕ) \ A).card =
      (M-f)+(f-a)+1 := by omega
  exact reflection_arithmetic (M-f) (f-a) _ D A.card hsize hd4 hh

end E13Palomar

#print axioms E13Palomar.reflection_holes
#print axioms E13Palomar.whole_interval_holes
#print axioms E13Palomar.reflection_arithmetic
#print axioms E13Palomar.reflection_bound
