module

public import DensityAssembly
public import Transfer
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace E13Palomar

/-- Density premise from Paper 1 with denominators cleared.
Equivalent to card A >= (1/(r+1) - 1/(2*r^2*(r+1)))*M
when r>=3. Addition avoids natural subtraction. -/
def Dense (r M : ℕ) (A : Finset ℕ) : Prop :=
  2*r^2*(r+1)*A.card+M ≥ 2*r^2*M

/-- Theorem 1, exact published threshold and density.
M belongs to A and bounds all members, so is the actual maximum. -/
theorem paper1_density_gap (r M : ℕ) (A : Finset ℕ)
    (hr : 3 ≤ r) (hthreshold : 128*r^2*(r+1) ≤ M)
    (hmax : M ∈ A) (hA : Pr r A)
    (hupper : ∀ x ∈ A, M < 2*x ∧ x ≤ M)
    (hdense : Dense r M A) :
    ∀ x ∈ A, (r-1)*M < r*x := by
  let n := r-2
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hnr : n+2=r := by dsimp [n]; omega
  have hnr' : n+1=r-1 := by omega
  let d : ℚ := (M:ℚ)/(2*(r:ℚ)^2*((r:ℚ)+1))
  have hrQ : (3:ℚ) ≤ (r:ℚ) := by exact_mod_cast hr
  have hden : 0 < 2*(r:ℚ)^2*((r:ℚ)+1) := by positivity
  have hT : 128*(r:ℚ)^2*((r:ℚ)+1) ≤ (M:ℚ) := by exact_mod_cast hthreshold
  have hd : 64 ≤ d := by
    dsimp [d]
    apply (le_div_iff₀ hden).mpr
    nlinarith only [hT]
  have hm : (M:ℚ) = 2*(r:ℚ)^2*((r:ℚ)+1)*d := by
    dsimp [d]
    field_simp [ne_of_gt hden]
  have hD : 2*(r:ℚ)^2*((r:ℚ)+1)*(A.card:ℚ)+(M:ℚ) ≥ 2*(r:ℚ)^2*(M:ℚ) := by
    unfold Dense at hdense
    exact_mod_cast hdense
  have hmass : (2*(r:ℚ)^2-1)*d ≤ (A.card:ℚ) := by
    dsimp [d]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hden).mpr
    nlinarith only [hD]
  have hh := density_gap_mass n M A d hn ⟨M,hmax⟩ (by rw [hnr]; exact hA)
    hupper hd (by rw [hnr]; exact hm) (by rw [hnr]; exact hmass)
  simpa only [hnr,hnr'] using hh

/-- Ceiling identity and the elementary lower bound for Q. -/
theorem sharp_size_arithmetic (r M : ℕ) :
    let Q := M-r*M/(r+1)
    M ≤ (r+1)*Q ∧ Q = (M+r)/(r+1) := by
  let f := r*M/(r+1)
  let Q := M-f
  change M ≤ (r+1)*Q ∧ Q=(M+r)/(r+1)
  have hflo : f*(r+1) ≤ r*M := Nat.div_mul_le_self _ _
  have hfhi : r*M < (f+1)*(r+1) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < r+1)).mp (by dsimp [f]; omega)
  have hfM : f ≤ M := by
    apply Nat.div_le_of_le_mul
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have he : Q+f=M := Nat.sub_add_cancel hfM
  have he' : Q*(r+1)+f*(r+1)=M*(r+1) := by rw [← Nat.add_mul,he]
  have hM' : M*(r+1)=r*M+M := by rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm M r]
  have hfhi' : (f+1)*(r+1)=f*(r+1)+(r+1) := by rw [Nat.add_mul,Nat.one_mul]
  have hQhi' : (Q+1)*(r+1)=Q*(r+1)+(r+1) := by rw [Nat.add_mul,Nat.one_mul]
  have hlo : Q*(r+1) ≤ M+r := by omega
  have hhi : M+r < (Q+1)*(r+1) := by omega
  exact ⟨by rw [Nat.mul_comm (r+1) Q]; omega,(Nat.div_eq_of_lt_le hlo hhi).symm⟩

/-- Theorem 2, parts (1) and (3), on the exact domain of Paper 1.
Part (2), classification of equality, remains separate. -/
theorem paper1_sharp_and_stability (r M : ℕ) (A : Finset ℕ)
    (hr : 3 ≤ r) (hthreshold : 128*r^2*(r+1) ≤ M)
    (hmax : M ∈ A) (hA : Pr r A)
    (hupper : ∀ x ∈ A, M < 2*x ∧ x ≤ M) :
    let a := A.min' ⟨M,hmax⟩
    let Q := M-r*M/(r+1)
    A.card ≤ Q ∧
      (Dense r M A → ((Finset.Icc a M : Finset ℕ) \ A).card ≤ 2*(Q-A.card)+1) := by
  let a := A.min' ⟨M,hmax⟩
  let Q := M-r*M/(r+1)
  change A.card ≤ Q ∧ (Dense r M A → ((Finset.Icc a M : Finset ℕ) \ A).card ≤ 2*(Q-A.card)+1)
  have ha : a ∈ A := Finset.min'_mem _ _
  have hsub : A ⊆ Finset.Icc a M := by
    intro x hx
    exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hx,(hupper x hx).2⟩
  by_cases hd : Dense r M A
  · let n := r-2
    have hn : 1 ≤ n := by dsimp [n]; omega
    have hnr : n+2=r := by dsimp [n]; omega
    have hnr' : n+1=r-1 := by omega
    have hnr'' : n+3=r+1 := by omega
    have hg := paper1_density_gap r M A hr hthreshold hmax hA hupper hd a ha
    have h := sharp_bound_of_gap n a M A hn (by rw [hnr]; exact hA) ha hmax hsub
      (by rw [hnr,hnr']; exact hg)
    simp only [hnr,hnr''] at h
    exact ⟨h.1,fun _ => h.2⟩
  · refine ⟨?_,fun h => (hd h).elim⟩
    by_contra hnot
    have hQ : Q ≤ A.card := by omega
    have hM := (sharp_size_arithmetic r M).1
    change M ≤ (r+1)*Q at hM
    have hh := hM.trans (Nat.mul_le_mul_left (r+1) hQ)
    have hm := Nat.mul_le_mul_left (2*r^2) hh
    rw [← Nat.mul_assoc] at hm
    apply hd
    unfold Dense
    omega

end E13Palomar

#print axioms E13Palomar.paper1_density_gap
#print axioms E13Palomar.sharp_size_arithmetic
#print axioms E13Palomar.paper1_sharp_and_stability
