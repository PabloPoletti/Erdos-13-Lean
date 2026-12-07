module

public import PublishedEquality

@[expose] public section

namespace E13Palomar

/-- For the published threshold, the cutoff f is itself in the upper
half, exceeds 1, and is strictly less than M. -/
theorem cutoff_domain (r M : ℕ) (hr : 3 ≤ r)
    (hthreshold : 128*r^2*(r+1) ≤ M) :
    let f := r*M/(r+1)
    1 < f ∧ M < 2*f ∧ f < M := by
  let f := r*M/(r+1)
  have hr2 : 1 ≤ r^2 := by
    have hp := Nat.mul_le_mul (show 1 ≤ r by omega) (show 1 ≤ r by omega)
    simpa [pow_two] using hp
  have ht1 : 128 ≤ 128*r^2 := by
    have hp := Nat.mul_le_mul_left 128 hr2
    simpa using hp
  have ht2 : 128*r^2 ≤ 128*r^2*(r+1) := by
    have hp := Nat.mul_le_mul_left (128*r^2) (show 1 ≤ r+1 by omega)
    simpa using hp
  have hM : 8 ≤ M := by omega
  have hfhi : r*M < (f+1)*(r+1) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < r+1)).mp (by dsimp [f]; omega)
  have hlt : f < M := by
    dsimp [f]
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < r+1)).mpr
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm M r]
    omega
  have hhalf : M < 2*f := by
    by_contra hn
    have hfm : 2*(f+1) ≤ M+2 := by omega
    have hmul := Nat.mul_le_mul_right (r+1) hfm
    have hhi := Nat.mul_lt_mul_of_pos_left hfhi (by omega : 0 < 2)
    have hineq : 2*(r*M) < (M+2)*(r+1) := by
      rw [← Nat.mul_assoc 2 (f+1) (r+1)] at hhi
      exact hhi.trans_le hmul
    have hm := Nat.mul_le_mul_left (r-1) (show 8 ≤ M by omega)
    have hrm : (r-1)*M+M=r*M := by
      calc
        (r-1)*M+M = (r-1+1)*M := by rw [Nat.add_mul,Nat.one_mul]
        _ = r*M := by congr 1; omega
    have h8 : (r-1)*8+8=r*8 := by
      have he : r-1+1=r := by omega
      calc
        (r-1)*8+8 = (r-1+1)*8 := by rw [Nat.add_mul,Nat.one_mul]
        _ = r*8 := by rw [he]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one] at hineq
    rw [Nat.mul_comm M r] at hineq
    omega
  exact ⟨by omega,hhalf,hlt⟩

/-- Both families attain the sharp cardinality in the original domain.
The exceptional family is included only when the stated congruence holds. -/
theorem paper1_attainment (r M : ℕ) (hr : 3 ≤ r)
    (hthreshold : 128*r^2*(r+1) ≤ M) :
    let f := r*M/(r+1)
    let good := fun A : Finset ℕ =>
      M ∈ A ∧ Pr r A ∧ (∀ x ∈ A, M < 2*x ∧ x ≤ M) ∧ A.card = M-f
    good (sharpInterval r M) ∧
      (M%(r+1)=r → good ((Finset.Icc f M).erase (M-1))) := by
  let f := r*M/(r+1)
  obtain ⟨hf,hhalf,hlt⟩ := cutoff_domain r M hr hthreshold
  change 1 < f at hf
  change M < 2*f at hhalf
  change f < M at hlt
  constructor
  · refine ⟨?_,sharpInterval_pr r M (by omega),?_,sharpInterval_card r M⟩
    · apply Finset.mem_Icc.mpr
      change f+1 ≤ M ∧ M ≤ M
      omega
    · intro x hx
      have hxb := Finset.mem_Icc.mp hx
      change f+1 ≤ x ∧ x ≤ M at hxb
      omega
  · intro hrem
    have he := (exceptional_remainder_iff r M (by omega)).mpr hrem
    change r*M=(r+1)*f+1 at he
    refine ⟨?_,exceptional_interval_pr r M f (by omega) hf he,?_,exceptional_interval_card f M hlt⟩
    · exact Finset.mem_erase.mpr ⟨by omega,Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩⟩
    · intro x hx
      have hxb := Finset.mem_Icc.mp (Finset.mem_erase.mp hx).2
      omega

end E13Palomar

#print axioms E13Palomar.cutoff_domain
#print axioms E13Palomar.paper1_attainment
