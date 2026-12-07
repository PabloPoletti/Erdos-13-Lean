module

public import PublishedStatement
public import Equality
public import Exceptional

@[expose] public section

namespace E13Palomar

/-- The exceptional remainder in the proof is precisely the residue
condition stated in the published theorem. -/
theorem exceptional_remainder_iff (r M : ℕ) (hr : 0 < r) :
    r*M = (r+1)*(r*M/(r+1))+1 ↔ M%(r+1)=r := by
  let k := r+1
  let u := M%k
  let v := (r*M)%k
  have hu : u < k := Nat.mod_lt _ (by dsimp [k]; omega)
  have hv : v < k := Nat.mod_lt _ (by dsimp [k]; omega)
  have hM : M+r*M=k*M := by
    dsimp [k]
    rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
  have hmod : (u+v)%k=0 := by
    dsimp [u,v]
    rw [← Nat.add_mod,hM,Nat.mul_mod_right]
  obtain ⟨j,hj⟩ := Nat.dvd_of_mod_eq_zero hmod
  have hsum (hp : 0 < u+v) : u+v=k := by
    have hj1 : 1 ≤ j := by
      by_contra hn
      have hz : j=0 := Nat.eq_zero_of_not_pos (fun h => hn h)
      rw [hz,Nat.mul_zero] at hj
      omega
    have hj2 : j ≤ 1 := by
      by_contra hn
      have hh := Nat.mul_le_mul_left k (show 2 ≤ j by omega)
      rw [← hj] at hh
      omega
    have he : j=1 := by omega
    rw [hj,he,Nat.mul_one]
  have hrec : v+k*(r*M/k)=r*M := Nat.mod_add_div _ _
  change r*M=k*(r*M/k)+1 ↔ u=r
  constructor
  · intro he
    have hv1 : v=1 := by omega
    have hh := hsum (by omega)
    dsimp [k] at hh
    omega
  · intro he
    have hh := hsum (by omega)
    have hv1 : v=1 := by dsimp [k] at hh; omega
    omega

/-- Equality in the published sharp bound, with the two families
and the precise exceptional congruence, under the original domain. -/
theorem paper1_equality (r M : ℕ) (A : Finset ℕ)
    (hr : 3 ≤ r) (hthreshold : 128*r^2*(r+1) ≤ M)
    (hmax : M ∈ A) (hA : Pr r A)
    (hupper : ∀ x ∈ A, M < 2*x ∧ x ≤ M) :
    let f := r*M/(r+1)
    A.card=M-f ↔
      A=sharpInterval r M ∨ (M%(r+1)=r ∧ A=(Finset.Icc f M).erase (M-1)) := by
  let f := r*M/(r+1)
  change A.card=M-f ↔
    A=sharpInterval r M ∨ (M%(r+1)=r ∧ A=(Finset.Icc f M).erase (M-1))
  have hfM : f ≤ M := by
    dsimp [f]
    apply Nat.div_le_of_le_mul
    rw [Nat.add_mul,Nat.one_mul]
    omega
  constructor
  · intro he
    have hd : Dense r M A := by
      have hq := (sharp_size_arithmetic r M).1
      change M ≤ (r+1)*(M-f) at hq
      rw [← he] at hq
      have hh := Nat.mul_le_mul_left (2*r^2) hq
      rw [← Nat.mul_assoc] at hh
      unfold Dense
      omega
    let a := A.min' ⟨M,hmax⟩
    have ha : a ∈ A := Finset.min'_mem _ _
    have hsub : A ⊆ Finset.Icc a M := by
      intro x hx
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hx,(hupper x hx).2⟩
    let n := r-2
    have hn : 1 ≤ n := by dsimp [n]; omega
    have hnr : n+2=r := by dsimp [n]; omega
    have hnr' : n+1=r-1 := by omega
    have hnr'' : n+3=r+1 := by omega
    have hg := paper1_density_gap r M A hr hthreshold hmax hA hupper hd a ha
    have h := equality_of_gap n a M A hn (by rw [hnr]; exact hA) ha hmax hsub
      (by rw [hnr,hnr']; exact hg) (by rw [hnr,hnr'']; exact he)
    simp only [hnr,hnr''] at h
    rcases h with h | ⟨hrem,hset⟩
    · exact Or.inl h
    · exact Or.inr ⟨(exceptional_remainder_iff r M (by omega)).mp hrem,hset⟩
  · rintro (h | ⟨hrem,h⟩)
    · rw [h,sharpInterval_card]
    · rw [h]
      apply exceptional_interval_card
      have hrem' := (exceptional_remainder_iff r M (by omega)).mpr hrem
      change r*M=(r+1)*f+1 at hrem'
      by_contra hn
      have hf : f=M := by omega
      rw [hf,Nat.add_mul,Nat.one_mul] at hrem'
      omega

end E13Palomar

#print axioms E13Palomar.exceptional_remainder_iff
#print axioms E13Palomar.paper1_equality
