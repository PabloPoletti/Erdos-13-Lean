module

public import ModulusGrowth

@[expose] public section

namespace E13Palomar

/-- If x is strictly above a and shares its residue, each quotient
(x-a)/q is positive. Injection into [1, floor((M-a)/q)] gives the
sharper count without a +1. -/
theorem strict_residue_spacing (q a M : ℕ) (X : Finset ℕ)
    (hX : ∀ x ∈ X, a < x ∧ x ≤ M)
    (hres : ∀ x ∈ X, a ≡ x [MOD q]) :
    q*X.card ≤ M-a := by
  have hdiv (x : ℕ) (hx : x ∈ X) : q ∣ x-a := (hres x hx).dvd'
  have hrec (x : ℕ) (hx : x ∈ X) : (x-a)/q*q = x-a :=
    Nat.div_mul_cancel (hdiv x hx)
  have hc := Finset.card_le_card_of_injOn
    (s := X) (t := Finset.Icc 1 ((M-a)/q))
    (fun x => (x-a)/q)
    (by
      intro x hx
      apply Finset.mem_Icc.mpr
      constructor
      · by_contra hn
        have hz : (x-a)/q = 0 := Nat.eq_zero_of_not_pos (fun hp => hn hp)
        have he := hrec x hx
        rw [hz, Nat.zero_mul] at he
        have h := (hX x hx).1
        omega
      · exact Nat.div_le_div_right (Nat.sub_le_sub_right (hX x hx).2 a))
    (by
      intro x hx y hy he
      have hx' := hrec x hx
      have hy' := hrec y hy
      change (x-a)/q = (y-a)/q at he
      rw [he] at hx'
      have hxa := (hX x hx).1
      have hya := (hX y hy).1
      omega)
  have hcard : (Finset.Icc 1 ((M-a)/q) : Finset ℕ).card = (M-a)/q := by
    simp only [Nat.card_Icc, Nat.add_sub_cancel]
  rw [hcard] at hc
  exact (Nat.mul_le_mul_left q hc).trans (by
    rw [Nat.mul_comm q]
    exact Nat.div_mul_le_self _ _)

/-- An abstract removal induction. A local step only needs the
current subset, its size and a common modulus. No sorted list, no
logarithm, no enumeration of pivots is needed. -/
theorem peel_common_residue (A B : Finset ℕ) (t k L : ℕ)
    (hBA : B ⊆ A) (hL : 2 ≤ L)
    (hsize : t+k ≤ B.card)
    (hres : ∀ x ∈ B, ∀ y ∈ B, x ≡ y [MOD L])
    (hstep : ∀ (C : Finset ℕ) (m : ℕ), C ⊆ A → t < C.card → 2 ≤ m →
      (∀ x ∈ C, ∀ y ∈ C, x ≡ y [MOD m]) →
      ∃ D : Finset ℕ, ∃ p : ℕ, D ⊆ C ∧ D.card+1=C.card ∧
        2*m ≤ p ∧ (∀ x ∈ D, ∀ y ∈ D, x ≡ y [MOD p])) :
    ∃ C : Finset ℕ, ∃ p : ℕ, C ⊆ B ∧ C.card+k=B.card ∧
      L+k ≤ p ∧ (∀ x ∈ C, ∀ y ∈ C, x ≡ y [MOD p]) := by
  induction k generalizing B L with
  | zero =>
      exact ⟨B,L,Finset.Subset.rfl,by simp,by omega,hres⟩
  | succ k ih =>
      obtain ⟨D,p,hDB,hDc,hp,hD⟩ := hstep B L hBA (by omega) hL hres
      obtain ⟨C,m,hCD,hCc,hm,hC⟩ :=
        ih D p (hDB.trans hBA) (by omega) (by omega) hD
      exact ⟨C,m,hCD.trans hDB,by omega,by omega,hC⟩

/-- Translate the occupied interval (M/2,M] to [0,M-M/2].
The residue condition is preserved under translation. -/
theorem upper_half_single_residue (M q : ℕ) (B : Finset ℕ)
    (hB : ∀ x ∈ B, M < 2*x ∧ x ≤ M)
    (hres : ∀ x ∈ B, ∀ y ∈ B, x ≡ y [MOD q]) :
    B.card ≤ (M-(M/2+1))/q+1 := by
  let a := M/2+1
  let X := B.image (fun x => x-a)
  have ha (x : ℕ) (hx : x ∈ B) : a ≤ x := by
    have h := (hB x hx).1
    dsimp [a]
    omega
  have hcard : X.card = B.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    have hx' := ha x hx
    have hy' := ha y hy
    change x-a=y-a at he
    omega
  have hX (x : ℕ) (hx : x ∈ X) : x ≤ M-a := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact Nat.sub_le_sub_right (hB y hy).2 a
  have hR (x : ℕ) (hx : x ∈ X) (y : ℕ) (hy : y ∈ X) : x ≡ y [MOD q] := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    exact Nat.ModEq.sub (ha u hu) (ha v hv) (hres u hu v hv) (Nat.ModEq.refl a)
  have h := single_residue_bound q (M-a) X hX hR
  rw [hcard] at h
  exact h

end E13Palomar

#print axioms E13Palomar.strict_residue_spacing
#print axioms E13Palomar.peel_common_residue
#print axioms E13Palomar.upper_half_single_residue
