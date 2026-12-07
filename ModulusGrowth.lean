module

public import ResidueCount
public import Mathlib.Data.Nat.ModEq

@[expose] public section

namespace E13Palomar

/-- The new period must contribute a genuinely new factor to the lcm. -/
theorem lcm_doubles (L q : ℕ) (hL : 0 < L) (hq : 0 < q)
    (hnew : ¬ q ∣ L) : 2*L ≤ Nat.lcm L q := by
  obtain ⟨k,hk⟩ := Nat.dvd_lcm_left L q
  have hp : Nat.lcm L q ≠ 0 :=
    Nat.lcm_ne_zero (Nat.ne_of_gt hL) (Nat.ne_of_gt hq)
  have h1 : k ≠ 1 := by
    intro he
    apply hnew
    have h := Nat.dvd_lcm_right L q
    rwa [hk,he,Nat.mul_one] at h
  have h0 : k ≠ 0 := by
    intro he
    apply hp
    simp [hk,he]
  have h2 : 2 ≤ k := by omega
  calc
    2*L = L*2 := Nat.mul_comm _ _
    _ ≤ L*k := Nat.mul_le_mul_left L h2
    _ = Nat.lcm L q := hk.symm

/-- Paper 1, T1, Step 5: if the next pivot and suffix share a
previous common residue, the next modulus cannot divide the old lcm. -/
theorem suffix_lcm_step (L q a : ℕ) (X : Finset ℕ)
    (hL : 0 < L) (hq : 0 < q) (ha : q ∣ a)
    (hne : X.Nonempty)
    (hold : ∀ x ∈ X, a ≡ x [MOD L])
    (hnew : ∀ x ∈ X, ¬ q ∣ x)
    (hsingle : ∀ x ∈ X, ∀ y ∈ X, x ≡ y [MOD q]) :
    2*L ≤ Nat.lcm L q ∧
      (∀ x ∈ X, ∀ y ∈ X, x ≡ y [MOD Nat.lcm L q]) := by
  have hn : ¬ q ∣ L := by
    intro hd
    obtain ⟨x,hx⟩ := hne
    have hax := (hold x hx).of_dvd hd
    have hzero : a ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr ha
    exact hnew x hx (Nat.modEq_zero_iff_dvd.mp (hax.symm.trans hzero))
  refine ⟨lcm_doubles L q hL hq hn,?_⟩
  intro x hx y hy
  exact Nat.mod_lcm ((hold x hx).symm.trans (hold y hy)) (hsingle x hx y hy)

/-- Exponential growth, detached from the choice of suffix indexing. -/
theorem doubling_chain (L : ℕ → ℕ) (h0 : 1 ≤ L 0)
    (k : ℕ) (hs : ∀ j < k, 2*L j ≤ L (j+1)) : 2^k ≤ L k := by
  induction k with
  | zero => simpa using h0
  | succ k ih =>
      have h := ih (fun j hj => hs j (by omega))
      calc
        2^(k+1) = 2*2^k := by rw [pow_succ,Nat.mul_comm]
        _ ≤ 2*L k := Nat.mul_le_mul_left 2 h
        _ ≤ L (k+1) := hs k (by omega)

/-- A single occupied residue class in a bounded interval has the
cardinality bound used in the last step of the density contradiction. -/
theorem single_residue_bound (q M : ℕ) (X : Finset ℕ)
    (hX : ∀ x ∈ X, x ≤ M)
    (hres : ∀ x ∈ X, ∀ y ∈ X, x ≡ y [MOD q]) :
    X.card ≤ M/q+1 := by
  by_cases he : X.Nonempty
  · obtain ⟨x,hx⟩ := he
    have hi : X.image (fun y => y%q) ⊆ {x%q} := by
      intro z hz
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_singleton.mpr (hres y hy x hx)
    have hc : (X.image (fun y => y%q)).card ≤ 1 := by
      simpa using Finset.card_le_card hi
    exact (bounded_residue_count q M X hX).trans
      (by simpa using Nat.mul_le_mul_right (M/q+1) hc)
  · have h : X = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    simp [h]

end E13Palomar

#print axioms E13Palomar.lcm_doubles
#print axioms E13Palomar.suffix_lcm_step
#print axioms E13Palomar.doubling_chain
#print axioms E13Palomar.single_residue_bound
