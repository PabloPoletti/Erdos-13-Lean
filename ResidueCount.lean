module

public import Construction
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace E13Palomar

/-- Paper 1, T1, Step 2, with the denominator cleared.
The condition on c is slightly weaker than being the indicated floor. -/
theorem large_quotient_density (r q c : ℕ) (hr : 3 ≤ r)
    (hq : r ≤ q) (hc : r*c+2 ≤ q+r) :
    (r+2)*c ≤ 2*q := by
  by_cases h : c ≤ 1
  · have hmul := Nat.mul_le_mul_left (r+2) h
    rw [Nat.mul_one] at hmul
    omega
  · have hr2 : 2 ≤ r := by omega
    have hc2 : 2 ≤ c := by omega
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hr2
    obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hc2
    rw [hu, hv] at hc ⊢
    simp only [Nat.add_mul, Nat.mul_add] at hc ⊢
    omega

/-- A bounded interval has at most floor(L/q)+1 entries per occupied
residue class, via the injection x -> (x mod q, x div q). -/
theorem bounded_residue_count (q L : ℕ) (X : Finset ℕ)
    (hX : ∀ x ∈ X, x ≤ L) :
    X.card ≤ (X.image (fun x => x % q)).card * (L/q+1) := by
  let R := X.image (fun x => x % q)
  have h := Finset.card_le_card_of_injOn
    (s := X) (t := R.product (Finset.range (L/q+1)))
    (fun x => (x%q,x/q))
    (by
      intro x hx
      apply Finset.mem_product.mpr
      exact ⟨Finset.mem_image.mpr ⟨x,hx,rfl⟩,
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hX x hx)))⟩)
    (by
      intro x _ y _ he
      have hm := congrArg Prod.fst he
      have hd := congrArg Prod.snd he
      change x%q = y%q at hm
      change x/q = y/q at hd
      calc
        x = x%q + q*(x/q) := (Nat.mod_add_div x q).symm
        _ = y%q + q*(y/q) := by rw [hm, hd]
        _ = y := Nat.mod_add_div y q)
  have hp : (R.product (Finset.range (L/q+1))).card = R.card * (L/q+1) := by
    calc
      _ = R.card * (Finset.range (L/q+1)).card := Finset.card_product _ _
      _ = _ := by rw [Finset.card_range]
  rw [hp] at h
  exact h

/-- If all points lie strictly between a and 2a, reduction modulo a
is injective. This discharges the first cardinality identity in T1. -/
theorem upper_half_residue_card (a M : ℕ) (X : Finset ℕ)
    (hM : M < 2*a) (hX : ∀ x ∈ X, a < x ∧ x ≤ M) :
    (X.image (fun x : ℕ => (x : ZMod a))).card = X.card := by
  have hmod (x : ℕ) (hx : x ∈ X) : x%a = x-a := by
    have hlt : x-a < a := by have := hX x hx; omega
    calc
      x%a = (x-a+a)%a := by
        rw [Nat.sub_add_cancel (Nat.le_of_lt (hX x hx).1)]
      _ = x-a := by
        simp [Nat.mod_eq_of_lt hlt]
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  have hm := (ZMod.natCast_eq_natCast_iff' x y a).mp he
  rw [hmod x hx, hmod y hy] at hm
  have hx' := hX x hx
  have hy' := hX y hy
  omega

end E13Palomar

#print axioms E13Palomar.large_quotient_density
#print axioms E13Palomar.bounded_residue_count
#print axioms E13Palomar.upper_half_residue_card
