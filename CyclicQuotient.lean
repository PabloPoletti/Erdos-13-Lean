module

public import PeriodicKneser
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

@[expose] public section

open scoped Pointwise

namespace E13Palomar

/-- The canonical quotient map on natural-number representatives has
exactly the congruence relation modulo the cardinality of the quotient.
The generator used is the image of 1, not an arbitrary generator. -/
theorem cyclic_quotient_nat_eq (a : ℕ) (K : AddSubgroup (ZMod a))
    (x y : ℕ) :
    QuotientAddGroup.mk' K (x : ZMod a) =
      QuotientAddGroup.mk' K (y : ZMod a) ↔
    x % Nat.card (ZMod a ⧸ K) = y % Nat.card (ZMod a ⧸ K) := by
  let π := QuotientAddGroup.mk' K
  let q := Nat.card (ZMod a ⧸ K)
  let g := π 1
  have hg : ∀ v : ZMod a ⧸ K, v ∈ AddSubgroup.zmultiples g := by
    intro v
    obtain ⟨w, hw⟩ := QuotientAddGroup.mk'_surjective K v
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective w
    refine ⟨z, ?_⟩
    change z • (π 1) = v
    rw [← map_zsmul]
    simpa [zsmul_one, hz, π] using hw
  let e : ZMod q ≃+ (ZMod a ⧸ K) := zmodAddEquivOfGenerator hg rfl
  have he (t : ℕ) : e (t : ZMod q) = π (t : ZMod a) := by
    have h := zmodAddEquivOfGenerator_apply_intCast hg (rfl : Nat.card (ZMod a ⧸ K) = q) (t : ℤ)
    change e ((t : ℤ) : ZMod q) = (t : ℤ) • π 1 at h
    rw [← map_zsmul] at h
    simpa [zsmul_one] using h
  change π (x : ZMod a) = π (y : ZMod a) ↔ x % q = y % q
  rw [← he x, ← he y, e.injective.eq_iff]
  exact ZMod.natCast_eq_natCast_iff' x y q

/-- Both inequalities of equation (1), in integer form, with actual
occupied-class count c, and q the index of the final stabilizer.
The paper's floor bound follows from r*c <= q+r-2. -/
theorem pivot_quotient_bounds (n a M : ℕ) (A X : Finset ℕ)
    (hA : Pr (n+2) A) (ha : a ∈ A) (hpos : 0 < a)
    (hM : M < 2*a) (hX : ∀ x ∈ X, x ∈ A ∧ a < x ∧ x ≤ M)
    (hne : X.Nonempty) :
    ∃ q h c : ℕ, 2 ≤ q ∧ 0 < h ∧ a = q*h ∧
      0 < c ∧ (n+2)*c ≤ q+n ∧
      (n+2)*X.card ≤ a+n*h ∧
      X.card ≤ c*((M-a)/q+1) ∧
      (c = 1 → ∀ x ∈ X, ∀ y ∈ X, x%q = y%q) ∧
      (∀ x ∈ X, ¬ q ∣ x) := by
  classical
  let _ : NeZero a := ⟨Nat.ne_of_gt hpos⟩
  let C := X.image (fun x : ℕ => (x : ZMod a))
  let R := repeatedSum C (n+2)
  let H := R.addStab
  let K : AddSubgroup (ZMod a) := AddAction.stabilizer (ZMod a) (R : Set (ZMod a))
  let π := QuotientAddGroup.mk' K
  let q := Nat.card (ZMod a ⧸ K)
  let h := H.card
  let Y := C.image (fun x => π x)
  let c := Y.card
  have hC : C.Nonempty := hne.image _
  have hR : R.Nonempty := repeatedSum_nonempty C hC _
  have hz : (0 : ZMod a) ∉ R :=
    pivot_zero_free (n+2) a A X hA ha (fun x hx => ⟨(hX x hx).1,(hX x hx).2.1⟩)
  have hH : H.Nonempty := hR.addStab
  have hp : 0 < h := Finset.card_pos.mpr hH
  have hY : Y.Nonempty := hC.image _
  have hc : 0 < c := Finset.card_pos.mpr hY
  have hcoe : (H : Set (ZMod a)) = (K : Set (ZMod a)) :=
    Finset.coe_addStab hR
  have htype : ↥K = ↥H := by
    rw [← SetLike.coe_sort_coe, ← hcoe, Finset.coe_sort_coe]
  have hKcard : Nat.card K = h := by
    rw [htype, Nat.card_eq_fintype_card, Fintype.card_coe]
  have haqh : a = q*h := by
    have he := K.card_eq_card_quotient_mul_card_addSubgroup
    rw [Nat.card_eq_fintype_card, ZMod.card, hKcard] at he
    exact he
  have hsat : h*c = (C+H).card := by
    exact Finset.card_addStab_add_card_image_coe' C R
  have hperiod := periodic_zero_free_bound C hC n hz
  change (n+2)*(C+H).card ≤ Fintype.card (ZMod a)+n*h at hperiod
  rw [ZMod.card, ← hsat, haqh] at hperiod
  have hcancel : ((n+2)*c)*h ≤ (q+n)*h := by
    calc
      ((n+2)*c)*h = (n+2)*(h*c) := by ac_rfl
      _ ≤ q*h+n*h := hperiod
      _ = (q+n)*h := (Nat.add_mul _ _ _).symm
  have hcineq := Nat.le_of_mul_le_mul_right hcancel hp
  have hq2 : 2 ≤ q := by
    have hh := Nat.mul_le_mul_left (n+2) (show 1 ≤ c by omega)
    rw [Nat.mul_one] at hh
    omega
  have hcastCard := pivot_card_bound n a M A X hA ha hpos hM hX hne
  change (n+2)*X.card ≤ a+n*h at hcastCard
  have hshift (x : ℕ) (hx : x ∈ X) : π ((x-a : ℕ) : ZMod a) = π (x : ZMod a) := by
    rw [Nat.cast_sub (Nat.le_of_lt (hX x hx).2.1)]
    simp
  have hyMem (x : ℕ) (hx : x ∈ X) : π (x : ZMod a) ∈ Y :=
    Finset.mem_image.mpr ⟨(x : ZMod a), Finset.mem_image.mpr ⟨x,hx,rfl⟩,rfl⟩
  have hcount := Finset.card_le_card_of_injOn
    (s := X) (t := Y.product (Finset.range ((M-a)/q+1)))
    (fun x => (π (x : ZMod a), (x-a)/q))
    (by
      intro x hx
      apply Finset.mem_product.mpr
      exact ⟨hyMem x hx, Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le_sub_right (hX x hx).2.2 a)))⟩)
    (by
      intro x hx y hy he
      have hm := congrArg Prod.fst he
      have hd := congrArg Prod.snd he
      change π (x : ZMod a) = π (y : ZMod a) at hm
      change (x-a)/q = (y-a)/q at hd
      have hm' : π ((x-a : ℕ) : ZMod a) = π ((y-a : ℕ) : ZMod a) := by
        rw [hshift x hx,hshift y hy]
        exact hm
      have hr := (cyclic_quotient_nat_eq a K (x-a) (y-a)).mp hm'
      change (x-a)%q = (y-a)%q at hr
      have he' : x-a = y-a := by
        calc
          x-a = (x-a)%q + q*((x-a)/q) := (Nat.mod_add_div _ _).symm
          _ = (y-a)%q + q*((y-a)/q) := by rw [hr,hd]
          _ = y-a := Nat.mod_add_div _ _
      have hx' := (hX x hx).2.1
      have hy' := (hX y hy).2.1
      omega)
  have hprod : (Y.product (Finset.range ((M-a)/q+1))).card = c*((M-a)/q+1) := by
    calc
      _ = Y.card * (Finset.range ((M-a)/q+1)).card := Finset.card_product _ _
      _ = _ := by rw [Finset.card_range]
  rw [hprod] at hcount
  refine ⟨q,h,c,hq2,hp,haqh,hc,hcineq,hcastCard,hcount,?_,?_⟩
  · intro hc1 x hx y hy
    have hy1 : Y.card = 1 := hc1
    obtain ⟨z,hz'⟩ := Finset.card_eq_one.mp hy1
    have hpx := hyMem x hx
    have hpy := hyMem y hy
    rw [hz',Finset.mem_singleton] at hpx hpy
    exact (cyclic_quotient_nat_eq a K x y).mp (hpx.trans hpy.symm)
  · intro x hx hd
    have hπ : π (x : ZMod a) = π (0 : ZMod a) := by
      have he : x % Nat.card (ZMod a ⧸ K) = 0 % Nat.card (ZMod a ⧸ K) := by
        change x%q = 0%q
        simp [Nat.mod_eq_zero_of_dvd hd]
      have hh := (cyclic_quotient_nat_eq a K x 0).mpr he
      simpa [π] using hh
    have hk : (x : ZMod a) ∈ K := by
      have he : π (x : ZMod a) = 0 := by simpa using hπ
      have hm : (x : ZMod a) ∈ π.ker := he
      rwa [show π.ker = K from QuotientAddGroup.ker_mk' K] at hm
    have hrep : ((n+2 : ℕ) • (x : ZMod a)) ∈ R := by
      apply (repeatedSum_mem_iff _ _ _).mpr
      refine ⟨fun _ => (x : ZMod a), fun _ => Finset.mem_image.mpr ⟨x,hx,rfl⟩, ?_⟩
      simp
    have hmul : ((n+2 : ℕ) • (x : ZMod a)) ∈ K := K.nsmul_mem hk _
    have hn : -((n+2 : ℕ) • (x : ZMod a)) ∈ H := by
      change _ ∈ (H : Set (ZMod a))
      rw [hcoe]
      exact K.neg_mem hmul
    have h0 : (0 : ZMod a) ∈ R+H := Finset.mem_add.mpr ⟨_,hrep,_,hn,add_neg_cancel _⟩
    rw [show R+H=R from Finset.add_addStab _] at h0
    exact hz h0

end E13Palomar

#print axioms E13Palomar.cyclic_quotient_nat_eq
#print axioms E13Palomar.pivot_quotient_bounds
