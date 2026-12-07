module

public import ModularBridge

@[expose] public section

open scoped Pointwise

namespace E13Palomar

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Iterated periodic Kneser directly in the ambient group.
Saturating every prefix by the final stabilizer makes every prefix
have exactly that stabilizer. Avoids a separate quotient construction
for the first inequality of Paper 1, T1, equation (1). -/
theorem saturated_growth (C : Finset G) (hC : C.Nonempty) (r : ℕ) :
    let H := (repeatedSum C r).addStab
    r*(C+H).card+H.card ≤ (repeatedSum C r).card+r*H.card := by
  let H := (repeatedSum C r).addStab
  let S : ℕ → Finset G := fun j => repeatedSum C j+H
  change r*(C+H).card+H.card ≤ (repeatedSum C r).card+r*H.card
  have hH : H.Nonempty := (repeatedSum_nonempty C hC r).addStab
  have hHid : H+H = H := Finset.addStab_add_addStab _
  have hne (j : ℕ) : (S j).Nonempty :=
    (repeatedSum_nonempty C hC j).add hH
  have hSat (j : ℕ) : S j+H = S j := by
    change (repeatedSum C j+H)+H = repeatedSum C j+H
    rw [add_assoc, hHid]
  have hstep (j : ℕ) : S (j+1) = S j+C := by
    change (repeatedSum C j+C)+H = (repeatedSum C j+H)+C
    ac_rfl
  have hperiod (j : ℕ) : H ⊆ (S j).addStab := by
    intro x hx
    apply (Finset.mem_addStab' (hne j)).mpr
    intro b hb
    change x+b ∈ S j
    have hmem : x+b ∈ S j+H :=
      Finset.mem_add.mpr ⟨b,hb,x,hx,add_comm _ _⟩
    rw [hSat j] at hmem
    exact hmem
  have hmono (j : ℕ) : (S j).addStab ⊆ (S (j+1)).addStab := by
    rw [hstep]
    exact Finset.subset_addStab_add_left hC
  have hchain (j k : ℕ) : (S j).addStab ⊆ (S (j+k)).addStab := by
    induction k with
    | zero => exact Finset.Subset.rfl
    | succ k ih => exact ih.trans (hmono (j+k))
  have hfinal : S r = repeatedSum C r := Finset.add_addStab _
  have hstab (j : ℕ) (hj : j ≤ r) : (S j).addStab = H := by
    apply Finset.Subset.antisymm
    · have hh := hchain j (r-j)
      have he : j+(r-j)=r := by omega
      rw [he,hfinal] at hh
      exact hh
    · exact hperiod j
  have hbound (j : ℕ) (hj : j ≤ r) :
      j*(C+H).card+H.card ≤ (S j).card+j*H.card := by
    induction j with
    | zero => simp [S,repeatedSum]
    | succ j ih =>
        have hk := Finset.add_kneser (S j) C
        rw [← hstep j, hstab (j+1) hj, hSat j] at hk
        have hb := ih (by omega)
        simp only [Nat.add_mul, Nat.one_mul]
        omega
  rw [← hfinal]
  exact hbound r le_rfl

/-- The missing zero coset consumes at least one stabilizer's worth
of elements, giving the exact periodic estimate with no quotient types. -/
theorem periodic_zero_free_bound [Fintype G] (C : Finset G)
    (hC : C.Nonempty) (n : ℕ)
    (hzero : (0 : G) ∉ repeatedSum C (n+2)) :
    let H := (repeatedSum C (n+2)).addStab
    (n+2)*(C+H).card ≤ Fintype.card G+n*H.card := by
  let R := repeatedSum C (n+2)
  let H := R.addStab
  change (n+2)*(C+H).card ≤ Fintype.card G+n*H.card
  have hne : R.Nonempty := repeatedSum_nonempty C hC _
  have hdis : Disjoint R H := by
    apply Finset.disjoint_left.mpr
    intro x hxR hxH
    let K : AddSubgroup G := AddAction.stabilizer G (R : Set G)
    have hcoe : (H : Set G) = (K : Set G) := Finset.coe_addStab hne
    have hxK : x ∈ K := by
      change x ∈ (K : Set G)
      rw [← hcoe]
      exact hxH
    have hneg : -x ∈ H := by
      change -x ∈ (H : Set G)
      rw [hcoe]
      exact K.neg_mem hxK
    have h0 : (0 : G) ∈ R+H :=
      Finset.mem_add.mpr ⟨x,hxR,-x,hneg,add_neg_cancel _⟩
    rw [show R+H=R from Finset.add_addStab _] at h0
    exact hzero h0
  have hu := Finset.card_le_card (Finset.subset_univ (R ∪ H))
  rw [Finset.card_union_of_disjoint hdis, Finset.card_univ] at hu
  have hk := saturated_growth C hC (n+2)
  change (n+2)*(C+H).card+H.card ≤ R.card+(n+2)*H.card at hk
  simp only [Nat.add_mul] at hk ⊢
  omega

theorem periodic_zero_free_card [Fintype G] (C : Finset G)
    (hC : C.Nonempty) (n : ℕ)
    (hzero : (0 : G) ∉ repeatedSum C (n+2)) :
    let H := (repeatedSum C (n+2)).addStab
    (n+2)*C.card ≤ Fintype.card G+n*H.card := by
  let H := (repeatedSum C (n+2)).addStab
  change (n+2)*C.card ≤ Fintype.card G+n*H.card
  have h0 : (0 : G) ∈ H :=
    Finset.zero_mem_addStab.mpr (repeatedSum_nonempty C hC _)
  have hsub : C ⊆ C+H := by
    intro x hx
    exact Finset.mem_add.mpr ⟨x,hx,0,h0,add_zero _⟩
  exact (Nat.mul_le_mul_left _ (Finset.card_le_card hsub)).trans
    (periodic_zero_free_bound C hC n hzero)

/-- First inequality of equation (1), for any upper-half pivot.
All assumptions are directly inherited from the original set. -/
theorem pivot_card_bound (n a M : ℕ) (A X : Finset ℕ)
    (hA : Pr (n+2) A) (ha : a ∈ A) (hpos : 0 < a)
    (hM : M < 2*a) (hX : ∀ x ∈ X, x ∈ A ∧ a < x ∧ x ≤ M)
    (hne : X.Nonempty) :
    let C := X.image (fun x : ℕ => (x : ZMod a))
    let H := (repeatedSum C (n+2)).addStab
    (n+2)*X.card ≤ a+n*H.card := by
  let _ : NeZero a := ⟨Nat.ne_of_gt hpos⟩
  let C := X.image (fun x : ℕ => (x : ZMod a))
  let H := (repeatedSum C (n+2)).addStab
  change (n+2)*X.card ≤ a+n*H.card
  have hC : C.Nonempty := hne.image _
  have hz : (0 : ZMod a) ∉ repeatedSum C (n+2) :=
    pivot_zero_free (n+2) a A X hA ha (fun x hx => ⟨(hX x hx).1,(hX x hx).2.1⟩)
  have hc : C.card = X.card :=
    upper_half_residue_card a M X hM (fun x hx => (hX x hx).2)
  have hk := periodic_zero_free_card C hC n hz
  change (n+2)*C.card ≤ Fintype.card (ZMod a)+n*H.card at hk
  rw [ZMod.card, hc] at hk
  exact hk

end E13Palomar

#print axioms E13Palomar.saturated_growth
#print axioms E13Palomar.periodic_zero_free_bound
#print axioms E13Palomar.periodic_zero_free_card
#print axioms E13Palomar.pivot_card_bound
