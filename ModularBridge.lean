module

public import IteratedKneser
public import ResidueCount
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

open scoped Pointwise BigOperators

namespace E13Palomar

/-- The iterated pointwise sumset is exactly the set of sums indexed
by Fin k, not sums of distinct elements or pointwise scalar multiplication. -/
theorem repeatedSum_mem_iff {G : Type*} [AddCommGroup G] [DecidableEq G]
    (C : Finset G) (k : ℕ) (z : G) :
    z ∈ repeatedSum C k ↔ ∃ b : Fin k → G,
      (∀ i, b i ∈ C) ∧ (∑ i, b i) = z := by
  induction k generalizing z with
  | zero =>
      constructor
      · intro hz
        have he : z = 0 := by simpa [repeatedSum] using hz
        refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
        simpa using he.symm
      · rintro ⟨b, _, hs⟩
        simpa [repeatedSum] using hs.symm
  | succ k ih =>
      change z ∈ repeatedSum C k + C ↔ _
      constructor
      · intro hz
        obtain ⟨u,hu,v,hv,huv⟩ := Finset.mem_add.mp hz
        obtain ⟨b,hb,hs⟩ := (ih u).mp hu
        refine ⟨Fin.cons v b, ?_, ?_⟩
        · intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa using hv
          · simpa using hb j
        · rw [Fin.sum_univ_succ]
          simpa [hs, add_comm] using huv
      · rintro ⟨b,hb,hs⟩
        refine Finset.mem_add.mpr ⟨∑ j : Fin k, b j.succ, ?_, b 0, hb 0, ?_⟩
        · exact (ih _).mpr ⟨fun j => b j.succ, fun j => hb j.succ, rfl⟩
        · rw [Fin.sum_univ_succ] at hs
          exact (add_comm _ _).trans hs

/-- A pivot with property Pr excludes zero from the r-fold sumset of
its strictly larger suffix, even with repeated summands. -/
theorem pivot_zero_free (r a : ℕ) (A X : Finset ℕ)
    (hA : Pr r A) (ha : a ∈ A)
    (hX : ∀ x ∈ X, x ∈ A ∧ a < x) :
    (0 : ZMod a) ∉ repeatedSum (X.image (fun x : ℕ => (x : ZMod a))) r := by
  classical
  intro hz
  obtain ⟨b,hb,hs⟩ := (repeatedSum_mem_iff _ _ _).mp hz
  have hlift : ∀ i, ∃ x ∈ X, (x : ZMod a) = b i :=
    fun i => Finset.mem_image.mp (hb i)
  let x : Fin r → ℕ := fun i => Classical.choose (hlift i)
  have hx (i : Fin r) : x i ∈ X := (Classical.choose_spec (hlift i)).1
  have hc (i : Fin r) : (x i : ZMod a) = b i := (Classical.choose_spec (hlift i)).2
  have hsum : ((∑ i, x i : ℕ) : ZMod a) = 0 := by
    rw [Nat.cast_sum]
    simp_rw [hc]
    exact hs
  exact hA a ha x (fun i => (hX _ (hx i)).1)
    (fun i => (hX _ (hx i)).2) ((ZMod.natCast_eq_zero_iff _ _).mp hsum)

end E13Palomar

#print axioms E13Palomar.repeatedSum_mem_iff
#print axioms E13Palomar.pivot_zero_free
