module

public import Construction

@[expose] public section
open scoped BigOperators

namespace E13Palomar

/-- With M-1 absent, a sum of r entries at most M cannot be r*M-1. -/
theorem deficit_not_one (r M : ℕ) (b : Fin r → ℕ)
    (hM : ∀ i, b i ≤ M) (hmiss : ∀ i, b i ≠ M-1) :
    (∑ i, b i)+1 ≠ r*M := by
  intro he
  have hsum : (∑ i, (M-b i))+(∑ i, b i)=r*M := by
    rw [← Finset.sum_add_distrib]
    calc
      (∑ i : Fin r, ((M-b i)+b i)) = ∑ _i : Fin r, M :=
        Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (hM i))
      _ = r*M := by simp
  have h1 : (∑ i, (M-b i))=1 := by omega
  have hz (i : Fin r) : M-b i=0 := by
    have hle : M-b i ≤ ∑ j, (M-b j) :=
      Finset.single_le_sum (f := fun j : Fin r => M-b j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hh := hM i
    have hn := hmiss i
    omega
  have hs0 : (∑ i, (M-b i))=0 := by simp [hz]
  omega

/-- Exceptional extremizer is admissible. The identity
r*M=(r+1)*f+1 is the exceptional remainder condition. -/
theorem exceptional_interval_pr (r M f : ℕ) (hr : 0 < r) (hf : 1 < f)
    (hrem : r*M=(r+1)*f+1) :
    Pr r ((Finset.Icc f M).erase (M-1)) := by
  intro x hx b hb hgt
  have hxb := Finset.mem_Icc.mp (Finset.mem_erase.mp hx).2
  have hbM (i : Fin r) : b i ≤ M :=
    (Finset.mem_Icc.mp (Finset.mem_erase.mp (hb i)).2).2
  have hbmiss (i : Fin r) : b i ≠ M-1 := (Finset.mem_erase.mp (hb i)).1
  have hlo' : r*(x+1) ≤ ∑ i, b i := by
    calc
      r*(x+1) = ∑ _i : Fin r, (x+1) := by simp
      _ ≤ ∑ i, b i := Finset.sum_le_sum (fun i _ => by have := hgt i; omega)
  have hhi : (∑ i, b i) ≤ r*M := by
    calc
      (∑ i, b i) ≤ ∑ _i : Fin r, M := Finset.sum_le_sum (fun i _ => hbM i)
      _ = r*M := by simp
  have hlo : r*x < ∑ i, b i :=
    (Nat.mul_lt_mul_of_pos_left (by omega) hr).trans_le hlo'
  by_cases he : x=f
  · subst x
    have hn := deficit_not_one r M b hbM hbmiss
    have hneq : (∑ i, b i) ≠ (r+1)*f := by omega
    rcases lt_or_gt_of_ne hneq with h | h
    · exact no_dvd_between f r _ hlo h
    · have ht : (∑ i, b i) < (r+2)*f := by
        simp only [Nat.add_mul, Nat.one_mul] at hrem h ⊢
        omega
      exact no_dvd_between f (r+1) _ h ht
  · have hle : f+1 ≤ x := by omega
    have hp := Nat.mul_le_mul_left (r+1) hle
    have he' : (r+1)*(f+1)=(r+1)*f+(r+1) := by rw [Nat.mul_add,Nat.mul_one]
    have ht : (∑ i, b i) < (r+1)*x := by omega
    exact no_dvd_between x r _ hlo ht

theorem exceptional_interval_card (f M : ℕ) (h : f < M) :
    ((Finset.Icc f M).erase (M-1)).card = M-f := by
  have hm : M-1 ∈ Finset.Icc f M := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  rw [Finset.card_erase_of_mem hm,Nat.card_Icc]
  omega

end E13Palomar

#print axioms E13Palomar.deficit_not_one
#print axioms E13Palomar.exceptional_interval_pr
#print axioms E13Palomar.exceptional_interval_card
