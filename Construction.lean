module

public import Lean
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Card

@[expose] public section

open scoped BigOperators

namespace E13Palomar

/-- Exact arity, repetitions permitted.  No injectivity requirement on b. -/
def Pr (r : ℕ) (A : Finset ℕ) : Prop :=
  ∀ x ∈ A, ∀ b : Fin r → ℕ,
    (∀ i, b i ∈ A) → (∀ i, x < b i) →
      ¬ x ∣ ∑ i, b i

theorem pr_mono {r : ℕ} {A B : Finset ℕ} (hBA : B ⊆ A)
    (hA : Pr r A) : Pr r B := by
  intro x hx b hb hgt
  exact hA x (hBA hx) b (fun i => hBA (hb i)) hgt

/-- Between successive multiples there cannot be a divisible integer. -/
theorem no_dvd_between (x r s : ℕ) (hlo : r*x < s)
    (hhi : s < (r+1)*x) : ¬ x ∣ s := by
  rintro ⟨k, hk⟩
  by_cases h : k ≤ r
  · have he : x*k ≤ x*r := Nat.mul_le_mul_left x h
    rw [Nat.mul_comm x r] at he
    omega
  · have he : x*(r+1) ≤ x*k := Nat.mul_le_mul_left x (by omega)
    rw [Nat.mul_comm x (r+1)] at he
    omega

/-- All members above r M/(r+1) are safe, for every positive arity. -/
theorem pr_of_top_window (r M : ℕ) (A : Finset ℕ) (hr : 0 < r)
    (hA : ∀ x ∈ A, r*M < (r+1)*x ∧ x ≤ M) : Pr r A := by
  intro x hx b hb hgt
  have hlo : r*(x+1) ≤ ∑ i, b i := by
    calc
      r*(x+1) = ∑ _i : Fin r, (x+1) := by simp
      _ ≤ ∑ i, b i := Finset.sum_le_sum (fun i _ => by have := hgt i; omega)
  have hhi : (∑ i, b i) ≤ r*M := by
    calc
      (∑ i, b i) ≤ ∑ _i : Fin r, M :=
        Finset.sum_le_sum (fun i _ => (hA (b i) (hb i)).2)
      _ = r*M := by simp
  have hstrict : r*x < r*(x+1) :=
    Nat.mul_lt_mul_of_pos_left (by omega) hr
  exact no_dvd_between x r _ (lt_of_lt_of_le hstrict hlo)
    (lt_of_le_of_lt hhi (hA x hx).1)

/-- Candidate sharp family, with the lower endpoint excluded. -/
def sharpInterval (r M : ℕ) : Finset ℕ :=
  Finset.Icc (r*M/(r+1)+1) M

theorem sharpInterval_pr (r M : ℕ) (hr : 0 < r) :
    Pr r (sharpInterval r M) := by
  apply pr_of_top_window r M _ hr
  intro x hx
  have hh := Finset.mem_Icc.mp hx
  have hd : r*M/(r+1) < x := by omega
  have hm := (Nat.div_lt_iff_lt_mul (by omega : 0 < r+1)).mp hd
  exact ⟨by simpa [Nat.mul_comm] using hm, hh.2⟩

theorem sharpInterval_card (r M : ℕ) :
    (sharpInterval r M).card = M - r*M/(r+1) := by
  simp [sharpInterval, Nat.card_Icc]

end E13Palomar

#print axioms E13Palomar.pr_mono
#print axioms E13Palomar.no_dvd_between
#print axioms E13Palomar.pr_of_top_window
#print axioms E13Palomar.sharpInterval_pr
#print axioms E13Palomar.sharpInterval_card
