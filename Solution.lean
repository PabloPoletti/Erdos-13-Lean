module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
public import Attainment

@[expose] public section

open scoped BigOperators

namespace E13Paper1

/-- No member divides a sum of exactly r strictly larger members,
with repetitions permitted. -/
def Pr (r : ℕ) (A : Finset ℕ) : Prop :=
  ∀ x ∈ A, ∀ b : Fin r → ℕ,
    (∀ i, b i ∈ A) → (∀ i, x < b i) → ¬ x ∣ ∑ i, b i

/-- The published density premise after multiplication by the
positive denominator 2*r^2*(r+1), for r>=3. -/
def Dense (r M : ℕ) (A : Finset ℕ) : Prop :=
  2*r^2*(r+1)*A.card+M ≥ 2*r^2*M

def sharpInterval (r M : ℕ) : Finset ℕ :=
  Finset.Icc (r*M/(r+1)+1) M

/-- Paper 1, Theorem 1: location of the minimum under the density premise. -/
theorem density_gap
    (r M : ℕ) (A : Finset ℕ)
    (hr : 3 ≤ r) (hthreshold : 128*r^2*(r+1) ≤ M)
    (hmax : M ∈ A) (hA : Pr r A)
    (hupper : ∀ x ∈ A, M < 2*x ∧ x ≤ M)
    (hdense : Dense r M A) :
    ∀ x ∈ A, (r-1)*M < r*x := by
  exact E13Palomar.paper1_density_gap r M A hr hthreshold hmax hA hupper hdense

/-- Paper 1, Theorem 2, parts (1) and (3): sharp bound and stability. -/
theorem sharp_and_stability
    (r M : ℕ) (A : Finset ℕ)
    (hr : 3 ≤ r) (hthreshold : 128*r^2*(r+1) ≤ M)
    (hmax : M ∈ A) (hA : Pr r A)
    (hupper : ∀ x ∈ A, M < 2*x ∧ x ≤ M) :
    let a := A.min' ⟨M,hmax⟩
    let Q := M-r*M/(r+1)
    A.card ≤ Q ∧
      (Dense r M A → ((Finset.Icc a M : Finset ℕ) \ A).card ≤ 2*(Q-A.card)+1) := by
  exact E13Palomar.paper1_sharp_and_stability r M A hr hthreshold hmax hA hupper

/-- Paper 1, Theorem 2, part (2): exact equality classification. -/
theorem equality_classification
    (r M : ℕ) (A : Finset ℕ)
    (hr : 3 ≤ r) (hthreshold : 128*r^2*(r+1) ≤ M)
    (hmax : M ∈ A) (hA : Pr r A)
    (hupper : ∀ x ∈ A, M < 2*x ∧ x ≤ M) :
    let f := r*M/(r+1)
    A.card=M-f ↔
      A=sharpInterval r M ∨ (M%(r+1)=r ∧ A=(Finset.Icc f M).erase (M-1)) := by
  exact E13Palomar.paper1_equality r M A hr hthreshold hmax hA hupper

/-- Both classified families meet the original domain and attain the bound. -/
theorem attainment
    (r M : ℕ) (hr : 3 ≤ r)
    (hthreshold : 128*r^2*(r+1) ≤ M) :
    let f := r*M/(r+1)
    let good := fun A : Finset ℕ =>
      M ∈ A ∧ Pr r A ∧ (∀ x ∈ A, M < 2*x ∧ x ≤ M) ∧ A.card = M-f
    good (sharpInterval r M) ∧
      (M%(r+1)=r → good ((Finset.Icc f M).erase (M-1))) := by
  exact E13Palomar.paper1_attainment r M hr hthreshold

/-- Natural-number identity expressing the ceiling of M/(r+1). -/
theorem ceiling_identity
    (r M : ℕ) :
    let Q := M-r*M/(r+1)
    M ≤ (r+1)*Q ∧ Q=(M+r)/(r+1) := by
  exact E13Palomar.sharp_size_arithmetic r M

end E13Paper1

#print axioms E13Paper1.density_gap
#print axioms E13Paper1.sharp_and_stability
#print axioms E13Paper1.equality_classification
#print axioms E13Paper1.attainment
#print axioms E13Paper1.ceiling_identity
