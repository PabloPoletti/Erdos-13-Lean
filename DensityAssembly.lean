module

public import CyclicQuotient
public import LaterSuffix
public import SuffixPeel
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace E13Palomar

/-- Eliminate the floor and denominator by monotone multiplication.
This is the input to the two verified/candidate arithmetic lemmas. -/
theorem scaled_interval_bound (r q c M a s : ℕ)
    (hq : r ≤ q) (hr : 3 ≤ r)
    (hc : r*c+2 ≤ q+r)
    (hs : s ≤ c*((M-a)/q+1)) :
    (r+2)*s ≤ 2*(M-a)+(r+2)*c := by
  have hd := large_quotient_density r q c hr hq hc
  let l := (M-a)/q
  have hdiv : q*l ≤ M-a := by
    rw [Nat.mul_comm q]
    exact Nat.div_mul_le_self _ _
  calc
    (r+2)*s ≤ (r+2)*(c*(l+1)) := Nat.mul_le_mul_left _ hs
    _ = ((r+2)*c)*l+(r+2)*c := by
      rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
    _ ≤ (2*q)*l+(r+2)*c := Nat.add_le_add_right (Nat.mul_le_mul_right l hd) _
    _ = 2*(q*l)+(r+2)*c := by rw [Nat.mul_assoc]
    _ ≤ 2*(M-a)+(r+2)*c := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hdiv) _

/-- A unified local forcing lemma. The first pivot is below the
claimed density-gap threshold; later pivots inherit strict spacing.
All quotient variables are actual natural-number cardinalities. -/
theorem force_one_class (r M a s q h c : ℕ) (d : ℚ)
    (hr : 3 ≤ r) (hd : 64 ≤ d)
    (hm : (M:ℚ) = 2*(r:ℚ)^2*((r:ℚ)+1)*d)
    (ha : M < 2*a) (haM : a ≤ M)
    (hf : a=q*h) (hc0 : 0 < c)
    (hc : r*c+2 ≤ q+r)
    (hfirst : r*s ≤ a+(r-2)*h)
    (hcount : s ≤ c*((M-a)/q+1))
    (hcase :
      ((r*a+M ≤ r*M) ∧ (2*(r:ℚ)^2-1)*d ≤ (s:ℚ)+1) ∨
      ((2*s ≤ M-a) ∧ (2*(r:ℚ)^2-1)*d ≤ (s:ℚ)+(r:ℚ))) :
    c = 1 := by
  have hsmall : q < r := by
    by_contra hnot
    have hq : r ≤ q := by omega
    have hsecond := scaled_interval_bound r q c M a s hq hr hc hcount
    have hrQ : (3:ℚ) ≤ (r:ℚ) := by exact_mod_cast hr
    have hqQ : (r:ℚ) ≤ (q:ℚ) := by exact_mod_cast hq
    have haM_Q : (a:ℚ) ≤ (M:ℚ) := by exact_mod_cast haM
    have haQ' : (M:ℚ) < 2*(a:ℚ) := by exact_mod_cast ha
    have haQ : (M:ℚ)/2 < (a:ℚ) := by linarith only [haQ']
    have hfQ : (a:ℚ) = (q:ℚ)*(h:ℚ) := by exact_mod_cast hf
    have hcQ' : (r:ℚ)*(c:ℚ)+2 ≤ (q:ℚ)+(r:ℚ) := by exact_mod_cast hc
    have hcQ : (r:ℚ)*(c:ℚ) ≤ (q:ℚ)+(r:ℚ)-2 := by linarith only [hcQ']
    have hfirstQ : (r:ℚ)*(s:ℚ) ≤ (a:ℚ)+((r:ℚ)-2)*(h:ℚ) := by
      have hh : ((r*s:ℕ):ℚ) ≤ ((a+(r-2)*h:ℕ):ℚ) := by exact_mod_cast hfirst
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (show 2 ≤ r by omega), Nat.cast_ofNat] using hh
    have hsecondQ : ((r:ℚ)+2)*(s:ℚ) ≤ 2*((M:ℚ)-(a:ℚ))+((r:ℚ)+2)*(c:ℚ) := by
      have hh : (((r+2)*s:ℕ):ℚ) ≤ ((2*(M-a)+(r+2)*c:ℕ):ℚ) := by exact_mod_cast hsecond
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub haM, Nat.cast_ofNat] using hh
    rcases hcase with ⟨hu,hs⟩ | ⟨hspace,hs⟩
    · have huQ' : (r:ℚ)*(a:ℚ)+(M:ℚ) ≤ (r:ℚ)*(M:ℚ) := by exact_mod_cast hu
      have huQ : (r:ℚ)*(a:ℚ) ≤ ((r:ℚ)-1)*(M:ℚ) := by nlinarith only [huQ']
      exact first_suffix_arithmetic _ _ _ _ _ _ _ _ hrQ hd hm haQ huQ hs hqQ hfQ hcQ hfirstQ hsecondQ
    · have hspaceQ : 2*(s:ℚ) ≤ (M:ℚ)-(a:ℚ) := by
        have hh : ((2*s:ℕ):ℚ) ≤ ((M-a:ℕ):ℚ) := by exact_mod_cast hspace
        simpa only [Nat.cast_mul, Nat.cast_sub haM, Nat.cast_ofNat] using hh
      exact later_suffix_arithmetic _ _ _ _ _ _ _ _ hrQ hd hm haQ haM_Q hs hspaceQ hqQ hfQ hcQ hfirstQ hsecondQ
  by_contra hnot
  have hc2 : 2 ≤ c := by omega
  have hmul := Nat.mul_le_mul_left r hc2
  rw [Nat.mul_comm r 2] at hmul
  omega

/-- The density-gap theorem in the paper's scaled mass formulation.
d=M/(2*r^2*(r+1)); the displayed threshold and density are explicit.
The proof avoids sorted suffix lists and logarithms. -/
theorem density_gap_mass (n M : ℕ) (A : Finset ℕ) (d : ℚ)
    (hn : 1 ≤ n) (hne : A.Nonempty)
    (hA : Pr (n+2) A)
    (hupper : ∀ x ∈ A, M < 2*x ∧ x ≤ M)
    (hd : 64 ≤ d)
    (hm : (M:ℚ) = 2*((n+2:ℕ):ℚ)^2*(((n+2:ℕ):ℚ)+1)*d)
    (hDense : (2*((n+2:ℕ):ℚ)^2-1)*d ≤ (A.card:ℚ)) :
    ∀ x ∈ A, (n+1)*M < (n+2)*x := by
  let r := n+2
  have hr : 3 ≤ r := by dsimp [r]; omega
  have hrQ : (3:ℚ) ≤ (r:ℚ) := by exact_mod_cast hr
  have hcoef : (r:ℚ)+2 ≤ 2*(r:ℚ)^2-1 := by
    nlinarith only [hrQ, mul_nonneg (sub_nonneg.mpr hrQ) (show 0 ≤ (r:ℚ)+1 by linarith)]
  have hmass : (r:ℚ)+2 ≤ (2*(r:ℚ)^2-1)*d := by
    have hp := mul_le_mul_of_nonneg_left (show 1 ≤ d by linarith)
      (show 0 ≤ 2*(r:ℚ)^2-1 by linarith only [hcoef,hrQ])
    nlinarith only [hp,hcoef]
  have hsizeQ : (r:ℚ)+2 ≤ (A.card:ℚ) := hmass.trans hDense
  have hsize : r+2 ≤ A.card := by exact_mod_cast hsizeQ
  let t := A.card-r
  have ht : 2 ≤ t := by dsimp [t]; omega
  have ht_eq : t+r = A.card := Nat.sub_add_cancel (by omega)
  intro x hx
  by_contra hb
  let a := A.min' hne
  let X := A.erase a
  have ha : a ∈ A := Finset.min'_mem _ _
  have hax : a ≤ x := Finset.min'_le _ _ hx
  have hbad : r*a+M ≤ r*M := by
    have hbad' : (n+2)*x ≤ (n+1)*M := by omega
    have hh := (Nat.mul_le_mul_left r hax).trans hbad'
    dsimp [r] at hh ⊢
    simp only [Nat.add_mul, Nat.one_mul] at hh ⊢
    omega
  have hXc : X.card+1=A.card := by
    dsimp [X]
    rw [Finset.card_erase_of_mem ha]
    omega
  have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
  have hXsub : X ⊆ A := Finset.erase_subset _ _
  have hX (z : ℕ) (hz : z ∈ X) : z ∈ A ∧ a < z ∧ z ≤ M := by
    have hza := Finset.min'_lt_of_mem_erase_min' A hne hz
    exact ⟨hXsub hz,hza,(hupper z (hXsub hz)).2⟩
  obtain ⟨q,h,c,hq,_,hfac,hc,hci,hfirst,hcount,hsingle,_⟩ :=
    pivot_quotient_bounds n a M A X hA ha (by have := (hupper a ha).1; omega)
      (hupper a ha).1 hX hXne
  have hXdense : (2*(r:ℚ)^2-1)*d ≤ (X.card:ℚ)+1 := by
    have he : (X.card:ℚ)+1=(A.card:ℚ) := by exact_mod_cast hXc
    rw [he]
    exact hDense
  have hc1 : c=1 :=
    force_one_class r M a X.card q h c d hr hd hm (hupper a ha).1 (hupper a ha).2
      hfac hc (by dsimp [r]; omega) (by simpa [r] using hfirst) hcount
      (Or.inl ⟨hbad,hXdense⟩)
  have hXres : ∀ z ∈ X, ∀ w ∈ X, z ≡ w [MOD q] := hsingle hc1
  have hstep (B : Finset ℕ) (L : ℕ) (hBA : B ⊆ A)
      (hBc : t < B.card) (hL : 2 ≤ L)
      (hBres : ∀ z ∈ B, ∀ w ∈ B, z ≡ w [MOD L]) :
      ∃ D : Finset ℕ, ∃ p : ℕ, D ⊆ B ∧ D.card+1=B.card ∧
        2*L ≤ p ∧ (∀ z ∈ D, ∀ w ∈ D, z ≡ w [MOD p]) := by
    have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
    let b := B.min' hBne
    let D := B.erase b
    have hbB : b ∈ B := Finset.min'_mem _ _
    have hbA := hBA hbB
    have hDsub : D ⊆ B := Finset.erase_subset _ _
    have hDc : D.card+1=B.card := by
      dsimp [D]
      rw [Finset.card_erase_of_mem hbB]
      omega
    have hDne : D.Nonempty := Finset.card_pos.mp (by omega)
    have hD (z : ℕ) (hz : z ∈ D) : z ∈ A ∧ b < z ∧ z ≤ M :=
      ⟨hBA (hDsub hz),Finset.min'_lt_of_mem_erase_min' B hBne hz,(hupper z (hBA (hDsub hz))).2⟩
    have hold (z : ℕ) (hz : z ∈ D) : b ≡ z [MOD L] := hBres b hbB z (hDsub hz)
    have hspace := strict_residue_spacing L b M D (fun z hz => (hD z hz).2) hold
    have hspace2 : 2*D.card ≤ M-b := (Nat.mul_le_mul_right D.card hL).trans hspace
    obtain ⟨q',h',c',hq',_,hfac',hc',hci',hfirst',hcount',hsingle',hzero'⟩ :=
      pivot_quotient_bounds n b M A D hA hbA (by have := (hupper b hbA).1; omega)
        (hupper b hbA).1 hD hDne
    have hden : (2*(r:ℚ)^2-1)*d ≤ (D.card:ℚ)+(r:ℚ) := by
      have hn' : A.card ≤ D.card+r := by omega
      exact hDense.trans (by exact_mod_cast hn')
    have hc'1 : c'=1 :=
      force_one_class r M b D.card q' h' c' d hr hd hm (hupper b hbA).1 (hupper b hbA).2
        hfac' hc' (by dsimp [r]; omega) (by simpa [r] using hfirst') hcount'
        (Or.inr ⟨hspace2,hden⟩)
    obtain ⟨hp,hres⟩ := suffix_lcm_step L q' b D (by omega) (by omega)
      ⟨h',hfac'⟩ hDne hold hzero' (hsingle' hc'1)
    exact ⟨D,Nat.lcm L q',hDsub,hDc,hp,hres⟩
  obtain ⟨B,p,hBX,hBc,hp,hres⟩ :=
    peel_common_residue A X t (r-1) q hXsub hq (by omega) hXres hstep
  have hpR : r+1 ≤ p := by omega
  have hBA := hBX.trans hXsub
  have hBupper := upper_half_single_residue M p B (fun z hz => hupper z (hBA hz)) hres
  have hdiv : p*((M-(M/2+1))/p) ≤ M-(M/2+1) := by
    rw [Nat.mul_comm p]
    exact Nat.div_mul_le_self _ _
  have hBmul : p*(B.card-1) ≤ M-(M/2+1) :=
    (Nat.mul_le_mul_left p (show B.card-1 ≤ (M-(M/2+1))/p by omega)).trans hdiv
  have hBmul' : (r+1)*(B.card-1) ≤ M-(M/2+1) :=
    (Nat.mul_le_mul_right (B.card-1) hpR).trans hBmul
  have hfinal : 2*(r+1)*(B.card-1) ≤ M := by
    have hh := Nat.mul_le_mul_left 2 hBmul'
    rw [← Nat.mul_assoc] at hh
    omega
  have hBpos : 1 ≤ B.card := by omega
  have hfinalQ : 2*((r:ℚ)+1)*((B.card:ℚ)-1) ≤ (M:ℚ) := by
    have hh : ((2*(r+1)*(B.card-1):ℕ):ℚ) ≤ (M:ℚ) := by exact_mod_cast hfinal
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub hBpos,Nat.cast_ofNat,Nat.cast_one] using hh
  have hden : (2*(r:ℚ)^2-1)*d ≤ (B.card:ℚ)+(r:ℚ) := by
    have he : A.card ≤ B.card+r := by omega
    exact hDense.trans (by exact_mod_cast he)
  exact final_suffix_arithmetic _ _ _ _ hrQ hd hm hden hfinalQ

end E13Palomar

#print axioms E13Palomar.scaled_interval_bound
#print axioms E13Palomar.force_one_class
#print axioms E13Palomar.density_gap_mass
