module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace E13Palomar

/-- Uniform two-case contradiction replacing Paper 1 T1 Step 3.
d is delta*M; M=2*r^2*(r+1)*d and d>=64 are exactly the
published threshold. c need not be integral for this contradiction.
The final input inequality is the local interval bound after applying
c/q <= 2/(r+2), which is established separately in ResidueCount. -/
theorem first_suffix_arithmetic (r M a s q h c d : ℚ)
    (hr : 3 ≤ r) (hd : 64 ≤ d)
    (hm : M = 2*r^2*(r+1)*d)
    (ha : M/2 < a)
    (hupper : r*a ≤ (r-1)*M)
    (hs : (2*r^2-1)*d ≤ s+1)
    (hq : r ≤ q)
    (hfact : a=q*h)
    (hc : r*c ≤ q+r-2)
    (hfirst : r*s ≤ a+(r-2)*h)
    (hsecond : (r+2)*s ≤ 2*(M-a)+(r+2)*c) : False := by
  have hrp : 0 < r := by linarith
  have hr0 : 0 ≤ r := le_of_lt hrp
  have hd0 : 0 ≤ d := by linarith
  have hq0 : 0 ≤ q := by linarith
  have hr2 : 0 ≤ r-2 := by linarith
  have hrp2 : 0 < r+2 := by linarith
  have hr02 : 0 ≤ r+2 := le_of_lt hrp2
  have hrsq : r+2 ≤ r^2 := by
    nlinarith only [hr, mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ r+1 by linarith)]
  have hlow : r*d ≤ (r-2)*h+r := by
    have hs1 := mul_le_mul_of_nonneg_left hs (mul_nonneg hr0 hr0)
    have hf1 := mul_le_mul_of_nonneg_left hfirst hr0
    have hu := hupper
    rw [hm] at hu
    have haux : r*(r*d) ≤ r*((r-2)*h+r) := by
      nlinarith only [hs1,hf1,hu]
    exact le_of_mul_le_mul_left haux hrp
  have hgap : r*d/2 ≤ (r-2)*h := by
    have hrd := mul_le_mul_of_nonneg_left (show 2 ≤ d by linarith) hr0
    linarith only [hlow,hrd]
  have hqbound : q ≤ 4*(r^2-1)*(r-2) := by
    have hx := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgap hq0) hr0
    have hy := mul_le_mul_of_nonneg_right hupper hr2
    rw [hm,hfact] at hy
    have hcalc : (r^2*d/2)*q ≤ (r^2*d/2)*(4*(r^2-1)*(r-2)) := by
      nlinarith only [hx,hy]
    exact le_of_mul_le_mul_left hcalc (by positivity)
  have hcm : c ≤ 4*r*(r-2) := by
    have hcalc : r*c ≤ r*(4*r*(r-2)) := by
      nlinarith only [hc,hqbound,hr2]
    exact le_of_mul_le_mul_left hcalc hrp
  have hsl := mul_le_mul_of_nonneg_left hs hr02
  by_cases high : 2*M < 3*a
  · have hu : (r+2)*s ≤ 2*M/3+(r+2)*(4*r*(r-2)) := by
      have hcc := mul_le_mul_of_nonneg_left hcm hr02
      nlinarith only [hsecond,high,hcc]
    have hcoef : (4/3:ℚ)*r^2*(r+1)+(r+2)*(2/3)*r^2 ≤ (r+2)*(2*r^2-1) := by
      nlinarith only [hrsq,sq_nonneg r]
    have hcoefD := mul_le_mul_of_nonneg_right hcoef hd0
    have hmass := mul_le_mul_of_nonneg_left hd
      (show 0 ≤ (r+2)*(2/3)*r^2 by positivity)
    have hsmall : 1+4*r*(r-2) < (128/3)*r^2 := by
      nlinarith only [hr,sq_nonneg r]
    have hsmall' := mul_lt_mul_of_pos_left hsmall hrp2
    rw [hm] at hu
    nlinarith only [hcoefD,hmass,hsmall',hsl,hu]
  · have hl : 3*a ≤ 2*M := le_of_not_gt high
    have hcoef : (17/24:ℚ)*(2*r^2*(r+1)) ≤ r*(2*r^2-1) := by
      have hp := mul_nonneg (show 0 ≤ r/12 by positivity)
        (mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ 7*r+4 by positivity))
      nlinarith only [hp]
    have hM96 : 96*r ≤ M := by
      have hmt : 128*r^2*(r+1) ≤ M := by
        rw [hm]
        have hp := mul_le_mul_of_nonneg_left hd
          (show 0 ≤ 2*r^2*(r+1) by positivity)
        nlinarith only [hp]
      have hrr : 1 ≤ r*(r+1) := by nlinarith only [sq_nonneg r,hr]
      have hrr' := mul_le_mul_of_nonneg_left hrr hr0
      nlinarith only [hmt,hrr',hr]
    have hMp : 0 < M := by linarith
    have hgap' : M/32 ≤ (r-2)*h := by
      have hcD := mul_le_mul_of_nonneg_right hcoef hd0
      have hs1 := mul_le_mul_of_nonneg_left hs hr0
      have hcD' : (17/24:ℚ)*M ≤ r*(2*r^2-1)*d := by
        rw [hm]
        nlinarith only [hcD]
      nlinarith only [hcD',hs1,hfirst,hl,hM96]
    have hqbound' : q ≤ 22*(r-2) := by
      have hx := mul_le_mul_of_nonneg_left hgap' hq0
      have hy := mul_le_mul_of_nonneg_right hl hr2
      rw [hfact] at hy
      have hp := mul_nonneg (le_of_lt hMp) hr2
      have hcalc : M*q ≤ M*(22*(r-2)) := by
        nlinarith only [hx,hy,hp]
      exact le_of_mul_le_mul_left hcalc hMp
    have hcb : c ≤ 23 := by
      have hcalc : r*c ≤ r*23 := by
        nlinarith only [hc,hqbound']
      exact le_of_mul_le_mul_left hcalc hrp
    have hu : (r+2)*s ≤ M+(r+2)*23 := by
      have hp := mul_le_mul_of_nonneg_left hcb hr02
      nlinarith only [hsecond,ha,hp]
    have hcoef' : 2*r^2*(r+1)+r^2 ≤ (r+2)*(2*r^2-1) := by
      nlinarith only [hrsq]
    have hcoefD := mul_le_mul_of_nonneg_right hcoef' hd0
    have hmass := mul_le_mul_of_nonneg_left hd (sq_nonneg r)
    have hlarge : 24*(r+2) < 64*r^2 := by nlinarith only [hrsq,hr]
    rw [hm] at hu
    nlinarith only [hcoefD,hmass,hlarge,hsl,hu]

end E13Palomar

#print axioms E13Palomar.first_suffix_arithmetic
