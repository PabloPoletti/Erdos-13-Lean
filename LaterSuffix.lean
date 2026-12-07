module

public import FirstSuffix

@[expose] public section

namespace E13Palomar

/-- Paper 1 T1 Step 4: a later suffix already lies in one residue class,
so 2*s <= M-a. This forces its new quotient modulus below r.
No integrality of the rational variables is needed. -/
theorem later_suffix_arithmetic (r M a s q h c d : ℚ)
    (hr : 3 ≤ r) (hd : 64 ≤ d)
    (hm : M = 2*r^2*(r+1)*d)
    (ha : M/2 < a) (haM : a ≤ M)
    (hs : (2*r^2-1)*d ≤ s+r)
    (hspace : 2*s ≤ M-a)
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
  have hcoef : 2*r^2*(r+1)+r^2 ≤ (r+2)*(2*r^2-1) := by
    nlinarith only [hrsq]
  have hcoefD := mul_le_mul_of_nonneg_right hcoef hd0
  have hsD := mul_le_mul_of_nonneg_left hs hr02
  have hmass := mul_le_mul_of_nonneg_left hd (sq_nonneg r)
  have hsmall : (r+2)*r ≤ r^2*d/2 := by
    have hh := mul_le_mul_of_nonneg_right (show r+2 ≤ 2*r by linarith) hr0
    nlinarith only [hh,hmass,sq_nonneg r]
  have hgap : r^2*d/2 ≤ (r-2)*h := by
    nlinarith only [hcoefD,hsD,hsmall,hspace,hfirst,hm]
  have hqbound : q ≤ 4*(r+1)*(r-2) := by
    have hx := mul_le_mul_of_nonneg_left hgap hq0
    have hy := mul_le_mul_of_nonneg_right haM hr2
    rw [hfact,hm] at hy
    have he : (r^2*d/2)*q ≤ (r^2*d/2)*(4*(r+1)*(r-2)) := by
      nlinarith only [hx,hy]
    exact le_of_mul_le_mul_left he (by positivity)
  have hcb : c ≤ 4*r := by
    have he : r*c ≤ r*(4*r) := by
      nlinarith only [hc,hqbound,hr]
    exact le_of_mul_le_mul_left he hrp
  have hu : (r+2)*s ≤ M+(r+2)*(4*r) := by
    have hcc := mul_le_mul_of_nonneg_left hcb hr02
    nlinarith only [hsecond,ha,hcc]
  have hsmall' : (r+2)*(5*r) < 64*r^2 := by
    have hh := mul_le_mul_of_nonneg_right (show r+2 ≤ 2*r by linarith) hr0
    nlinarith only [hh,show 0 < r^2 by positivity]
  rw [hm] at hu
  nlinarith only [hcoefD,hmass,hsmall',hsD,hu,hm]

/-- Final density contradiction: at most r elements have been
removed, but the remaining upper-half set has modulus at least r+1.
The latter gives 2(r+1)(s-1)<=M. -/
theorem final_suffix_arithmetic (r M s d : ℚ)
    (hr : 3 ≤ r) (hd : 64 ≤ d)
    (hm : M = 2*r^2*(r+1)*d)
    (hs : (2*r^2-1)*d ≤ s+r)
    (hu : 2*(r+1)*(s-1) ≤ M) : False := by
  have hp : 0 < 2*(r+1) := by linarith
  have h : s-1 ≤ r^2*d := by
    apply le_of_mul_le_mul_left _ hp
    nlinarith only [hm,hu]
  have hr2 : r+1 ≤ r^2-1 := by
    nlinarith only [hr, mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ r+1 by linarith)]
  have hmass := mul_le_mul_of_nonneg_left hd (show 0 ≤ r^2-1 by nlinarith only [hr2,hr])
  nlinarith only [hs,h,hmass,hr2,hr]

end E13Palomar

#print axioms E13Palomar.later_suffix_arithmetic
#print axioms E13Palomar.final_suffix_arithmetic
