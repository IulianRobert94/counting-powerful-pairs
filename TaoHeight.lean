import Mathlib.Tactic

namespace TaoModelHeight

/-- Exponents in the high-product range of the unconstrained four-coordinate box.
Here w=log_X H, X is the dyadic product scale and a,b are the cube-variable
exponents. The determinant estimate is used in the accompanying written proof. -/
theorem high_box {w a b : ℝ} (low : 1/5 ≤ w) (high : w ≤ 10/47)
    (ha : (1-2*w)/3 ≤ a) (hb : (1-2*w)/3 ≤ b) (ha' : a ≤ w) (hb' : b ≤ w) :
    let s := a+b
    let m := 9/8*s*(1-3*s/2)
    |a-b| ≤ 2*m/3 ∧ m ≤ (47/40)*w ∧ 1/10+(3/4)*m ≤ (47/40)*w := by
  dsimp
  have sa : 18/47 ≤ a+b := by linarith
  have sb : a+b ≤ 20/47 := by linarith
  have tb : 17/47 ≤ 1-3*(a+b)/2 := by linarith
  have sd : (a+b)*(1-3*(a+b)/2) ≥ (18/47)*(17/47) :=
    mul_le_mul sa tb (by norm_num) (by linarith)
  have neg : 0 ≤ (a+b-1/3)^2 := sq_nonneg _
  have mono : 0 ≤ ((a+b)-2*(1-2*w)/3) * (3*((a+b)+2*(1-2*w)/3)/2-1) :=
    mul_nonneg (by linarith) (by linarith)
  have last : 0 ≤ (w-1/5)*(9*w/4+1/2) := mul_nonneg (by linarith) (by linarith)
  exact ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩

/-- The low-product bound X^(1/4) is at most H^(47/40) for X≤H^(47/10). -/
theorem low_box {t : ℝ} (ht : t ≤ 47/10) : t/4 ≤ 47/40 := by linarith

#print axioms high_box
#print axioms low_box
end TaoModelHeight
