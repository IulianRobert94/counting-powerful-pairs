import Mathlib.Tactic

noncomputable section
namespace RectangularCount

def t (s : ℝ) : ℝ := 1-3*s/2
def m (s : ℝ) : ℝ := 9/8*s*t s
def ell (s δ : ℝ) : ℝ := max ((s-m s)/2) ((s+δ)/2-m s)
def tau (s δ : ℝ) : ℝ := max ((t s-m s)/2) (t s/2+3*δ/4-m s)
def small (s δ : ℝ) : ℝ := t s/2-3*δ/4
def cross (s δ : ℝ) : ℝ := 1/2-s/4-5*δ/4
def degreeTen (s δ : ℝ) : ℝ :=
  m s + 3/10*ell s δ + 1/5*tau s δ - 3/25*max (tau s δ - small s δ) 0
def higherDegree (s δ : ℝ) : ℝ :=
  m s + 1/4*ell s δ + 1/6*tau s δ

/-- In a rectangle with six nonvertical directions counted with intersection multiplicity,
the weighted logarithm gives the stated improvement. -/
theorem rectangle_saving (P Q : ℝ) (hp : 0<P) (hq : 0≤Q) :
    P*Q/(6*P+4*Q) ≤ P/10-6*(P-Q)/100 := by
  apply (div_le_iff₀ (by positivity : 0<6*P+4*Q)).mpr
  nlinarith [sq_nonneg (P-Q)]

/-- Global window bound, with s=a+b and δ=|a-b|. -/
theorem exponent (s δ : ℝ) (hs : 0≤s) (hs' : s≤2/3) :
    min (cross s δ) (max (m s) (max (degreeTen s δ) (higherDegree s δ))) ≤ 77/320 := by
  by_cases hC : cross s δ ≤ 77/320
  · exact le_trans (min_le_left _ _) hC
  apply le_trans (min_le_right _ _)
  have hm : m s = 9/8*s*(1-3*s/2) := rfl
  have ht : t s = 1-3*s/2 := rfl
  have hmpos : 0≤m s := by
    rw [hm]
    exact mul_nonneg (mul_nonneg (by norm_num) hs) (by linarith)
  have hc : 77/320 < 1/2-s/4-5*δ/4 := lt_of_not_ge hC
  refine max_le (by nlinarith [sq_nonneg (s-1/3)]) ?_
  unfold degreeTen higherDegree
  by_cases low : δ≤2*m s/3
  · have he : ell s δ = (s-m s)/2 := max_eq_left (by linarith)
    have ht' : tau s δ = (t s-m s)/2 := max_eq_left (by linarith)
    have hq : max (tau s δ - small s δ) 0 = 0 := by
      rw [ht']; apply max_eq_right; unfold small; linarith
    rw [hq,he,ht']
    exact max_le (by nlinarith [sq_nonneg (s-1/3)]) (by nlinarith [sq_nonneg (s-1/3)])
  · have ht' : tau s δ = t s/2+3*δ/4-m s := max_eq_right (by linarith)
    have hq : max (tau s δ - small s δ) 0 = 3*δ/2-m s := by
      rw [ht',small,max_eq_left (by linarith)]; ring
    rw [hq,ht']
    by_cases mid : δ≤m s
    · have he : ell s δ = (s-m s)/2 := max_eq_left (by linarith)
      rw [he]
      exact max_le (by nlinarith [sq_nonneg (s-1/3)]) (by nlinarith [sq_nonneg (s-247/765)])
    · have he : ell s δ = (s+δ)/2-m s := max_eq_right (by linarith)
      rw [he]
      exact max_le (by nlinarith [sq_nonneg (s-449/1395)]) (by nlinarith [sq_nonneg (s-97/315)])

/-- At the balanced parameters a=b=1/6 the combined estimates attain the value. -/
theorem attained :
    min (cross (1/3) 0) (max (m (1/3)) (max (degreeTen (1/3) 0) (higherDegree (1/3) 0)))
      = 77/320 := by
  norm_num [cross,m,t,degreeTen,higherDegree,ell,tau,small,max_def,min_def]

def rootSize (a : ℝ) : ℝ := (1-3*a)/2

/-- Resolves the symmetric dyadic definitions of both lattice bounds and the crossed estimate. -/
theorem window_coordinates (a b : ℝ) :
    t (a+b)=rootSize a+rootSize b ∧
    ell (a+b) |a-b| = max ((a+b-m (a+b))/2) (max (a-m (a+b)) (b-m (a+b))) ∧
    tau (a+b) |a-b| = max ((rootSize a+rootSize b-m (a+b))/2)
      (max (rootSize a-m (a+b)) (rootSize b-m (a+b))) ∧
    small (a+b) |a-b| = min (rootSize a) (rootSize b) ∧
    cross (a+b) |a-b| = min (a+rootSize b) (b+rootSize a) := by
  have ht : t (a+b) = rootSize a+rootSize b := by unfold t rootSize; ring
  refine ⟨ht,?_⟩
  have hsum : rootSize a+rootSize b = 1-3*(a+b)/2 := by unfold rootSize; ring
  unfold ell tau small cross
  rw [ht]
  rcases le_total a b with ab|ab
  · rw [abs_of_nonpos (by linarith : a-b≤0)]
    have hu : rootSize b≤rootSize a := by unfold rootSize; linarith
    have hc : a+rootSize b≤b+rootSize a := by linarith
    rw [max_eq_right (sub_le_sub_right ab _),max_eq_left (sub_le_sub_right hu _),
      min_eq_right hu,min_eq_left hc]
    refine ⟨congrArg _ (by ring),congrArg _ ?_,?_,?_⟩ <;> unfold rootSize <;> ring
  · rw [abs_of_nonneg (by linarith : 0≤a-b)]
    have hu : rootSize a≤rootSize b := by unfold rootSize; linarith
    have hc : b+rootSize a≤a+rootSize b := by linarith
    rw [max_eq_left (sub_le_sub_right ab _),max_eq_right (sub_le_sub_right hu _),
      min_eq_left hu,min_eq_right hc]
    refine ⟨congrArg _ (by ring),congrArg _ ?_,?_,?_⟩ <;> unfold rootSize <;> ring

/-- Includes the nondegeneracy cutoff used for the analytic determinant estimate. -/
theorem box_alternatives (a b : ℝ) (ha : 0≤a) (ha' : a≤1/3) (hb : 0≤b) (hb' : b≤1/3) :
    a+b≤77/320 ∨ rootSize a+rootSize b≤77/320 ∨
    a+rootSize b≤77/320 ∨ b+rootSize a≤77/320 ∨
    (1/10≤a+b ∧ 1/10≤rootSize a+rootSize b ∧
      max (m (a+b)) (max (degreeTen (a+b) |a-b|) (higherDegree (a+b) |a-b|))≤77/320) := by
  by_cases hs : a+b≤77/320
  · exact Or.inl hs
  by_cases ht : rootSize a+rootSize b≤77/320
  · exact Or.inr (Or.inl ht)
  have hc := exponent (a+b) |a-b| (add_nonneg ha hb) (by linarith [ha',hb'])
  rcases min_le_iff.mp hc with h|h
  · rw [(window_coordinates a b).2.2.2.2] at h
    rcases min_le_iff.mp h with h|h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by linarith,by linarith,h⟩)))

#print axioms window_coordinates
#print axioms box_alternatives
#print axioms rectangle_saving
#print axioms exponent
#print axioms attained
end RectangularCount
