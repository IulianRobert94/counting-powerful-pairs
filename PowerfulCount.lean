import Mathlib.Tactic

noncomputable section

namespace PowerfulCount

def rootSize (a : ℝ) := (1 - 3 * a) / 2

def parameter (s : ℝ) := (9 / 8 : ℝ) * s * (1 - 3 * s / 2)

def reduced (a b : ℝ) : ℝ :=
  let s := a+b
  let u := rootSize a
  let v := rootSize b
  let t := u+v
  let m := parameter s
  m + 3/10 * max ((s-m)/2) (max (a-m) (b-m))
    + 1/5 * max ((t-m)/2) (max (u-m) (v-m))

theorem reduced_symm (a b : ℝ) : reduced a b = reduced b a := by
  unfold reduced
  dsimp
  rw [add_comm a b, add_comm (rootSize a) (rootSize b),
      max_comm (a - _) (b - _), max_comm (rootSize a - _) (rootSize b - _)]

private theorem optimum_ordered (a b : ℝ) (hab : a ≤ b)
    (h0 : 0 ≤ a) (hb : b ≤ 1/3) :
    min (a + rootSize b) (reduced a b) ≤ 12127 / 49920 := by
  let s := a+b
  let m := parameter s
  let t := rootSize a + rootSize b
  have hs : s = a+b := rfl
  have ht : t = 1-3*s/2 := by dsimp [s,t,rootSize]; ring
  have hm : m = 9/8*s*(1-3*s/2) := rfl
  have hmp : 0 ≤ m := by
    rw [hm]
    have h1 : 0 ≤ s := by linarith
    have h2 : 0 ≤ 1-3*s/2 := by linarith
    positivity
  have hue : rootSize b ≤ rootSize a := by unfold rootSize; linarith
  have hu : rootSize a = (1-3*a)/2 := rfl
  have hv : rootSize b = (1-3*b)/2 := rfl
  have hB : reduced a b = m + 3/10 * max ((s-m)/2) (b-m)
       + 1/5 * max ((t-m)/2) (rootSize a-m) := by
    change m + 3/10 * max ((s-m)/2) (max (a-m) (b-m))
             + 1/5 * max ((t-m)/2) (max (rootSize a-m) (rootSize b-m)) = _
    rw [max_eq_right (show a-m ≤ b-m by linarith), max_eq_left (show rootSize b-m ≤ rootSize a-m by linarith)]
  by_contra! bad
  obtain ⟨hL, hF⟩ := lt_min_iff.mp bad
  rw [hB] at hF
  by_cases hlarge : b-a ≤ m
  · rw [max_eq_left (show b-m ≤ (s-m)/2 by linarith)] at hF
    rcases le_total (rootSize a-m) ((t-m)/2) with mid | mid
    · rw [max_eq_left mid] at hF
      nlinarith [sq_nonneg (s-1/3)]
    · rw [max_eq_right mid] at hF
      nlinarith [sq_nonneg (s-187/585)]
  · rw [max_eq_right (show (s-m)/2 ≤ b-m by linarith),
        max_eq_right (show (t-m)/2 ≤ rootSize a-m by linarith)] at hF
    nlinarith [sq_nonneg (s-67/225)]

/-- The two crossed average estimates combined with the reduced determinant exponent. -/
theorem crossed_reduced (a b : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1/3)
    (hb : 0 ≤ b) (hb' : b ≤ 1/3) :
    min (min (a + rootSize b) (b + rootSize a)) (reduced a b) ≤ 12127 / 49920 := by
  rcases le_total a b with h | h
  · exact le_trans (min_le_min_right _ (min_le_left _ _)) (optimum_ordered a b h ha hb')
  · rw [reduced_symm a b]
    exact le_trans (min_le_min_right _ (min_le_right _ _)) (optimum_ordered b a h hb ha')

/-- Operational disjunction with the nondegeneracy conditions of Plymesser Theorem 6.3. -/
theorem box_alternatives (a b : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1/3)
    (hb : 0 ≤ b) (hb' : b ≤ 1/3) :
    a+b ≤ 12127/49920 ∨ rootSize a + rootSize b ≤ 12127/49920 ∨
    a+rootSize b ≤ 12127/49920 ∨ b+rootSize a ≤ 12127/49920 ∨
    (1/10 ≤ a+b ∧ 1/10 ≤ rootSize a + rootSize b ∧
      max (parameter (a+b)) (reduced a b) ≤ 12127/49920) := by
  by_cases hs : a+b ≤ 12127/49920
  · exact Or.inl hs
  refine Or.inr ?_
  by_cases ht : rootSize a + rootSize b ≤ 12127/49920
  · exact Or.inl ht
  refine Or.inr ?_
  rcases min_le_iff.mp (crossed_reduced a b ha ha' hb hb') with hL | hB
  · rcases min_le_iff.mp hL with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ⟨by linarith, by linarith, max_le ?_ hB⟩)
    unfold parameter
    nlinarith [sq_nonneg (a+b-1/3)]

theorem attained :
    let a : ℝ := 3701/41600
    let b : ℝ := 86371/374400
    min (min (a + rootSize b) (b + rootSize a)) (reduced a b) = 12127 / 49920 := by
  norm_num [reduced, rootSize, parameter, max_def, min_def]

theorem mordell_negative (d e u v : ℕ) (h : e^3 * v^2 = d^3 * u^2 + 1) :
    (d * e * v^2)^3 = (d^3 * u * v^2)^2 + d^3 * v^4 := by
  calc
    _ = (d^3 * v^4) * (e^3 * v^2) := by ring
    _ = _ := by rw [h]; ring

theorem mordell_positive (d e u v : ℕ) (h : e^3 * v^2 = d^3 * u^2 + 1) :
    (e^3 * v * u^2)^2 = (e * d * u^2)^3 + e^3 * u^4 := by
  calc
    _ = (e^3 * u^4) * (e^3 * v^2) := by ring
    _ = _ := by rw [h]; ring

#print axioms mordell_negative
#print axioms mordell_positive
#print axioms box_alternatives
#print axioms attained
#print axioms crossed_reduced
end PowerfulCount
