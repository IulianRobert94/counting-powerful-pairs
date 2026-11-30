import Mathlib.Tactic

/-! The crossed fibre count for two powerful integers with a fixed nonzero shift.
For fixed d and v, the lower square coordinate u determines the upper cube
coordinate e. Thus an estimate on the number of integral arguments of a cubic
value of the indicated quadratic polynomial controls the entire box. -/
namespace PowerfulFiber

@[ext] structure Pair (h : ℤ) where
  d : ℕ
  u : ℕ
  e : ℕ
  v : ℕ
  d_pos : 0 < d
  u_pos : 0 < u
  e_pos : 0 < e
  v_pos : 0 < v
  equation : (e : ℤ)^3 * v^2 = (d : ℤ)^3 * u^2 + h
  deriving DecidableEq

def Pair.swap {h : ℤ} (p : Pair h) : Pair (-h) :=
  ⟨p.e, p.v, p.d, p.u, p.e_pos, p.v_pos, p.d_pos, p.u_pos, by linarith [p.equation]⟩

theorem swap_injective {h : ℤ} : Function.Injective (Pair.swap (h := h)) := by
  intro p q hpq
  ext
  · exact congrArg Pair.e hpq
  · exact congrArg Pair.v hpq
  · exact congrArg Pair.d hpq
  · exact congrArg Pair.u hpq

def polynomialValue (h : ℤ) (d v u : ℕ) : ℚ :=
  ((d : ℚ)^3 * u^2 + h) / (v : ℚ)^2

theorem cube_value {h : ℤ} (p : Pair h) :
    polynomialValue h p.d p.v p.u = (p.e : ℚ)^3 := by
  have hv : (p.v : ℚ) ≠ 0 := by exact_mod_cast p.v_pos.ne'
  apply (div_eq_iff (pow_ne_zero 2 hv)).mpr
  exact_mod_cast p.equation.symm

theorem ext_fiber {h : ℤ} {p q : Pair h}
    (hd : p.d = q.d) (hv : p.v = q.v) (hu : p.u = q.u) : p = q := by
  have heq := p.equation
  rw [hd, hv, hu, ← q.equation] at heq
  have hqv : (q.v : ℤ)^2 ≠ 0 := by have := q.v_pos; positivity
  have he3 : (p.e : ℤ)^3 = (q.e : ℤ)^3 := mul_right_cancel₀ hqv heq
  have he3' : p.e ^ 3 = q.e ^ 3 := by exact_mod_cast he3
  exact Pair.ext hd hu (Nat.pow_left_injective (by decide : 3 ≠ 0) he3') hv

/-- A finite version of the crossed mean estimate. The hypothesis is exactly
a bound on finite sets of distinct natural inputs with nonzero rational-cube
values. The proof permits arbitrary dyadic restrictions on the other variables. -/
theorem box_count {h : ℤ} (S : Finset (Pair h)) (D V : Finset ℕ)
    (B : ℕ → ℕ → ℕ)
    (limits : ∀ p ∈ S, p.d ∈ D ∧ p.v ∈ V)
    (bound : ∀ d ∈ D, ∀ v ∈ V, ∀ T : Finset ℕ,
      (∀ u ∈ T, ∃ x : ℚ, x ≠ 0 ∧ polynomialValue h d v u = x^3) →
      T.card ≤ B d v) :
    S.card ≤ ∑ d ∈ D, ∑ v ∈ V, B d v := by
  classical
  let key := fun (p : Pair h) => (p.d, p.v)
  have hmap : (S : Set (Pair h)).MapsTo key (↑(D ×ˢ V) : Set (ℕ × ℕ)) := by
    intro p hp
    change (p.d, p.v) ∈ D ×ˢ V
    exact Finset.mem_product.mpr (limits p hp)
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  rw [← Finset.sum_product (f := fun x : ℕ × ℕ => B x.1 x.2)]
  apply Finset.sum_le_sum
  rintro ⟨d, v⟩ hdv
  obtain ⟨hd, hv⟩ := Finset.mem_product.mp hdv
  let F := S.filter (fun p => key p = (d, v))
  have coords (p : Pair h) (hp : p ∈ F) : p.d = d ∧ p.v = v :=
    Prod.mk.inj (Finset.mem_filter.mp hp).2
  have hi : Set.InjOn Pair.u (F : Set (Pair h)) := by
    intro p hp q hq hu
    exact ext_fiber ((coords p hp).1.trans (coords q hq).1.symm)
      ((coords p hp).2.trans (coords q hq).2.symm) hu
  change F.card ≤ B d v
  rw [← Finset.card_image_of_injOn hi]
  apply bound d hd v hv
  intro u hu
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨rfl, rfl⟩ := coords p hp
  exact ⟨p.e, by exact_mod_cast p.e_pos.ne', cube_value p⟩

#print axioms box_count
#print axioms cube_value
#print axioms swap_injective
end PowerfulFiber
