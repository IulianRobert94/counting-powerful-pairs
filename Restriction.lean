import Mathlib.Tactic

namespace RectangularCount
open Polynomial
abbrev Index := Fin 3 × Fin 3

/-- Weight of an affine monomial under (d,v) = (t²,t³). -/
def weight (i : Index) : ℕ := 2 * (i.1:ℕ) + 3 * (i.2:ℕ)

theorem weight_injective : Function.Injective weight := by
  intro i j e
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  simp only [weight] at e
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  have e₁ : (a:ℕ)=(c:ℕ) := by omega
  have e₂ : (b:ℕ)=(d:ℕ) := by omega
  exact Prod.ext (Fin.ext e₁) (Fin.ext e₂)

/-- The restriction of an affine bidegree-(2,2) polynomial to the cusp. -/
noncomputable def restrictToCusp {K : Type*} [Semiring K] (a : Index → K) : K[X] :=
  ∑ i : Index, monomial (weight i) (a i)

theorem coeff_restriction {K : Type*} [Semiring K] (a : Index → K) (i : Index) :
    (restrictToCusp a).coeff (weight i) = a i := by
  classical
  unfold restrictToCusp
  rw [finsetSum_coeff,Finset.sum_eq_single i]
  · simp
  · intro j _ neq
    rw [coeff_monomial]
    simp [show weight j ≠ weight i from fun e=>neq (weight_injective e)]
  · simp

theorem restriction_degree_at_least_six {K : Type*} [Semiring K] (a : Index → K)
    (h : ∃ i : Fin 3, a (i,2)≠0) : 6≤(restrictToCusp a).natDegree := by
  obtain ⟨i,hi⟩ := h
  have nz : (restrictToCusp a).coeff (weight (i,2)) ≠ 0 := by rwa [coeff_restriction]
  have bound := le_natDegree_of_ne_zero nz
  have six : 6≤weight (i,2) := by simp [weight]
  exact six.trans bound

#print axioms weight_injective
#print axioms coeff_restriction
#print axioms restriction_degree_at_least_six
end RectangularCount
