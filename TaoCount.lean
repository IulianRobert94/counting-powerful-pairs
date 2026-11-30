import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open scoped BigOperators
namespace TaoPowerfulCount
abbrev Quad := (ℕ × ℕ) × (ℕ × ℕ)

def value (p : ℕ × ℕ) : ℕ := p.1^2*p.2^3

def quadruples (H : ℕ) : Finset Quad :=
  let b := (Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)
  (b ×ˢ b).filter (fun q => value q.1+1=value q.2)

def Powerful (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p∣n → p^2∣n

noncomputable def pairs (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 X).filter (fun n => Powerful n ∧ Powerful (n+1))

def tau (n : ℕ) : ℕ := n.divisors.card

private theorem powerful (a b : ℕ) : Powerful (a^2*b^3) := by
  intro p prime dv
  rcases prime.dvd_mul.mp dv with l|r
  · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (prime.dvd_of_dvd_pow l) 2) _
  · exact dvd_mul_of_dvd_right (Nat.pow_dvd_of_le_of_pow_dvd (by decide : 2≤3)
        (pow_dvd_pow_of_dvd (prime.dvd_of_dvd_pow r) 3)) _

private theorem mem_quad {a b c d H : ℕ} :
    ((a,b),(c,d))∈quadruples H ↔
    ((1≤a ∧ a≤H) ∧ (1≤b ∧ b≤H)) ∧ ((1≤c ∧ c≤H) ∧ (1≤d ∧ d≤H)) ∧
    a^2*b^3+1=c^2*d^3 := by
  unfold quadruples
  dsimp only
  rw [Finset.mem_filter,Finset.mem_product,Finset.mem_product,Finset.mem_product]
  simp only [value,Finset.mem_Icc,and_assoc]

private def encode (q : Quad) : Σ _ : ℕ, ℕ × ℕ := ⟨value q.1,q.1.2,q.2.2⟩

/-- All four positive coordinates are at most H. The two cubic bases are unrestricted. -/
theorem count_le_divisor_sum (H : ℕ) :
    (quadruples H).card ≤ ∑ n ∈ pairs (H^5), tau n * tau (n+1) := by
  classical
  let target := (pairs (H^5)).sigma (fun n => n.divisors ×ˢ (n+1).divisors)
  have bound : (quadruples H).card ≤ target.card := by
    apply Finset.card_le_card_of_injOn encode
    · rintro ⟨⟨a,b⟩,c,d⟩ h
      obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩,eq⟩ := mem_quad.mp h
      change encode ((a,b),(c,d)) ∈ target
      apply Finset.mem_sigma.mpr
      change a^2*b^3∈pairs (H^5) ∧ (b,d)∈(a^2*b^3).divisors ×ˢ (a^2*b^3+1).divisors
      have pos : 0<a^2*b^3 := by have := ha.1; have := hb.1; positivity
      constructor
      · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨pos,?_⟩,powerful a b,eq ▸ powerful c d⟩
        calc
          a^2*b^3 ≤ H^2*H^3 := Nat.mul_le_mul (Nat.pow_le_pow_left ha.2 2) (Nat.pow_le_pow_left hb.2 3)
          _ = H^5 := by ring
      · apply Finset.mem_product.mpr
        rw [eq]
        exact ⟨Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right (dvd_pow_self b (by decide : 3≠0)) _,pos.ne'⟩,
          Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right (dvd_pow_self d (by decide : 3≠0)) _,by omega⟩⟩
    · rintro ⟨⟨a,b⟩,c,d⟩ h ⟨⟨a',b'⟩,c',d'⟩ h' same
      obtain ⟨⟨_,hb⟩,⟨_,hd⟩,eq⟩ := mem_quad.mp h
      obtain ⟨_,_,eq'⟩ := mem_quad.mp h'
      have en : a^2*b^3=a'^2*b'^3 := congrArg Sigma.fst same
      have eb : b=b' := congrArg (fun s : Σ _ : ℕ, ℕ × ℕ => s.2.1) same
      have ed : d=d' := congrArg (fun s : Σ _ : ℕ, ℕ × ℕ => s.2.2) same
      subst b'; subst d'
      have bp : 0<b^3 := by have := hb.1; positivity
      have dp : 0<d^3 := by have := hd.1; positivity
      have ep : c^2*d^3=c'^2*d^3 := by omega
      have aa : a=a' := Nat.pow_left_injective (by decide : 2≠0) (Nat.eq_of_mul_eq_mul_right bp en)
      have cc : c=c' := Nat.pow_left_injective (by decide : 2≠0) (Nat.eq_of_mul_eq_mul_right dp ep)
      simp [aa,cc]
  simpa [target,Finset.card_sigma,Finset.card_product,tau] using bound

open Filter Asymptotics

/-- The usual asymptotic pair bound, with constants enlarged to cover small positive arguments. -/
def PairEstimate (θ : ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∀ X : ℕ, 1≤X →
    ((pairs X).card : ℝ) ≤ C * (X : ℝ)^(θ+ε)

/-- The ordinary divisor bound, stated pointwise with a constant depending on ε. -/
def DivisorEstimate : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, 1≤n → (tau n : ℝ) ≤ C * (n : ℝ)^ε

/-- Any pair exponent θ transfers to the unrestricted positive quadruple exponent 5θ. -/
theorem transfer {θ : ℝ} (pairEstimate : PairEstimate θ) (divisorEstimate : DivisorEstimate)
    {ε : ℝ} (hε : 0<ε) :
    (fun H : ℕ => ((quadruples H).card : ℝ)) =O[atTop] (fun H : ℕ => (H : ℝ)^(5*θ+ε)) := by
  classical
  let δ := ε/15
  have hδ : 0<δ := by dsimp [δ]; positivity
  obtain ⟨C,hC,hpairs⟩ := pairEstimate δ hδ
  obtain ⟨K,hK,hdiv⟩ := divisorEstimate δ hδ
  apply IsBigO.of_bound (C*(K*(2:ℝ)^δ)^2)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with H hH
  have hp : 0<(H:ℝ) := by exact_mod_cast hH
  have h5 : 1≤H^5 := Nat.one_le_pow _ _ hH
  have hxr : 0<((H:ℝ)^5) := by positivity
  let X := H^5
  have hx : 1≤X := h5
  let B := K*(2*(X:ℝ))^δ
  have hB : 0≤B := by dsimp [B]; positivity
  have divbound (j : ℕ) (hj : 1≤j) (bound : j≤2*X) : (tau j : ℝ) ≤ B := by
    apply le_trans (hdiv j hj); apply mul_le_mul_of_nonneg_left _ hK.le
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast bound) hδ.le
  have sum : ((quadruples H).card : ℝ) ≤ ((pairs X).card : ℝ)*B^2 := by
    have fc : ((quadruples H).card : ℝ) ≤ ∑ n ∈ pairs X, (tau n : ℝ)*(tau (n+1) : ℝ) := by
      exact_mod_cast count_le_divisor_sum H
    apply fc.trans
    calc
      _ ≤ ∑ _n ∈ pairs X, B^2 := by
        apply Finset.sum_le_sum
        intro n hn
        obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
        rw [pow_two]
        exact mul_le_mul (divbound n lo (by omega)) (divbound (n+1) (by omega) (by omega))
          (by positivity) hB
      _ = _ := by simp
  have total := le_trans sum (mul_le_mul_of_nonneg_right (hpairs X hx) (sq_nonneg B))
  have ar : B=K*(2:ℝ)^δ*((X:ℝ)^δ) := by
    dsimp only [B]; rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
  rw [ar] at total
  have xp : 0<(X:ℝ) := by exact_mod_cast hx
  have chain : C*((X:ℝ)^(θ+δ))*(K*(2:ℝ)^δ*(X:ℝ)^δ)^2 =
      C*(K*(2:ℝ)^δ)^2*(H:ℝ)^(5*θ+ε) := by
    calc
      _ = C*(K*(2:ℝ)^δ)^2 * (((X:ℝ)^(θ+δ)*(X:ℝ)^δ)*(X:ℝ)^δ) := by ring
      _ = C*(K*(2:ℝ)^δ)^2 * (X:ℝ)^((θ+δ+δ)+δ) := by rw [← Real.rpow_add xp,← Real.rpow_add xp]
      _ = C*(K*(2:ℝ)^δ)^2 * (H:ℝ)^(5*θ+ε) := by
        dsimp only [X]; push_cast; rw [← Real.rpow_natCast_mul hp.le]; congr 2; dsimp [δ]; ring
  rw [chain] at total
  simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)] using total

/-- Reuss's pair theorem (θ=29/100) and the classical divisor bound imply
the o(H²) estimate of Tao's Remark 2.12 in the positive box. -/
theorem tao_little_o (reuss : PairEstimate (29/100)) (divisors : DivisorEstimate) :
    (fun H : ℕ => ((quadruples H).card : ℝ)) =o[atTop] (fun H : ℕ => (H:ℝ)^2) := by
  have h := transfer reuss divisors (show 0<(1/20:ℝ) by norm_num)
  have he : 5*(29/100:ℝ)+1/20=3/2 := by norm_num
  rw [he] at h
  apply h.trans_isLittleO
  apply isLittleO_of_tendsto'
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with H hH
    have hp : 0<(H:ℝ) := by exact_mod_cast hH
    exact fun e => False.elim ((pow_pos hp 2).ne' e)
  · apply Filter.Tendsto.congr' _ ((tendsto_rpow_neg_atTop (by norm_num : 0<(1/2:ℝ))).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ)))
    filter_upwards [eventually_ge_atTop (1:ℕ)] with H hH
    have hp : 0<(H:ℝ) := by exact_mod_cast hH
    change (H:ℝ)^(-(1/2:ℝ)) = (H:ℝ)^(3/2:ℝ)/(H:ℝ)^2
    rw [show -(1/2:ℝ)=3/2-(2:ℕ) by norm_num,Real.rpow_sub hp,Real.rpow_natCast]

/-- Consequence of the Reuss exponent, with arbitrary epsilon. -/
theorem reuss_exponent (reuss : PairEstimate (29/100)) (divisors : DivisorEstimate)
    {ε : ℝ} (hε : 0<ε) :
    (fun H : ℕ => ((quadruples H).card : ℝ)) =O[atTop] (fun H : ℕ => (H:ℝ)^(29/20+ε)) := by
  simpa only [show (5*(29/100):ℝ)=29/20 by norm_num] using transfer reuss divisors hε

/-- Consequence of the rectangular pair exponent for the same unweighted quadruples. -/
theorem rectangular_exponent (rect : PairEstimate (77/320)) (divisors : DivisorEstimate)
    {ε : ℝ} (hε : 0<ε) :
    (fun H : ℕ => ((quadruples H).card : ℝ)) =O[atTop] (fun H : ℕ => (H:ℝ)^(77/64+ε)) := by
  simpa only [show (5*(77/320):ℝ)=77/64 by norm_num] using transfer rect divisors hε

#print axioms rectangular_exponent
#print axioms reuss_exponent
#print axioms transfer
#print axioms tao_little_o
#print axioms count_le_divisor_sum
end TaoPowerfulCount
