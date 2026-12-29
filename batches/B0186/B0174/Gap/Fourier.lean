module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace B0174

open Finset

noncomputable section

variable {p : ℕ} [NeZero p]

def pairChar (θ x : ZMod p × ZMod p) : ℂ := ZMod.stdAddChar (x.1 * θ.1 + x.2 * θ.2)

theorem pairChar_add_right (θ x y : ZMod p × ZMod p) :
    pairChar θ (x + y) = pairChar θ x * pairChar θ y := by
  unfold pairChar
  rw [← AddChar.map_add_eq_mul]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add]
  ring

theorem pairChar_add_left (θ η x : ZMod p × ZMod p) :
    pairChar (θ + η) x = pairChar θ x * pairChar η x := by
  unfold pairChar
  rw [← AddChar.map_add_eq_mul]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add]
  ring

theorem pairChar_zero_right (θ : ZMod p × ZMod p) : pairChar θ 0 = 1 := by
  simp [pairChar]

theorem pairChar_zero_left (x : ZMod p × ZMod p) : pairChar 0 x = 1 := by
  simp [pairChar]

theorem pairChar_comm (θ x : ZMod p × ZMod p) : pairChar θ x = pairChar x θ := by
  unfold pairChar
  congr 1
  ring

theorem pairChar_neg_right (θ x : ZMod p × ZMod p) : pairChar θ (-x) = pairChar (-θ) x := by
  unfold pairChar
  congr 1
  simp only [Prod.fst_neg, Prod.snd_neg]
  ring

theorem star_stdAddChar (j : ZMod p) :
    (starRingEnd ℂ) (ZMod.stdAddChar j) = ZMod.stdAddChar (-j) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj,
    AddChar.map_neg_eq_inv]

theorem star_pairChar (θ x : ZMod p × ZMod p) :
    (starRingEnd ℂ) (pairChar θ x) = pairChar θ (-x) := by
  unfold pairChar
  rw [star_stdAddChar]
  congr 1
  simp only [Prod.fst_neg, Prod.snd_neg]
  ring

theorem sum_pairChar (θ : ZMod p × ZMod p) :
    ∑ x, pairChar θ x = if θ = 0 then ((p : ℂ) ^ 2) else 0 := by
  unfold pairChar
  rw [Fintype.sum_prod_type]
  simp only [AddChar.map_add_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p),
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card]
  by_cases h1 : θ.1 = 0 <;> by_cases h2 : θ.2 = 0
  · have : θ = 0 := Prod.ext h1 h2
    simp [this, sq]
  · have : θ ≠ 0 := fun h => h2 (by rw [h]; rfl)
    simp [h2, this]
  · have : θ ≠ 0 := fun h => h1 (by rw [h]; rfl)
    simp [h1, this]
  · have : θ ≠ 0 := fun h => h1 (by rw [h]; rfl)
    simp [h1, this]

variable {𝒦 : Type*} [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦]
  (σ : Multiplicative (ZMod p × ZMod p) →* (𝒦 →ₗᵢ[ℂ] 𝒦))

def isotypicProj (θ : ZMod p × ZMod p) (v : 𝒦) : 𝒦 :=
  ((p : ℂ) ^ 2)⁻¹ • ∑ x, pairChar θ (-x) • σ (Multiplicative.ofAdd x) v

omit [NeZero p] in
theorem rep_add (x y : ZMod p × ZMod p) (w : 𝒦) :
    σ (Multiplicative.ofAdd (x + y)) w =
      σ (Multiplicative.ofAdd x) (σ (Multiplicative.ofAdd y) w) := by
  rw [ofAdd_add, map_mul, LinearIsometry.coe_mul, Function.comp_apply]

omit [NeZero p] in
theorem rep_zero (w : 𝒦) : σ (Multiplicative.ofAdd 0) w = w := by
  rw [ofAdd_zero, map_one, LinearIsometry.coe_one, id_eq]

omit [NeZero p] in
theorem rep_comm (x y : ZMod p × ZMod p) (w : 𝒦) :
    σ (Multiplicative.ofAdd x) (σ (Multiplicative.ofAdd y) w) =
      σ (Multiplicative.ofAdd y) (σ (Multiplicative.ofAdd x) w) := by
  rw [← rep_add, ← rep_add, add_comm]

omit [NeZero p] in
theorem inner_rep_left (x : ZMod p × ZMod p) (v w : 𝒦) :
    inner ℂ (σ (Multiplicative.ofAdd x) v) w = inner ℂ v (σ (Multiplicative.ofAdd (-x)) w) := by
  have hw : w = σ (Multiplicative.ofAdd x) (σ (Multiplicative.ofAdd (-x)) w) := by
    rw [← rep_add, add_neg_cancel, rep_zero]
  conv_lhs => rw [hw]
  exact LinearIsometry.inner_map_map _ _ _

theorem isotypicProj_sub (θ : ZMod p × ZMod p) (v w : 𝒦) :
    isotypicProj σ θ (v - w) = isotypicProj σ θ v - isotypicProj σ θ w := by
  unfold isotypicProj
  simp only [map_sub, smul_sub, Finset.sum_sub_distrib]

theorem rep_isotypicProj (y θ : ZMod p × ZMod p) (v : 𝒦) :
    σ (Multiplicative.ofAdd y) (isotypicProj σ θ v) = pairChar θ y • isotypicProj σ θ v := by
  unfold isotypicProj
  rw [map_smul, map_sum, smul_comm (pairChar θ y)]
  congr 1
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft y) _ _ fun x => ?_
  simp only [Equiv.coe_addLeft, map_smul]
  rw [rep_add, smul_smul, ← pairChar_add_right, show y + -(y + x) = -x by abel]

theorem isotypicProj_rep (y θ : ZMod p × ZMod p) (v : 𝒦) :
    isotypicProj σ θ (σ (Multiplicative.ofAdd y) v) =
      σ (Multiplicative.ofAdd y) (isotypicProj σ θ v) := by
  unfold isotypicProj
  rw [map_smul, map_sum]
  simp only [map_smul]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [rep_comm]

theorem sum_isotypicProj (v : 𝒦) : ∑ θ, isotypicProj σ θ v = v := by
  unfold isotypicProj
  rw [← Finset.smul_sum, Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have h : ∀ x : ZMod p × ZMod p, ∑ θ, pairChar θ (-x) = if -x = 0 then ((p : ℂ) ^ 2) else 0 := by
    intro x
    rw [Finset.sum_congr rfl fun θ _ => pairChar_comm θ (-x)]
    exact sum_pairChar (-x)
  simp only [h]
  rw [Finset.sum_eq_single (0 : ZMod p × ZMod p)]
  · have hp : ((p : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne p))
    rw [neg_zero, ite_eq_left rfl, smul_smul, inv_mul_cancel₀ hp, one_smul, rep_zero]
  · intro x _ hx
    rw [ite_eq_right (neg_ne_zero.mpr hx), zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem isotypicProj_of_eigen (θ η : ZMod p × ZMod p) (w : 𝒦)
    (hw : ∀ y, σ (Multiplicative.ofAdd y) w = pairChar η y • w) :
    isotypicProj σ θ w = if θ = η then w else 0 := by
  unfold isotypicProj
  simp only [hw, smul_smul]
  rw [← Finset.sum_smul]
  have h : ∀ x, pairChar θ (-x) * pairChar η x = pairChar (-θ + η) x := by
    intro x
    rw [pairChar_neg_right, pairChar_add_left]
  simp only [h]
  rw [sum_pairChar]
  by_cases hθ : θ = η
  · have hp : ((p : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne p))
    rw [ite_eq_left (by rw [hθ, neg_add_cancel]), ite_eq_left hθ, smul_smul, inv_mul_cancel₀ hp,
      one_smul]
  · have : -θ + η ≠ 0 := by
      intro h'
      apply hθ
      rw [neg_add_eq_zero] at h'
      exact h'
    rw [ite_eq_right this, ite_eq_right hθ, zero_smul, smul_zero]

theorem isotypicProj_isotypicProj (θ η : ZMod p × ZMod p) (v : 𝒦) :
    isotypicProj σ θ (isotypicProj σ η v) = if θ = η then isotypicProj σ η v else 0 :=
  isotypicProj_of_eigen σ θ η _ fun y => rep_isotypicProj σ y η v

theorem inner_isotypicProj_left (θ : ZMod p × ZMod p) (v w : 𝒦) :
    inner ℂ (isotypicProj σ θ v) w = inner ℂ v (isotypicProj σ θ w) := by
  unfold isotypicProj
  rw [inner_smul_left, inner_smul_right, sum_inner, inner_sum]
  simp only [inner_smul_left, inner_smul_right, star_pairChar, inner_rep_left, neg_neg,
    map_inv₀, map_pow, Complex.conj_natCast]
  congr 1
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun x => by simp

theorem inner_isotypicProj_of_ne (θ η : ZMod p × ZMod p) (h : θ ≠ η) (v w : 𝒦) :
    inner ℂ (isotypicProj σ θ v) (isotypicProj σ η w) = 0 := by
  rw [inner_isotypicProj_left, isotypicProj_isotypicProj, ite_eq_right h, inner_zero_right]

theorem norm_sum_isotypicProj_sq (Ω : Finset (ZMod p × ZMod p)) (v : 𝒦) :
    ‖∑ θ ∈ Ω, isotypicProj σ θ v‖ ^ 2 = ∑ θ ∈ Ω, ‖isotypicProj σ θ v‖ ^ 2 := by
  rw [← @inner_self_eq_norm_sq ℂ, sum_inner]
  simp only [inner_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun θ hθ => ?_
  rw [Finset.sum_eq_single_of_mem θ hθ fun η _ hne => inner_isotypicProj_of_ne σ θ η
    (Ne.symm hne) v v, @inner_self_eq_norm_sq ℂ]

theorem norm_sq_eq_sum_isotypicProj (v : 𝒦) : ‖v‖ ^ 2 = ∑ θ, ‖isotypicProj σ θ v‖ ^ 2 := by
  conv_lhs => rw [← sum_isotypicProj σ v]
  exact norm_sum_isotypicProj_sq σ univ v

theorem sum_norm_isotypicProj_sq_le (Ω : Finset (ZMod p × ZMod p)) (v : 𝒦) :
    ∑ θ ∈ Ω, ‖isotypicProj σ θ v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [norm_sq_eq_sum_isotypicProj σ v]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Ω) fun θ _ _ => by positivity

theorem sum_norm_isotypicProj_sq_ge (Ω : Finset (ZMod p × ZMod p)) (v w : 𝒦) (hw : ‖w‖ = ‖v‖) :
    ∑ θ ∈ Ω, ‖isotypicProj σ θ v‖ ^ 2 - 2 * ‖v‖ * ‖w - v‖ ≤
      ∑ θ ∈ Ω, ‖isotypicProj σ θ w‖ ^ 2 := by
  rw [← norm_sum_isotypicProj_sq, ← norm_sum_isotypicProj_sq]
  set a := ∑ θ ∈ Ω, isotypicProj σ θ w
  set b := ∑ θ ∈ Ω, isotypicProj σ θ v
  have hab : b - a = ∑ θ ∈ Ω, isotypicProj σ θ (v - w) := by
    simp only [isotypicProj_sub, Finset.sum_sub_distrib, a, b]
  have ha2 : ‖a‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [norm_sum_isotypicProj_sq]
    exact sum_norm_isotypicProj_sq_le σ Ω w
  have hb2 : ‖b‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_sum_isotypicProj_sq]
    exact sum_norm_isotypicProj_sq_le σ Ω v
  have hd2 : ‖b - a‖ ^ 2 ≤ ‖v - w‖ ^ 2 := by
    rw [hab, norm_sum_isotypicProj_sq]
    exact sum_norm_isotypicProj_sq_le σ Ω (v - w)
  have ha : ‖a‖ ≤ ‖v‖ := by
    rw [← hw]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ha2
  have hb : ‖b‖ ≤ ‖v‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hb2
  have hd : ‖b - a‖ ≤ ‖w - v‖ := by
    rw [norm_sub_rev w v]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hd2
  have h1 : ‖b‖ - ‖a‖ ≤ ‖b - a‖ := norm_sub_norm_le b a
  have h2 : (‖b‖ - ‖a‖) * (‖b‖ + ‖a‖) ≤ ‖w - v‖ * (‖v‖ + ‖v‖) := by
    have := mul_le_mul_of_nonneg_right (h1.trans hd) (add_nonneg (norm_nonneg b) (norm_nonneg a))
    nlinarith [norm_nonneg (w - v)]
  nlinarith [h2]

theorem conj_isotypicProj (M N : ZMod p × ZMod p → ZMod p × ZMod p) (hM : Function.Bijective M)
    (hMneg : ∀ x, M (-x) = -M x) (hN : ∀ θ x, pairChar (N θ) (M x) = pairChar θ x)
    (g g' : 𝒦 →ₗᵢ[ℂ] 𝒦) (hg : ∀ w, g (g' w) = w)
    (hgσ : ∀ x w, g (σ (Multiplicative.ofAdd x) w) = σ (Multiplicative.ofAdd (M x)) (g w))
    (θ : ZMod p × ZMod p) (v : 𝒦) :
    g (isotypicProj σ θ (g' v)) = isotypicProj σ (N θ) v := by
  unfold isotypicProj
  rw [map_smul, map_sum]
  simp only [map_smul, hgσ, hg]
  congr 1
  refine Fintype.sum_bijective M hM _ _ fun x => ?_
  rw [← hMneg, hN]

theorem norm_isotypicProj_conj (M N : ZMod p × ZMod p → ZMod p × ZMod p)
    (hM : Function.Bijective M) (hMneg : ∀ x, M (-x) = -M x)
    (hN : ∀ θ x, pairChar (N θ) (M x) = pairChar θ x) (g g' : 𝒦 →ₗᵢ[ℂ] 𝒦)
    (hg : ∀ w, g (g' w) = w)
    (hgσ : ∀ x w, g (σ (Multiplicative.ofAdd x) w) = σ (Multiplicative.ofAdd (M x)) (g w))
    (θ : ZMod p × ZMod p) (v : 𝒦) :
    ‖isotypicProj σ (N θ) v‖ = ‖isotypicProj σ θ (g' v)‖ := by
  rw [← conj_isotypicProj σ M N hM hMneg hN g g' hg hgσ θ v, LinearIsometry.norm_map]

theorem isotypicProj_rep_sub (y θ : ZMod p × ZMod p) (v : 𝒦) :
    isotypicProj σ θ (σ (Multiplicative.ofAdd y) v - v) =
      (pairChar θ y - 1) • isotypicProj σ θ v := by
  rw [isotypicProj_sub, isotypicProj_rep, rep_isotypicProj, sub_smul, one_smul]

theorem norm_rep_sub_sq (y : ZMod p × ZMod p) (v : 𝒦) :
    ‖σ (Multiplicative.ofAdd y) v - v‖ ^ 2 =
      ∑ θ, ‖pairChar θ y - 1‖ ^ 2 * ‖isotypicProj σ θ v‖ ^ 2 := by
  rw [norm_sq_eq_sum_isotypicProj σ]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [isotypicProj_rep_sub, norm_smul, mul_pow]

theorem rep_isotypicProj_zero (y : ZMod p × ZMod p) (v : 𝒦) :
    σ (Multiplicative.ofAdd y) (isotypicProj σ 0 v) = isotypicProj σ 0 v := by
  rw [rep_isotypicProj, pairChar_zero_left, one_smul]

theorem two_le_norm_stdAddChar_sub_one_sq (z : ZMod p) (h : (p : ℤ) ≤ 4 * |z.valMinAbs|) :
    2 ≤ ‖ZMod.stdAddChar z - 1‖ ^ 2 := by
  set j := z.valMinAbs with hj
  have hz : z = ((j : ℤ) : ZMod p) := (ZMod.coe_valMinAbs z).symm
  have hI := ZMod.valMinAbs_mem_Ioc z
  rw [← hj] at hI
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  set x : ℝ := 2 * Real.pi * j / p with hx
  have e : 2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (p : ℂ) = Complex.I * (x : ℂ) := by
    rw [hx]
    push_cast
    ring
  rw [hz, ZMod.stdAddChar_coe, e, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    sq_abs, mul_pow, Real.sin_sq, Real.cos_sq, show 2 * (x / 2) = x by ring]
  have hJ1 : (p : ℝ) ≤ 4 * |(j : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast h
  have hJ2 : 2 * |(j : ℝ)| ≤ p := by
    rw [← Int.cast_abs]
    have h1 := hI.1
    have h2 := hI.2
    have : 2 * |j| ≤ (p : ℤ) := by
      rcases abs_cases j with ⟨h3, _⟩ | ⟨h3, _⟩ <;> rw [h3] <;> linarith
    exact_mod_cast this
  have hax : |x| = 2 * Real.pi * |(j : ℝ)| / p := by
    rw [hx, abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
      abs_of_pos Real.pi_pos, abs_of_pos hp]
  have hlo : Real.pi / 2 ≤ |x| := by
    rw [hax, le_div_iff₀ hp]
    nlinarith [Real.pi_pos]
  have hhi : |x| ≤ Real.pi + Real.pi / 2 := by
    rw [hax, div_le_iff₀ hp]
    nlinarith [Real.pi_pos]
  have hc : Real.cos x ≤ 0 := by
    rw [← Real.cos_abs]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le hlo hhi
  nlinarith [hc]

end

end B0174
