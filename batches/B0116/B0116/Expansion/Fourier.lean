module

public import B0116.Expansion.RightTranslation
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.Analysis.Normed.Ring.Finite
public import Mathlib.Analysis.RCLike.Basic

@[expose] public section

namespace B0116

open Finset ComplexConjugate

noncomputable section

variable {p : ℕ}

def pairing (ξ x : ZMod p × ZMod p) : ZMod p := ξ.1 * x.1 + ξ.2 * x.2

theorem pairing_sub (ξ x y : ZMod p × ZMod p) :
    pairing ξ (x - y) = pairing ξ x - pairing ξ y := by
  simp only [pairing, Prod.fst_sub, Prod.snd_sub]
  ring

theorem pairing_add (ξ x y : ZMod p × ZMod p) :
    pairing ξ (x + y) = pairing ξ x + pairing ξ y := by
  simp only [pairing, Prod.fst_add, Prod.snd_add]
  ring

variable [Fact p.Prime]

theorem sum_stdAddChar_mul (c : ZMod p) :
    ∑ a : ZMod p, ZMod.stdAddChar (a * c) = if c = 0 then (p : ℂ) else 0 := by
  rw [AddChar.sum_mulShift c (ZMod.isPrimitive_stdAddChar p), ZMod.card]
  split_ifs <;> simp

theorem sum_stdAddChar_pairing (z : ZMod p × ZMod p) :
    ∑ ξ : ZMod p × ZMod p, ZMod.stdAddChar (pairing ξ z) =
      if z = 0 then (p : ℂ) ^ 2 else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [pairing, AddChar.map_add_eq_mul]
  rw [← Finset.sum_mul_sum, sum_stdAddChar_mul, sum_stdAddChar_mul]
  rcases z with ⟨z1, z2⟩
  by_cases h1 : z1 = 0 <;> by_cases h2 : z2 = 0 <;> simp [h1, h2, sq]

theorem conj_stdAddChar_neg (b : ZMod p) :
    conj (ZMod.stdAddChar (-b) : ℂ) = ZMod.stdAddChar b := by
  rw [← AddChar.map_neg_eq_conj, neg_neg]

theorem ofReal_norm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem sum_norm_sq_fourier (a : ZMod p × ZMod p → ℂ) :
    ∑ ξ, ‖∑ x, ZMod.stdAddChar (-pairing ξ x) * a x‖ ^ 2 = (p : ℝ) ^ 2 * ∑ x, ‖a x‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum]
  simp only [ofReal_norm_sq]
  calc ∑ ξ, (∑ x, ZMod.stdAddChar (-pairing ξ x) * a x) *
        conj (∑ x, ZMod.stdAddChar (-pairing ξ x) * a x)
      = ∑ ξ, ∑ x, ∑ y, ZMod.stdAddChar (pairing ξ (y - x)) * (a x * conj (a y)) := by
        refine sum_congr rfl fun ξ _ => ?_
        rw [map_sum, sum_mul_sum]
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        rw [map_mul, conj_stdAddChar_neg, pairing_sub, sub_eq_add_neg,
          AddChar.map_add_eq_mul]
        ring
    _ = ∑ x, ∑ y, (∑ ξ, ZMod.stdAddChar (pairing ξ (y - x))) * (a x * conj (a y)) := by
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun y _ => (sum_mul _ _ _).symm
    _ = ∑ x, ((p : ℝ) : ℂ) ^ 2 * (a x * conj (a x)) := by
        refine sum_congr rfl fun x _ => ?_
        simp only [sum_stdAddChar_pairing, sub_eq_zero, ite_mul, zero_mul, sum_ite_eq',
          mem_univ, ite_true, Complex.ofReal_natCast]
    _ = ((p : ℝ) : ℂ) ^ 2 * ∑ x, a x * conj (a x) := by rw [mul_sum]
    _ = _ := by rw [Complex.ofReal_pow]

variable {G : Type*} [Group G] [Fintype G] (n : ZMod p × ZMod p → G)

def fourierCoeff (φ : G → ℂ) (ξ : ZMod p × ZMod p) (g : G) : ℂ :=
  ((p : ℂ) ^ 2)⁻¹ * ∑ x, ZMod.stdAddChar (-pairing ξ x) * φ (g * n x)

def spectralMass (φ : G → ℂ) (ξ : ZMod p × ZMod p) : ℝ := ∑ g, ‖fourierCoeff n φ ξ g‖ ^ 2

theorem spectralMass_nonneg (φ : G → ℂ) (ξ : ZMod p × ZMod p) : 0 ≤ spectralMass n φ ξ :=
  sum_nonneg fun _ _ => by positivity

theorem sum_spectralMass (φ : G → ℂ) : ∑ ξ, spectralMass n φ ξ = l2Norm φ ^ 2 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  unfold spectralMass fourierCoeff
  rw [sum_comm]
  have e : ∀ g, ∑ ξ, ‖((p : ℂ) ^ 2)⁻¹ * ∑ x, ZMod.stdAddChar (-pairing ξ x) * φ (g * n x)‖ ^ 2 =
      ((p : ℝ) ^ 2)⁻¹ * ∑ x, ‖φ (g * n x)‖ ^ 2 := fun g => by
    have h := sum_norm_sq_fourier (fun x => φ (g * n x))
    beta_reduce at h
    simp only [norm_mul, mul_pow]
    rw [← mul_sum, h, norm_inv, norm_pow, Complex.norm_natCast]
    have hp2 : (p : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hp
    field_simp
  rw [sum_congr rfl fun g _ => e g, ← mul_sum, sum_comm]
  have e2 : ∀ x : ZMod p × ZMod p, ∑ g, ‖φ (g * n x)‖ ^ 2 = l2Norm φ ^ 2 := fun x => by
    rw [l2Norm_sq]
    exact Fintype.sum_equiv (Equiv.mulRight (n x)) _ _ fun _ => rfl
  have hpp : ((p : ℝ) ^ 2)⁻¹ * ((p * p : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_mul, ← sq, inv_mul_cancel₀ (pow_ne_zero 2 hp)]
  rw [sum_congr rfl fun x _ => e2 x, sum_const, card_univ, Fintype.card_prod, ZMod.card,
    nsmul_eq_mul, ← mul_assoc, hpp, one_mul]

omit [Fintype G] in
theorem fourierCoeff_sub (φ φ' : G → ℂ) (ξ : ZMod p × ZMod p) (g : G) :
    fourierCoeff n (φ - φ') ξ g = fourierCoeff n φ ξ g - fourierCoeff n φ' ξ g := by
  simp only [fourierCoeff, Pi.sub_apply, mul_sub, sum_sub_distrib]

omit [Fintype G] in
theorem fourierCoeff_rightTranslate (hn : ∀ x y, n (x + y) = n x * n y) (φ : G → ℂ)
    (y ξ : ZMod p × ZMod p) (g : G) :
    fourierCoeff n (rightTranslate (n y) φ) ξ g =
      ZMod.stdAddChar (pairing ξ y) * fourierCoeff n φ ξ g := by
  unfold fourierCoeff rightTranslate
  rw [mul_left_comm]
  congr 1
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight y) _ _ fun x => ?_
  have e : pairing ξ y + -pairing ξ (x + y) = -pairing ξ x := by
    rw [pairing_add]
    ring
  simp only [Equiv.coe_addRight]
  rw [hn, ← mul_assoc g, ← mul_assoc, ← AddChar.map_add_eq_mul, e]

theorem spectralMass_rightTranslate_sub (hn : ∀ x y, n (x + y) = n x * n y) (φ : G → ℂ)
    (y ξ : ZMod p × ZMod p) :
    spectralMass n (rightTranslate (n y) φ - φ) ξ =
      ‖(ZMod.stdAddChar (pairing ξ y) : ℂ) - 1‖ ^ 2 * spectralMass n φ ξ := by
  unfold spectralMass
  rw [mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [fourierCoeff_sub, fourierCoeff_rightTranslate n hn, ← sub_one_mul, norm_mul, mul_pow]

theorem displacement_sq_eq_sum (hn : ∀ x y, n (x + y) = n x * n y) (φ : G → ℂ)
    (y : ZMod p × ZMod p) :
    displacement (n y) φ ^ 2 =
      ∑ ξ, ‖(ZMod.stdAddChar (pairing ξ y) : ℂ) - 1‖ ^ 2 * spectralMass n φ ξ := by
  rw [displacement, ← sum_spectralMass n]
  exact sum_congr rfl fun ξ _ => spectralMass_rightTranslate_sub n hn φ y ξ

omit [Fintype G] in
theorem fourierCoeff_rightTranslate_of_conj (u : G) (M : ZMod p × ZMod p ≃ ZMod p × ZMod p)
    (M' : ZMod p × ZMod p → ZMod p × ZMod p) (hM : ∀ x, n (M x) * u = u * n x)
    (hM' : ∀ ξ x, pairing ξ (M x) = pairing (M' ξ) x) (φ : G → ℂ) (ξ : ZMod p × ZMod p)
    (g : G) : fourierCoeff n (rightTranslate u φ) ξ g = fourierCoeff n φ (M' ξ) (g * u) := by
  unfold fourierCoeff rightTranslate
  congr 1
  refine (Fintype.sum_equiv M (fun x => ZMod.stdAddChar (-pairing (M' ξ) x) * φ (g * u * n x))
    (fun x => ZMod.stdAddChar (-pairing ξ x) * φ (g * n x * u)) fun x => ?_).symm
  rw [hM', mul_assoc g (n (M x)) u, hM, ← mul_assoc]

theorem spectralMass_rightTranslate_of_conj (u : G) (M : ZMod p × ZMod p ≃ ZMod p × ZMod p)
    (M' : ZMod p × ZMod p → ZMod p × ZMod p) (hM : ∀ x, n (M x) * u = u * n x)
    (hM' : ∀ ξ x, pairing ξ (M x) = pairing (M' ξ) x) (φ : G → ℂ) (ξ : ZMod p × ZMod p) :
    spectralMass n (rightTranslate u φ) ξ = spectralMass n φ (M' ξ) := by
  unfold spectralMass
  simp only [fourierCoeff_rightTranslate_of_conj n u M M' hM hM']
  exact Fintype.sum_equiv (Equiv.mulRight u) _ _ fun _ => rfl

theorem sum_abs_spectralMass_sub_le (φ φ' : G → ℂ) :
    ∑ ξ, |spectralMass n φ' ξ - spectralMass n φ ξ| ≤
      l2Norm (φ' - φ) * √(2 * (l2Norm φ' ^ 2 + l2Norm φ ^ 2)) := by
  have h1 : ∀ ξ, |spectralMass n φ' ξ - spectralMass n φ ξ| ≤
      ∑ g, ‖fourierCoeff n φ' ξ g - fourierCoeff n φ ξ g‖ *
        (‖fourierCoeff n φ' ξ g‖ + ‖fourierCoeff n φ ξ g‖) := by
    intro ξ
    unfold spectralMass
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun g _ => ?_)
    have e : ‖fourierCoeff n φ' ξ g‖ ^ 2 - ‖fourierCoeff n φ ξ g‖ ^ 2 =
        (‖fourierCoeff n φ' ξ g‖ - ‖fourierCoeff n φ ξ g‖) *
          (‖fourierCoeff n φ' ξ g‖ + ‖fourierCoeff n φ ξ g‖) := by ring
    rw [e, abs_mul, abs_of_nonneg (by positivity :
      0 ≤ ‖fourierCoeff n φ' ξ g‖ + ‖fourierCoeff n φ ξ g‖)]
    exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (by positivity)
  have hA : ∑ q : (ZMod p × ZMod p) × G,
      ‖fourierCoeff n φ' q.1 q.2 - fourierCoeff n φ q.1 q.2‖ ^ 2 = l2Norm (φ' - φ) ^ 2 := by
    rw [← sum_spectralMass n (φ' - φ), Fintype.sum_prod_type]
    refine sum_congr rfl fun ξ _ => ?_
    unfold spectralMass
    refine sum_congr rfl fun g _ => ?_
    rw [fourierCoeff_sub]
  have hB : ∑ q : (ZMod p × ZMod p) × G,
      (‖fourierCoeff n φ' q.1 q.2‖ + ‖fourierCoeff n φ q.1 q.2‖) ^ 2 ≤
        2 * (l2Norm φ' ^ 2 + l2Norm φ ^ 2) := by
    rw [← sum_spectralMass n φ', ← sum_spectralMass n φ, Fintype.sum_prod_type]
    unfold spectralMass
    dsimp only
    rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun ξ _ => ?_
    rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun g _ => ?_
    nlinarith [sq_nonneg (‖fourierCoeff n φ' ξ g‖ - ‖fourierCoeff n φ ξ g‖)]
  calc ∑ ξ, |spectralMass n φ' ξ - spectralMass n φ ξ|
      ≤ ∑ ξ, ∑ g, ‖fourierCoeff n φ' ξ g - fourierCoeff n φ ξ g‖ *
          (‖fourierCoeff n φ' ξ g‖ + ‖fourierCoeff n φ ξ g‖) := sum_le_sum fun ξ _ => h1 ξ
    _ = ∑ q : (ZMod p × ZMod p) × G, ‖fourierCoeff n φ' q.1 q.2 - fourierCoeff n φ q.1 q.2‖ *
          (‖fourierCoeff n φ' q.1 q.2‖ + ‖fourierCoeff n φ q.1 q.2‖) :=
        (Fintype.sum_prod_type' _).symm
    _ ≤ √(∑ q : (ZMod p × ZMod p) × G,
            ‖fourierCoeff n φ' q.1 q.2 - fourierCoeff n φ q.1 q.2‖ ^ 2) *
          √(∑ q : (ZMod p × ZMod p) × G,
            (‖fourierCoeff n φ' q.1 q.2‖ + ‖fourierCoeff n φ q.1 q.2‖) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ l2Norm (φ' - φ) * √(2 * (l2Norm φ' ^ 2 + l2Norm φ ^ 2)) := by
        rw [hA, Real.sqrt_sq (l2Norm_nonneg _)]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hB) (l2Norm_nonneg _)

end

end B0116
