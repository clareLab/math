module

public import SelbergDefinitions.Interpolation.Moments
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

noncomputable section

open Finset Real Matrix

namespace Selberg.Interpolation

theorem mem_primesIn {X H : ℝ} (_hX : 0 ≤ X) {p : ℕ} :
    p ∈ primesIn X H ↔ p.Prime ∧ X ≤ p ∧ (p : ℝ) < X + H := by
  unfold primesIn
  rw [mem_filter, mem_Ico, Nat.ceil_le, Nat.lt_ceil]
  tauto

theorem coord_mem {X H x : ℝ} (hH : 0 < H) (h₀ : X ≤ x) (h₁ : x < X + H) :
    0 ≤ coord X H x ∧ coord X H x < 1 :=
  ⟨div_nonneg (sub_nonneg.mpr h₀) hH.le, (div_lt_one hH).mpr (by linarith)⟩

theorem smul_moment_poly (J : ℕ) (X H : ℝ) (a : Fin J → ℂ) :
    (((Real.log X / H : ℝ) : ℂ)) • moment J X H (fun p => ∑ r' : Fin J, a r' * (coord X H p : ℂ) ^ r'.val) =
      (gram J X H).map Complex.ofReal *ᵥ a := by
  ext r
  simp only [moment, gram, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, map_apply, of_apply]
  push_cast
  simp_rw [mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun r' _ => sum_congr rfl fun p _ => ?_
  rw [pow_add]
  ring

theorem moment_poly (J : ℕ) {X H : ℝ} (hX : 1 < X) (hH : 0 < H) (a : Fin J → ℂ) :
    moment J X H (fun p => ∑ r' : Fin J, a r' * (coord X H p : ℂ) ^ r'.val) =
      (((Real.log X / H : ℝ) : ℂ))⁻¹ • ((gram J X H).map Complex.ofReal *ᵥ a) := by
  have hc : (((Real.log X / H : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_pos (Real.log_pos hX) hH).ne'
  rw [← smul_moment_poly, smul_smul, inv_mul_cancel₀ hc, one_smul]

theorem recover_poly (J : ℕ) {X H : ℝ} (hX : 1 < X) (hH : 0 < H)
    (hdet : IsUnit (gram J X H).det) (a : Fin J → ℂ) (x : ℝ) :
    recover J X H (moment J X H (fun p => ∑ r' : Fin J, a r' * (coord X H p : ℂ) ^ r'.val)) x =
      ∑ r : Fin J, a r * (coord X H x : ℂ) ^ r.val := by
  have hl : (Real.log X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hX).ne'
  have hH' : (H : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH.ne'
  have hinv : ((gram J X H)⁻¹).map Complex.ofReal * (gram J X H).map Complex.ofReal = 1 := by
    change ((gram J X H)⁻¹).map Complex.ofRealHom * (gram J X H).map Complex.ofRealHom = 1
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ hdet]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  rw [recover, moment_poly J hX hH, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hinv,
    Matrix.one_mulVec, mul_sum]
  apply sum_congr rfl
  intro r _
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast
  field_simp

theorem moment_norm_le (J : ℕ) {X H G : ℝ} (hX : 0 ≤ X) (hH : 0 < H) (g : ℕ → ℂ)
    (hg : ∀ p ∈ primesIn X H, ‖g p‖ ≤ G) (r : Fin J) :
    ‖moment J X H g r‖ ≤ (primesIn X H).card * G := by
  unfold moment
  apply (norm_sum_le _ _).trans
  calc _ ≤ ∑ _p ∈ primesIn X H, G := by
        apply sum_le_sum
        intro p hp
        have hm := (mem_primesIn hX).mp hp
        have hc := coord_mem hH hm.2.1 hm.2.2
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hc.1 hc.2.le)).trans (hg p hp)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem recover_norm_le (J : ℕ) {X H K Z x : ℝ} (hX : 1 < X) (hH : 0 < H) (hK : 0 ≤ K)
    (hinv : ∀ r r', |(gram J X H)⁻¹ r r'| ≤ K) (z : Fin J → ℂ) (hz : ∀ r, ‖z r‖ ≤ Z)
    (h₀ : X ≤ x) (h₁ : x < X + H) :
    ‖recover J X H z x‖ ≤ Real.log X / H * (J * (J * (K * Z))) := by
  have hc := coord_mem hH h₀ h₁
  have hl : 0 ≤ Real.log X / H := div_nonneg (Real.log_nonneg hX.le) hH.le
  unfold recover
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl]
  apply mul_le_mul_of_nonneg_left _ hl
  apply (norm_sum_le _ _).trans
  calc _ ≤ ∑ _r : Fin J, (J * (K * Z) : ℝ) := by
        apply sum_le_sum
        intro r _
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc.1]
        apply (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hc.1 hc.2.le)).trans
        simp only [mulVec, dotProduct, map_apply]
        apply (norm_sum_le _ _).trans
        calc _ ≤ ∑ _r' : Fin J, K * Z := by
              apply sum_le_sum
              intro r' _
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul (hinv r r') (hz r') (norm_nonneg _) hK
          _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem sq_sum_sub_sq_sum (S : Finset ℕ) (v : ℕ → ℝ) :
    (S.card : ℝ) * ∑ p ∈ S, v p ^ 2 - (∑ p ∈ S, v p) ^ 2 =
      (∑ p ∈ S, ∑ q ∈ S, (v p - v q) ^ 2) / 2 := by
  have h : ∑ p ∈ S, ∑ q ∈ S, (v p - v q) ^ 2 =
      ∑ p ∈ S, ∑ q ∈ S, (v p ^ 2 + v q ^ 2 - 2 * (v p * v q)) :=
    sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
  rw [h]
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_mul, sq]
  ring

theorem cross_le_sum_sq {S A₁ A₂ : Finset ℕ} (h₁ : A₁ ⊆ S) (h₂ : A₂ ⊆ S) (v : ℕ → ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hsep : ∀ p ∈ A₁, ∀ q ∈ A₂, v p + δ ≤ v q) :
    2 * ((A₁.card : ℝ) * A₂.card * δ ^ 2) ≤ ∑ p ∈ S, ∑ q ∈ S, (v p - v q) ^ 2 := by
  have hdisj : Disjoint (A₁ ×ˢ A₂) (A₂ ×ˢ A₁) := by
    rw [Finset.disjoint_left]
    rintro ⟨p, q⟩ h h'
    simp only [mem_product] at h h'
    have := hsep p h.1 q h.2
    have := hsep q h'.2 p h'.1
    linarith
  have hsub : A₁ ×ˢ A₂ ∪ A₂ ×ˢ A₁ ⊆ S ×ˢ S := by
    rintro ⟨p, q⟩ h
    simp only [mem_union, mem_product] at h ⊢
    rcases h with h | h
    · exact ⟨h₁ h.1, h₂ h.2⟩
    · exact ⟨h₂ h.1, h₁ h.2⟩
  have hf : ∀ x ∈ S ×ˢ S, 0 ≤ (v x.1 - v x.2) ^ 2 := fun _ _ => sq_nonneg _
  have h12 : (A₁.card : ℝ) * A₂.card * δ ^ 2 ≤ ∑ x ∈ A₁ ×ˢ A₂, (v x.1 - v x.2) ^ 2 := by
    calc (A₁.card : ℝ) * A₂.card * δ ^ 2 = ∑ _x ∈ A₁ ×ˢ A₂, δ ^ 2 := by
          rw [sum_const, card_product, nsmul_eq_mul]; push_cast; ring
      _ ≤ _ := sum_le_sum fun x hx => by
          rw [mem_product] at hx
          have := hsep x.1 hx.1 x.2 hx.2
          nlinarith
  have h21 : (A₁.card : ℝ) * A₂.card * δ ^ 2 ≤ ∑ x ∈ A₂ ×ˢ A₁, (v x.1 - v x.2) ^ 2 := by
    calc (A₁.card : ℝ) * A₂.card * δ ^ 2 = ∑ _x ∈ A₂ ×ˢ A₁, δ ^ 2 := by
          rw [sum_const, card_product, nsmul_eq_mul]; push_cast; ring
      _ ≤ _ := sum_le_sum fun x hx => by
          rw [mem_product] at hx
          have := hsep x.2 hx.2 x.1 hx.1
          nlinarith
  rw [← sum_product' (f := fun p q => (v p - v q) ^ 2)]
  calc 2 * ((A₁.card : ℝ) * A₂.card * δ ^ 2) ≤
        ∑ x ∈ A₁ ×ˢ A₂, (v x.1 - v x.2) ^ 2 + ∑ x ∈ A₂ ×ˢ A₁, (v x.1 - v x.2) ^ 2 := by linarith
    _ = ∑ x ∈ A₁ ×ˢ A₂ ∪ A₂ ×ˢ A₁, (v x.1 - v x.2) ^ 2 := (sum_union hdisj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun x hx _ => hf x hx

theorem gram_two_inv_le {X H B c : ℝ} (hX : 1 < X) (hH : 0 < H) (hc : 0 < c)
    (hB : ((primesIn X H).card : ℝ) ≤ B * H / Real.log X)
    {A₁ A₂ : Finset ℕ} (h₁ : A₁ ⊆ primesIn X H) (h₂ : A₂ ⊆ primesIn X H)
    (hsep : ∀ p ∈ A₁, ∀ q ∈ A₂, coord X H p + 1 / 3 ≤ coord X H q)
    (hA₁ : c * H / Real.log X ≤ A₁.card) (hA₂ : c * H / Real.log X ≤ A₂.card) :
    IsUnit (gram 2 X H).det ∧ ∀ r r', |(gram 2 X H)⁻¹ r r'| ≤ 9 * B / c ^ 2 := by
  set S := primesIn X H
  set L := Real.log X
  have hL : 0 < L := Real.log_pos hX
  have hX0 : (0:ℝ) ≤ X := by linarith
  have hv : ∀ p ∈ S, 0 ≤ coord X H p ∧ coord X H p < 1 := fun p hp =>
    coord_mem hH ((mem_primesIn hX0).mp hp).2.1 ((mem_primesIn hX0).mp hp).2.2
  have hsum_le : ∀ n : ℕ, 0 ≤ ∑ p ∈ S, coord X H p ^ n ∧ ∑ p ∈ S, coord X H p ^ n ≤ S.card := by
    intro n
    refine ⟨sum_nonneg fun p hp => pow_nonneg (hv p hp).1 n, ?_⟩
    calc ∑ p ∈ S, coord X H p ^ n ≤ ∑ _p ∈ S, (1:ℝ) :=
          sum_le_sum fun p hp => pow_le_one₀ (hv p hp).1 (hv p hp).2.le
      _ = S.card := by simp
  have hcard : (S.card : ℝ) * L / H ≤ B := by
    rw [le_div_iff₀ hL] at hB
    rw [div_le_iff₀ hH]
    linarith
  have hk : 0 ≤ L / H := div_nonneg hL.le hH.le
  have hent : ∀ r r' : Fin 2, 0 ≤ gram 2 X H r r' ∧ gram 2 X H r r' ≤ B := by
    intro r r'
    simp only [gram, of_apply]
    obtain ⟨h0, h1⟩ := hsum_le (r.val + r'.val)
    refine ⟨mul_nonneg hk h0, ?_⟩
    calc L / H * ∑ p ∈ S, coord X H p ^ (r.val + r'.val) ≤ L / H * S.card :=
          mul_le_mul_of_nonneg_left h1 hk
      _ = S.card * L / H := by ring
      _ ≤ B := hcard
  have hdisc : (A₁.card : ℝ) * A₂.card * (1/3) ^ 2 ≤
      S.card * ∑ p ∈ S, coord X H p ^ 2 - (∑ p ∈ S, coord X H p) ^ 2 := by
    have h1 := sq_sum_sub_sq_sum S (coord X H ·)
    have h2 := cross_le_sum_sq h₁ h₂ (coord X H ·) (by norm_num : (0:ℝ) < 1/3) hsep
    linarith
  have hdet : (gram 2 X H).det =
      (L / H) ^ 2 * (S.card * ∑ p ∈ S, coord X H p ^ 2 - (∑ p ∈ S, coord X H p) ^ 2) := by
    rw [det_fin_two]
    simp only [gram, of_apply, Fin.val_zero, Fin.val_one, add_zero, zero_add, pow_zero, pow_one,
      sum_const, nsmul_eq_mul, mul_one]
    ring
  have hAA : (c * H / L) ^ 2 ≤ (A₁.card : ℝ) * A₂.card := by
    have h0 : 0 ≤ c * H / L := by positivity
    rw [sq]
    exact mul_le_mul hA₁ hA₂ h0 (h0.trans hA₁)
  have hdet_ge : c ^ 2 / 9 ≤ (gram 2 X H).det := by
    rw [hdet]
    have h3 : (L / H) ^ 2 * ((c * H / L) ^ 2 * (1/3) ^ 2) = c ^ 2 / 9 := by
      field_simp
      ring
    rw [← h3]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    nlinarith
  have hdpos : 0 < (gram 2 X H).det := lt_of_lt_of_le (by positivity) hdet_ge
  refine ⟨isUnit_iff_ne_zero.mpr hdpos.ne', fun r r' => ?_⟩
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, abs_mul,
    abs_inv, abs_of_pos hdpos]
  have hadj : |(gram 2 X H).adjugate r r'| ≤ B := by
    rw [adjugate_fin_two]
    fin_cases r <;> fin_cases r' <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_one,
      empty_val', cons_val_fin_one, abs_neg] <;>
    first
    | exact (abs_of_nonneg (hent _ _).1).trans_le (hent _ _).2
  calc ((gram 2 X H).det)⁻¹ * |(gram 2 X H).adjugate r r'| ≤ (c ^ 2 / 9)⁻¹ * B :=
        mul_le_mul (inv_anti₀ (by positivity) hdet_ge) hadj (abs_nonneg _) (by positivity)
    _ = 9 * B / c ^ 2 := by field_simp

end Selberg.Interpolation
