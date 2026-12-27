module

public import B0172.Kernel.FirstVariation
public import B0172.Propeller.Restriction
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set Real
open scoped RealInnerProductSpace

variable {n k : ℕ}

local notation "γ" => stdGaussian (EuclideanSpace ℝ (Fin n))

theorem gram_det_smul_add (x y : EuclideanSpace ℝ (Fin n)) (p q r s : ℝ) :
    ‖p • x + q • y‖ ^ 2 * ‖r • x + s • y‖ ^ 2 - ⟪p • x + q • y, r • x + s • y⟫ ^ 2 =
      (p * s - q * r) ^ 2 * (‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm x y]
  ring

theorem gram_det_smul (v : EuclideanSpace ℝ (Fin n)) (r s : ℝ) :
    ‖r • v‖ ^ 2 * ‖s • v‖ ^ 2 - ⟪r • v, s • v⟫ ^ 2 = 0 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [real_inner_smul_left, real_inner_smul_right]
  ring

theorem affineIndependent_of_gram_pos {p₁ p₂ p₃ : EuclideanSpace ℝ (Fin n)}
    (h : 0 < ‖p₂ - p₁‖ ^ 2 * ‖p₃ - p₁‖ ^ 2 - ⟪p₂ - p₁, p₃ - p₁⟫ ^ 2) :
    AffineIndependent ℝ ![p₁, p₂, p₃] := by
  rw [affineIndependent_iff_not_collinear_set]
  intro hcol
  rw [collinear_iff_of_mem (p₀ := p₁) (by simp)] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨r₂, hr₂⟩ := hv p₂ (by simp)
  obtain ⟨r₃, hr₃⟩ := hv p₃ (by simp)
  have e2 : p₂ - p₁ = r₂ • v := by rw [hr₂, vadd_eq_add, add_sub_cancel_right]
  have e3 : p₃ - p₁ = r₃ • v := by rw [hr₃, vadd_eq_add, add_sub_cancel_right]
  rw [e2, e3, gram_det_smul] at h
  exact lt_irrefl _ h

theorem kernelMoment_eq_of_null {B : Matrix (Fin k) (Fin k) ℝ}
    {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A) {a b e : Fin k}
    (hab : a ≠ b) (hbe : b ≠ e) (hae : a ≠ e)
    (hnull : ∀ m ∉ ({a, b, e} : Finset (Fin k)), γ (A m) = 0) (m : Fin k) :
    kernelMoment B A m = (B m a - B m e) • moment (A a) + (B m b - B m e) • moment (A b) := by
  have h0 : ∀ l ∉ ({a, b, e} : Finset (Fin k)), moment (A l) = 0 :=
    fun l hl ↦ moment_eq_zero_of_null (hnull l hl)
  have hs := sum_moment hA
  rw [← Finset.sum_subset (Finset.subset_univ ({a, b, e} : Finset (Fin k)))
    fun l _ hl ↦ h0 l hl, Finset.sum_insert (by simp [hab, hae]), Finset.sum_pair hbe] at hs
  have he : moment (A e) = -(moment (A a) + moment (A b)) := by
    rw [← sub_eq_zero, sub_neg_eq_add]
    rw [← hs]
    abel
  rw [kernelMoment, ← Finset.sum_subset (Finset.subset_univ ({a, b, e} : Finset (Fin k)))
    fun l _ hl ↦ by rw [h0 l hl, smul_zero], Finset.sum_insert (by simp [hab, hae]),
    Finset.sum_pair hbe, he]
  simp only [smul_neg, smul_add, sub_smul]
  abel

theorem kernel_structure {B : Matrix (Fin k) (Fin k) ℝ} (hB : B.PosSemidef) {ε : ℝ}
    (hε : ∀ i j, |B i j - if i = j then 1 else 0| ≤ ε) (hε24 : ε ≤ 1 / 24)
    {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A)
    (hmax : ∀ A' : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A' →
      kernelValue B A' ≤ kernelValue B A)
    {a b e : Fin k} (hab : a ≠ b) (hbe : b ≠ e) (hae : a ≠ e)
    (hD : 1 / 100 ≤ ‖moment (A a)‖ ^ 2 * ‖moment (A b)‖ ^ 2 - ⟪moment (A a), moment (A b)⟫ ^ 2)
    (hnull : ∀ m ∉ ({a, b, e} : Finset (Fin k)), γ (A m) = 0) :
    ∃ J : Finset (Fin k), J.card = 3 ∧ AffineIndependent ℝ (fun j : J ↦ kernelMoment B A j) ∧
      (∀ m ∈ J, A m =ᵐ[γ] scoreCell (kernelMoment B A) J m) ∧ ∀ m ∉ J, γ (A m) = 0 := by
  set w := kernelMoment B A with hw
  have hwm := kernelMoment_eq_of_null (B := B) hA hab hbe hae hnull
  have hb : ∀ i j, |B i j - if i = j then 1 else 0| ≤ 1 / 24 := fun i j ↦ (hε i j).trans hε24
  have bnd : ∀ i j, (if i = j then (1 : ℝ) else 0) - 1 / 24 ≤ B i j ∧
      B i j ≤ (if i = j then (1 : ℝ) else 0) + 1 / 24 := fun i j ↦ by
    have := abs_le.1 (hb i j)
    constructor <;> linarith
  have baa := bnd a a
  have bab := bnd a b
  have bae := bnd a e
  have bba := bnd b a
  have bbb := bnd b b
  have bbe := bnd b e
  have bea := bnd e a
  have beb := bnd e b
  have bee := bnd e e
  simp only [ite_true, hab, hbe, hae, Ne.symm hab, Ne.symm hbe, Ne.symm hae,
    ite_false]
    at baa bab bae bba bbb bbe bea beb bee
  set c₁₁ := (B b a - B b e) - (B a a - B a e)
  set c₁₂ := (B b b - B b e) - (B a b - B a e)
  set c₂₁ := (B e a - B e e) - (B a a - B a e)
  set c₂₂ := (B e b - B e e) - (B a b - B a e)
  have e1 : w b - w a = c₁₁ • moment (A a) + c₁₂ • moment (A b) := by
    rw [hw, hwm, hwm]
    simp only [c₁₁, c₁₂, sub_smul]
    abel
  have e2 : w e - w a = c₂₁ • moment (A a) + c₂₂ • moment (A b) := by
    rw [hw, hwm, hwm]
    simp only [c₂₁, c₂₂, sub_smul]
    abel
  have hdet : 2 ≤ c₁₁ * c₂₂ - c₁₂ * c₂₁ := by
    have h1 : c₁₁ ≤ -5 / 6 := by simp only [c₁₁]; linarith
    have h2 : c₂₂ ≤ -5 / 6 := by simp only [c₂₂]; linarith
    have h3 : 5 / 6 ≤ c₁₂ := by simp only [c₁₂]; linarith
    have h4 : c₂₁ ≤ -11 / 6 := by simp only [c₂₁]; linarith
    have p1 := mul_nonneg (by linarith : (0 : ℝ) ≤ -c₁₁ - 5 / 6)
      (by linarith : (0 : ℝ) ≤ -c₂₂ - 5 / 6)
    have p2 := mul_nonneg (by linarith : (0 : ℝ) ≤ c₁₂ - 5 / 6)
      (by linarith : (0 : ℝ) ≤ -c₂₁ - 11 / 6)
    nlinarith
  have hG : 0 < ‖w b - w a‖ ^ 2 * ‖w e - w a‖ ^ 2 - ⟪w b - w a, w e - w a⟫ ^ 2 := by
    rw [e1, e2, gram_det_smul_add]
    have : (0 : ℝ) < (c₁₁ * c₂₂ - c₁₂ * c₂₁) ^ 2 := by positivity
    have hD0 : (0 : ℝ) < 1 / 100 := by norm_num
    exact mul_pos this (by linarith)
  have hne : ∀ x y : EuclideanSpace ℝ (Fin n), ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2 ≠ 0 → x ≠ 0 := by
    intro x y h hx
    apply h
    rw [hx, norm_zero, inner_zero_left]
    ring
  have hne' : ∀ x y : EuclideanSpace ℝ (Fin n), ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2 ≠ 0 → y ≠ 0 := by
    intro x y h hy
    apply h
    rw [hy, norm_zero, inner_zero_right]
    ring
  have hba : w b - w a ≠ 0 := hne _ _ hG.ne'
  have hea : w e - w a ≠ 0 := hne' _ _ hG.ne'
  have heb : w e - w b ≠ 0 := by
    intro h
    have : w e - w a = w b - w a := by
      rw [← sub_add_sub_cancel (w e) (w b) (w a), h, zero_add]
    rw [this] at hG
    have h0 : ‖w b - w a‖ ^ 2 * ‖w b - w a‖ ^ 2 - ⟪w b - w a, w b - w a⟫ ^ 2 = 0 := by
      rw [real_inner_self_eq_norm_sq]
      ring
    linarith
  set J : Finset (Fin k) := {a, b, e} with hJ
  have hmemJ : ∀ j ∈ J, j = a ∨ j = b ∨ j = e := fun j hj ↦ by simpa [hJ] using hj
  refine ⟨J, Finset.card_eq_three.2 ⟨a, b, e, hab, hae, hbe, rfl⟩, ?_, ?_, hnull⟩
  · have hind := affineIndependent_of_gram_pos hG
    set f : J → Fin 3 := fun j ↦ if (j : Fin k) = a then 0 else if (j : Fin k) = b then 1 else 2
    have hf : Function.Injective f := by
      intro x y hxy
      rcases hmemJ x x.2 with hx | hx | hx <;> rcases hmemJ y y.2 with hy | hy | hy <;>
        simp only [f, hx, hy, ite_true, hab, Ne.symm hab, Ne.symm hbe,
          Ne.symm hae,
          ite_false] at hxy <;>
        first
        | exact Subtype.ext (hx.trans hy.symm)
        | exact absurd hxy (by decide)
    have hcomp := hind.comp_embedding ⟨f, hf⟩
    convert hcomp using 1
    funext j
    rcases hmemJ j j.2 with hj | hj | hj <;>
      simp [f, hj, Ne.symm hab, Ne.symm hbe, Ne.symm hae]
  · have hsub : ∀ m, ∀ᵐ x ∂γ, x ∈ A m → x ∈ scoreCell w J m := by
      intro m
      have h := ae_all_iff.2 fun j ↦ ae_inner_kernelMoment_le_of_maximal hB hA hmax m j
      filter_upwards [h] with x hx hxm
      exact fun j _ ↦ hx j hxm
    have hout : ∀ᵐ x ∂γ, ∀ l ∉ J, x ∉ A l := by
      rw [ae_all_iff]
      intro l
      by_cases hl : l ∈ J
      · exact ae_of_all _ fun x h ↦ absurd hl h
      · have := (measure_eq_zero_iff_ae_notMem).1 (hnull l hl)
        filter_upwards [this] with x hx _ using hx
    have hdist : ∀ᵐ x ∂γ, ⟪w b - w a, x⟫ ≠ 0 ∧ ⟪w e - w a, x⟫ ≠ 0 ∧ ⟪w e - w b, x⟫ ≠ 0 := by
      have h1 := (measure_eq_zero_iff_ae_notMem).1 (stdGaussian_inner_eq_zero hba)
      have h2 := (measure_eq_zero_iff_ae_notMem).1 (stdGaussian_inner_eq_zero hea)
      have h3 := (measure_eq_zero_iff_ae_notMem).1 (stdGaussian_inner_eq_zero heb)
      filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
      exact ⟨hx1, hx2, hx3⟩
    intro m hm
    filter_upwards [hA.2, hout, hdist, ae_all_iff.2 hsub] with x hx hxo hxd hxs
    refine ⟨fun h ↦ hxs m h, fun h ↦ ?_⟩
    obtain ⟨l, hl, _⟩ := hx
    have hlJ : l ∈ J := by
      by_contra h'
      exact hxo l h' hl
    have hl' := hxs l hl
    by_cases hlm : l = m
    · exact hlm ▸ hl
    exfalso
    have i1 := h l hlJ
    have i2 := hl' m hm
    have heq : ⟪w l, x⟫ = ⟪w m, x⟫ := le_antisymm i1 i2
    obtain ⟨hx1, hx2, hx3⟩ := hxd
    rcases hmemJ l hlJ with rfl | rfl | rfl <;> rcases hmemJ m hm with rfl | rfl | rfl
    · exact hlm rfl
    · exact hx1 (by rw [inner_sub_left, heq, sub_self])
    · exact hx2 (by rw [inner_sub_left, heq, sub_self])
    · exact hx1 (by rw [inner_sub_left, heq, sub_self])
    · exact hlm rfl
    · exact hx3 (by rw [inner_sub_left, heq, sub_self])
    · exact hx2 (by rw [inner_sub_left, heq, sub_self])
    · exact hx3 (by rw [inner_sub_left, heq, sub_self])
    · exact hlm rfl

end B0172
