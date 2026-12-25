module

public import B0116.Metric.Ultralimit
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

namespace B0116

open MeasureTheory Filter Topology

noncomputable section

theorem le_sqrt_mul_of_forall {c x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ t : ℝ, 0 < t → 2 * c ≤ t * x + y / t) : c ≤ √x * √y := by
  rcases hx.eq_or_lt with hx0 | hx'
  · rw [← hx0, Real.sqrt_zero, zero_mul]
    by_contra hc
    rw [not_le] at hc
    have h1 := h ((y + 1) / c) (by positivity)
    rw [← hx0, mul_zero, zero_add, div_div_eq_mul_div] at h1
    have h3 : y * c / (y + 1) < 2 * c := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  rcases hy.eq_or_lt with hy0 | hy'
  · rw [← hy0, Real.sqrt_zero, mul_zero]
    by_contra hc
    rw [not_le] at hc
    have h1 := h (c / (x + 1)) (by positivity)
    rw [← hy0, zero_div, add_zero] at h1
    have h3 : c / (x + 1) * x < 2 * c := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have hsx := Real.sqrt_pos.2 hx'
  have hsy := Real.sqrt_pos.2 hy'
  have h1 := h (√y / √x) (by positivity)
  have ex : √x * √x = x := Real.mul_self_sqrt hx
  have ey : √y * √y = y := Real.mul_self_sqrt hy
  have e1 : √y / √x * x = √x * √y := by
    rw [div_mul_eq_mul_div, div_eq_iff hsx.ne']
    linear_combination (-√y) * ex
  have e2 : y / (√y / √x) = √x * √y := by
    rw [div_div_eq_mul_div, div_eq_iff hsy.ne']
    linear_combination (-√x) * ey
  rw [e1, e2] at h1
  linarith

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem integrable_simple [IsFiniteMeasure μ] {β : Type*} (s : SimpleFunc α β) (φ : β → ℝ) :
    Integrable (fun a => φ (s a)) μ := by
  have h := (s.map φ).integrable_of_isFiniteMeasure (μ := μ)
  rwa [SimpleFunc.coe_map] at h

theorem integral_mul_le_sqrt {a b : α → ℝ} (ha : Integrable (fun x => a x ^ 2) μ)
    (hb : Integrable (fun x => b x ^ 2) μ) (hab : Integrable (fun x => a x * b x) μ) :
    ∫ x, a x * b x ∂μ ≤ √(∫ x, a x ^ 2 ∂μ) * √(∫ x, b x ^ 2 ∂μ) := by
  refine le_sqrt_mul_of_forall (integral_nonneg fun x => sq_nonneg _)
    (integral_nonneg fun x => sq_nonneg _) fun t ht => ?_
  have hpt : ∀ x, 2 * (a x * b x) ≤ t * a x ^ 2 + b x ^ 2 / t := by
    intro x
    have h : 0 ≤ (t * a x - b x) ^ 2 / t := by positivity
    have e : (t * a x - b x) ^ 2 / t = t * a x ^ 2 + b x ^ 2 / t - 2 * (a x * b x) := by
      field_simp
      ring
    linarith
  have h := integral_mono (hab.const_mul 2) ((ha.const_mul t).add (hb.div_const t)) hpt
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add (ha.const_mul t) (hb.div_const t), integral_const_mul,
    integral_div] at h
  exact h

structure SimpleL2 (μ : Measure α) (Y : Type*) where
  toFun : SimpleFunc α Y

namespace SimpleL2

theorem ext_apply {Y : Type*} {F G : SimpleL2 μ Y} (h : ∀ a, F.toFun a = G.toFun a) : F = G := by
  cases F
  cases G
  congr 1
  exact SimpleFunc.ext h

variable {Y : Type*} [MetricSpace Y]

def sqDist (F G : SimpleL2 μ Y) : ℝ := ∫ a, dist (F.toFun a) (G.toFun a) ^ 2 ∂μ

theorem sqDist_nonneg (F G : SimpleL2 μ Y) : 0 ≤ sqDist F G :=
  integral_nonneg fun _ => sq_nonneg _

variable [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
theorem sqDist_comm (F G : SimpleL2 μ Y) : sqDist F G = sqDist G F := by
  unfold sqDist
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  simp only [dist_comm]

theorem sqrt_sqDist_triangle (F G H : SimpleL2 μ Y) :
    √(sqDist F H) ≤ √(sqDist F G) + √(sqDist G H) := by
  let s := F.toFun.pair (G.toFun.pair H.toFun)
  have ia : Integrable (fun a => dist (F.toFun a) (G.toFun a) ^ 2) μ :=
    integrable_simple s fun w => dist w.1 w.2.1 ^ 2
  have ib : Integrable (fun a => dist (G.toFun a) (H.toFun a) ^ 2) μ :=
    integrable_simple s fun w => dist w.2.1 w.2.2 ^ 2
  have iab : Integrable (fun a => dist (F.toFun a) (G.toFun a) * dist (G.toFun a) (H.toFun a))
      μ :=
    integrable_simple s fun w => dist w.1 w.2.1 * dist w.2.1 w.2.2
  have ic : Integrable (fun a => dist (F.toFun a) (H.toFun a) ^ 2) μ :=
    integrable_simple s fun w => dist w.1 w.2.2 ^ 2
  have hcs := integral_mul_le_sqrt ia ib iab
  have hpt : ∀ a, dist (F.toFun a) (H.toFun a) ^ 2 ≤ dist (F.toFun a) (G.toFun a) ^ 2 +
      2 * (dist (F.toFun a) (G.toFun a) * dist (G.toFun a) (H.toFun a)) +
      dist (G.toFun a) (H.toFun a) ^ 2 := by
    intro a
    have h := dist_triangle (F.toFun a) (G.toFun a) (H.toFun a)
    have h0 := dist_nonneg (x := F.toFun a) (y := H.toFun a)
    nlinarith
  have hint := integral_mono ic ((ia.add (iab.const_mul 2)).add ib) hpt
  rw [integral_add' (ia.add (iab.const_mul 2)) ib, integral_add' ia (iab.const_mul 2)] at hint
  simp only [integral_const_mul] at hint
  have hA := sqDist_nonneg F G
  have hB := sqDist_nonneg G H
  have hsq : sqDist F H ≤ (√(sqDist F G) + √(sqDist G H)) ^ 2 := by
    have e1 := Real.sq_sqrt hA
    have e2 := Real.sq_sqrt hB
    unfold sqDist at e1 e2 hA hB ⊢
    nlinarith
  calc √(sqDist F H) ≤ √((√(sqDist F G) + √(sqDist G H)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = √(sqDist F G) + √(sqDist G H) := Real.sqrt_sq (by positivity)

instance : PseudoMetricSpace (SimpleL2 μ Y) where
  dist F G := √(sqDist F G)
  dist_self F := by
    show √(sqDist F F) = 0
    simp [sqDist]
  dist_comm F G := by
    show √(sqDist F G) = √(sqDist G F)
    rw [sqDist_comm]
  dist_triangle F G H := sqrt_sqDist_triangle F G H

theorem dist_def (F G : SimpleL2 μ Y) : dist F G = √(sqDist F G) := rfl

theorem dist_sq (F G : SimpleL2 μ Y) : dist F G ^ 2 = sqDist F G := by
  rw [dist_def, Real.sq_sqrt (sqDist_nonneg F G)]

section Mid

variable [CompleteSpace Y] [B0039.IsHadamard Y]

def midMap (F G : SimpleL2 μ Y) : SimpleL2 μ Y :=
  ⟨(F.toFun.pair G.toFun).map fun uv => B0039.mid uv.1 uv.2⟩

omit [IsFiniteMeasure μ] in
theorem midMap_apply (F G : SimpleL2 μ Y) (a : α) :
    (midMap F G).toFun a = B0039.mid (F.toFun a) (G.toFun a) := rfl

omit [CompleteSpace Y] [B0039.IsHadamard Y] in
theorem sqDist_half {F G H : SimpleL2 μ Y}
    (h : ∀ a, dist (F.toFun a) (H.toFun a) = dist (F.toFun a) (G.toFun a) / 2) :
    dist F H = dist F G / 2 := by
  have e : dist F H ^ 2 = (dist F G / 2) ^ 2 := by
    rw [div_pow, dist_sq, dist_sq]
    unfold sqDist
    rw [← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    simp only [h a]
    ring
  exact (sq_eq_sq₀ dist_nonneg (by positivity)).1 e

instance : MidpointCN (SimpleL2 μ Y) where
  mid := midMap
  dist_left_mid F G := sqDist_half fun a => by rw [midMap_apply, B0039.dist_left_mid]
  dist_mid_right F G := by
    rw [dist_comm, dist_comm F G]
    refine sqDist_half fun a => ?_
    rw [midMap_apply, B0039.dist_right_mid, dist_comm]
  cn F G H := by
    let s := F.toFun.pair (G.toFun.pair H.toFun)
    have i1 : Integrable (fun a => dist (H.toFun a) (B0039.mid (F.toFun a) (G.toFun a)) ^ 2)
        μ := integrable_simple s fun w => dist w.2.2 (B0039.mid w.1 w.2.1) ^ 2
    have i2 : Integrable (fun a => dist (H.toFun a) (F.toFun a) ^ 2) μ :=
      integrable_simple s fun w => dist w.2.2 w.1 ^ 2
    have i3 : Integrable (fun a => dist (H.toFun a) (G.toFun a) ^ 2) μ :=
      integrable_simple s fun w => dist w.2.2 w.2.1 ^ 2
    have i4 : Integrable (fun a => dist (F.toFun a) (G.toFun a) ^ 2) μ :=
      integrable_simple s fun w => dist w.1 w.2.1 ^ 2
    have h := integral_mono i1 (((i2.div_const 2).add (i3.div_const 2)).sub (i4.div_const 4))
      fun a => B0039.cn (F.toFun a) (G.toFun a) (H.toFun a)
    rw [integral_sub' ((i2.div_const 2).add (i3.div_const 2)) (i4.div_const 4),
      integral_add' (i2.div_const 2) (i3.div_const 2)] at h
    simp only [integral_div] at h
    show dist H (midMap F G) ^ 2 ≤ dist H F ^ 2 / 2 + dist H G ^ 2 / 2 - dist F G ^ 2 / 4
    rw [dist_sq, dist_sq, dist_sq, dist_sq]
    exact h

end Mid

section Action

variable {Γ : Type*} [Group Γ] [MulAction Γ α] (hm : ∀ γ : Γ, Measurable fun a : α => γ • a)

def translate (γ : Γ) (F : SimpleL2 μ Y) : SimpleL2 μ Y :=
  ⟨F.toFun.comp (fun a => γ⁻¹ • a) (hm γ⁻¹)⟩

omit [MetricSpace Y] [IsFiniteMeasure μ] in
theorem translate_apply (γ : Γ) (F : SimpleL2 μ Y) (a : α) :
    (translate hm γ F).toFun a = F.toFun (γ⁻¹ • a) := rfl

omit [MetricSpace Y] [IsFiniteMeasure μ] in
theorem translate_one (F : SimpleL2 μ Y) : translate hm 1 F = F :=
  ext_apply fun a => by rw [translate_apply, inv_one, one_smul]

omit [MetricSpace Y] [IsFiniteMeasure μ] in
theorem translate_mul (γ γ' : Γ) (F : SimpleL2 μ Y) :
    translate hm (γ * γ') F = translate hm γ (translate hm γ' F) :=
  ext_apply fun a => by
    rw [translate_apply, translate_apply, translate_apply, mul_inv_rev, mul_smul]

variable (hp : ∀ γ : Γ, MeasurePreserving (fun a : α => γ • a) μ μ)

include hp in
theorem sqDist_translate (γ : Γ) (F G : SimpleL2 μ Y) :
    sqDist (translate hm γ F) (translate hm γ G) = sqDist F G := by
  have hmap := (hp γ⁻¹).map_eq
  have hint : Integrable (fun a => dist (F.toFun a) (G.toFun a) ^ 2)
      (Measure.map (fun a : α => γ⁻¹ • a) μ) := by
    rw [hmap]
    exact integrable_simple (F.toFun.pair G.toFun) fun w => dist w.1 w.2 ^ 2
  have h := integral_map (hp γ⁻¹).measurable.aemeasurable hint.aestronglyMeasurable
  rw [hmap] at h
  exact h.symm

include hp in
theorem dist_translate (γ : Γ) (F G : SimpleL2 μ Y) :
    dist (translate hm γ F) (translate hm γ G) = dist F G := by
  rw [dist_def, dist_def, sqDist_translate hm hp]

def translateIso (γ : Γ) : SimpleL2 μ Y ≃ᵢ SimpleL2 μ Y where
  toFun := translate hm γ
  invFun := translate hm γ⁻¹
  left_inv F := by rw [← translate_mul, inv_mul_cancel, translate_one]
  right_inv F := by rw [← translate_mul, mul_inv_cancel, translate_one]
  isometry_toFun := Isometry.of_dist_eq fun F G => dist_translate hm hp γ F G

def translateHom : Γ →* (SimpleL2 μ Y ≃ᵢ SimpleL2 μ Y) where
  toFun := translateIso hm hp
  map_one' := IsometryEquiv.ext fun F => translate_one hm F
  map_mul' γ γ' := IsometryEquiv.ext fun F => translate_mul hm γ γ' F

theorem translateHom_apply (γ : Γ) (F : SimpleL2 μ Y) :
    translateHom hm hp γ F = translate hm γ F := rfl

end Action

end SimpleL2

end

end B0116
