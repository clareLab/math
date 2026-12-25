module

public import B0124.Concentration.FiberEstimate
public import B0124.Partition.Banded
public import B0124.Statements.Main
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace B0124

open B0070 (ornsteinUhlenbeck noiseStability halfSpace)

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ}

theorem exists_unit_inner_eq_norm (hn : 0 < n) (m : EuclideanSpace ℝ (Fin n)) :
    ∃ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 ∧ ⟪u, m⟫ = ‖m‖ ∧
      ∀ v, ⟪u, v⟫ = 0 → ⟪v, m⟫ = 0 := by
  rcases eq_or_ne m 0 with hm | hm
  · refine ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp, by simp [hm], fun v _ ↦ by simp [hm]⟩
  · have hne : ‖m‖ ≠ 0 := norm_ne_zero_iff.2 hm
    refine ⟨‖m‖⁻¹ • m, ?_, ?_, fun v hv ↦ ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hne]
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp
    · rw [real_inner_smul_left, real_inner_comm] at hv
      exact (mul_eq_zero.1 hv).resolve_left (inv_ne_zero hne)

theorem measureReal_eq_zero_or_eq_one (A : Set (EuclideanSpace ℝ (Fin 0))) :
    (stdGaussian (EuclideanSpace ℝ (Fin 0))).real A = 0 ∨
      (stdGaussian (EuclideanSpace ℝ (Fin 0))).real A = 1 := by
  have hall : ∀ x y : EuclideanSpace ℝ (Fin 0), x = y := fun x y ↦
    PiLp.ext fun i ↦ i.elim0
  rcases A.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · left
    rw [h, measureReal_empty]
  · right
    have h : A = univ := eq_univ_of_forall fun y ↦ by rw [hall y x]; exact hx
    rw [h, probReal_univ]

theorem exists_forall_div_le (κ κ' δ : ℝ) (hδ : 0 < δ) :
    ∃ B, 1 ≤ B ∧ ∀ b, B ≤ b → (κ + κ' * log (1 + b)) / b ≤ δ := by
  have h1 : Tendsto (fun b : ℝ ↦ log (1 + b) / b) atTop (𝓝 0) := by
    have h := (tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_left atTop 1 tendsto_id)
    refine h.congr' (Eventually.of_forall fun b ↦ ?_)
    simp only [Function.comp_apply, id, pow_one, one_mul]
    congr 1
    ring
  have h2 : Tendsto (fun b : ℝ ↦ (κ + κ' * log (1 + b)) / b) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.const_mul κ).add (h1.const_mul κ')
    simp only [mul_zero, add_zero] at h
    refine h.congr' (Eventually.of_forall fun b ↦ ?_)
    show κ * b⁻¹ + κ' * (log (1 + b) / b) = (κ + κ' * log (1 + b)) / b
    rw [add_div, mul_div_assoc, div_eq_mul_inv κ b]
  obtain ⟨B, hB⟩ := eventually_atTop.1 (h2.eventually (ge_mem_nhds hδ))
  exact ⟨max B 1, le_max_right _ _, fun b hb ↦ hB b ((le_max_left _ _).trans hb)⟩

theorem gaussianTail_add_inv_le {b : ℝ} (hb : 0 < b) :
    gaussianTail (b + b⁻¹) ≤ gaussianTail b / 2 := by
  have h := gaussianTail_add_le (x := b) (y := b⁻¹) (inv_nonneg.2 hb.le)
  rw [mul_inv_cancel₀ hb.ne'] at h
  have he : exp (-1) ≤ 1 / 2 := by
    have h2 := add_one_le_exp (1 : ℝ)
    have e : exp (-1) * exp 1 = 1 := by rw [← exp_add]; norm_num
    have h3 := exp_pos (-1)
    nlinarith
  have h4 := mul_le_mul_of_nonneg_right he (gaussianTail_nonneg b)
  linarith

theorem phi_two_mul_le {b : ℝ} (hb : 1 ≤ b) : phi (2 * b) ≤ gaussianTail b := by
  have hb0 : 0 < b := by linarith
  have h1 := phi_eq_mul_exp b (2 * b)
  have h2 := phi_le_add_inv_mul_gaussianTail hb0
  have h3 : b + b⁻¹ ≤ 2 * b := by
    have : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
    linarith
  have hG := gaussianTail_nonneg b
  have hE := exp_pos ((b ^ 2 - (2 * b) ^ 2) / 2)
  have h4 : 2 * b * exp ((b ^ 2 - (2 * b) ^ 2) / 2) ≤ 1 := by
    have h5 := add_one_le_exp (3 * b ^ 2 / 2)
    have e : exp ((b ^ 2 - (2 * b) ^ 2) / 2) * exp (3 * b ^ 2 / 2) = 1 := by
      rw [← exp_add, show (b ^ 2 - (2 * b) ^ 2) / 2 + 3 * b ^ 2 / 2 = 0 by ring, exp_zero]
    have h6 : 2 * b ≤ exp (3 * b ^ 2 / 2) := by nlinarith [sq_nonneg (b - 2 / 3)]
    have h7 := mul_le_mul_of_nonneg_left h6 hE.le
    linarith
  rw [h1]
  have h8 : phi b ≤ 2 * b * gaussianTail b :=
    h2.trans (mul_le_mul_of_nonneg_right h3 hG)
  calc phi b * exp ((b ^ 2 - (2 * b) ^ 2) / 2)
      ≤ 2 * b * gaussianTail b * exp ((b ^ 2 - (2 * b) ^ 2) / 2) :=
        mul_le_mul_of_nonneg_right h8 hE.le
    _ = gaussianTail b * (2 * b * exp ((b ^ 2 - (2 * b) ^ 2) / 2)) := by ring
    _ ≤ gaussianTail b * 1 := mul_le_mul_of_nonneg_left h4 hG
    _ = gaussianTail b := mul_one _

section Barycenter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem setIntegral_inner_eq_add {A : Set E} (hA : MeasurableSet A) (u v : E) (c : ℝ) :
    ∫ y in A, ⟪v, y⟫ ∂stdGaussian E = ∫ y in A ∩ {y | ⟪u, y⟫ < c}, ⟪v, y⟫ ∂stdGaussian E +
      ∫ y in A ∩ {y | c ≤ ⟪u, y⟫}, ⟪v, y⟫ ∂stdGaussian E := by
  have hhi : MeasurableSet {y : E | c ≤ ⟪u, y⟫} := measurableSet_le measurable_const (by fun_prop)
  have hinner := B0070.integrable_inner_stdGaussian (E := E) v
  have hsplit : A = (A ∩ {y | ⟪u, y⟫ < c}) ∪ (A ∩ {y | c ≤ ⟪u, y⟫}) := by
    ext y
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro hy
      rcases lt_or_ge ⟪u, y⟫ c with h | h
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr ⟨hy, h⟩
    · rintro (h | h)
      · exact h.1
      · exact h.1
  have hdisj : Disjoint (A ∩ {y | ⟪u, y⟫ < c}) (A ∩ {y | c ≤ ⟪u, y⟫}) := by
    rw [disjoint_left]
    rintro y ⟨-, h1⟩ ⟨-, h2⟩
    have h1' : ⟪u, y⟫ < c := h1
    have h2' : c ≤ ⟪u, y⟫ := h2
    exact absurd h2' (not_le.2 h1')
  conv_lhs => rw [hsplit]
  exact setIntegral_union hdisj (hA.inter hhi) hinner.integrableOn hinner.integrableOn

theorem measureReal_inter_add_measureReal_inter (A : Set E) (u : E)
    (c : ℝ) :
    (stdGaussian E).real (A ∩ {y | c ≤ ⟪u, y⟫}) + (stdGaussian E).real (A ∩ {y | ⟪u, y⟫ < c}) =
      (stdGaussian E).real A := by
  have hhi : MeasurableSet {y : E | c ≤ ⟪u, y⟫} := measurableSet_le measurable_const (by fun_prop)
  have hdiff : A \ {y | c ≤ ⟪u, y⟫} = A ∩ {y | ⟪u, y⟫ < c} := by
    ext y
    simp only [Set.mem_sdiff, mem_inter_iff, mem_ofPred_eq, not_le]
  rw [← hdiff]
  exact measureReal_inter_add_sdiff (s := A) hhi

theorem norm_setIntegral_le_of_inner_eq_norm {A : Set E} (hA : MeasurableSet A) {b θ : ℝ}
    (hb : 0 < b) (hpb : gaussianTail b = (stdGaussian E).real A) {u : E} (hu : ‖u‖ = 1)
    (hum : ⟪u, ∫ y in A, y ∂stdGaussian E⟫ = ‖∫ y in A, y ∂stdGaussian E‖) :
    ‖∫ y in A, y ∂stdGaussian E‖ ≤ (b + b⁻¹) * (stdGaussian E).real A -
      (1 - θ) * b * (stdGaussian E).real (A ∩ {y | ⟪u, y⟫ < θ * b}) := by
  have hlo : MeasurableSet {y : E | ⟪u, y⟫ < θ * b} :=
    measurableSet_lt (by fun_prop) measurable_const
  have hhi : MeasurableSet {y : E | θ * b ≤ ⟪u, y⟫} :=
    measurableSet_le measurable_const (by fun_prop)
  have hinner := B0070.integrable_inner_stdGaussian (E := E) u
  have hsum := measureReal_inter_add_measureReal_inter A u (θ * b)
  have hint := setIntegral_inner_eq_add hA u u (θ * b)
  have hlo_le := setIntegral_mono_on hinner.integrableOn (integrable_const (θ * b)).integrableOn
    (hA.inter hlo) fun y hy ↦ le_of_lt (show ⟪u, y⟫ < θ * b from hy.2)
  rw [setIntegral_const, smul_eq_mul] at hlo_le
  have hhi_le := setIntegral_inner_le_phi_add (hA.inter hhi) hu b
  have hM := phi_le_add_inv_mul_gaussianTail hb
  have hm1 : ‖∫ y in A, y ∂stdGaussian E‖ = ∫ y in A, ⟪u, y⟫ ∂stdGaussian E := by
    have h := integral_inner (𝕜 := ℝ) (IsGaussian.integrable_id.integrableOn (s := A)
      (μ := stdGaussian E)) u
    simp only [id_eq] at h
    rw [← hum, h]
  rw [hm1, hint]
  rw [← hpb] at hsum ⊢
  have e : (stdGaussian E).real (A ∩ {y | θ * b ≤ ⟪u, y⟫}) =
      gaussianTail b - (stdGaussian E).real (A ∩ {y | ⟪u, y⟫ < θ * b}) := by linarith
  rw [e] at hhi_le
  linarith

theorem setIntegral_inter_inner_le {A : Set E} (hA : MeasurableSet A) {u v : E} (hv : ‖v‖ = 1)
    (hm : ⟪v, ∫ y in A, y ∂stdGaussian E⟫ = 0) (c t : ℝ) (ht : 0 ≤ t) :
    ∫ y in A ∩ {y | c ≤ ⟪u, y⟫}, ⟪v, y⟫ ∂stdGaussian E ≤
      phi t + t * (stdGaussian E).real (A ∩ {y | ⟪u, y⟫ < c}) := by
  have hlo : MeasurableSet {y : E | ⟪u, y⟫ < c} := measurableSet_lt (by fun_prop) measurable_const
  have hA0 : ∫ y in A, ⟪v, y⟫ ∂stdGaussian E = 0 := by
    have h := integral_inner (𝕜 := ℝ) (IsGaussian.integrable_id.integrableOn (s := A)
      (μ := stdGaussian E)) v
    simp only [id_eq] at h
    rw [h, hm]
  have hint := setIntegral_inner_eq_add hA u v c
  have hneg := setIntegral_inner_le_phi_add (hA.inter hlo) (e := -v) (by rw [norm_neg, hv]) t
  simp only [inner_neg_left, integral_neg] at hneg
  have hG := gaussianTail_nonneg t
  have htG := mul_nonneg ht hG
  linarith

end Barycenter

theorem mul_sub_le_log_of_le {ρ C p b θ x N S H : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 0) (hC : 1 ≤ C)
    (hb : 1 ≤ b) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hp : 0 < p) (hpb : gaussianTail b = p)
    (hN : N ≤ (b + b⁻¹) * p - (1 - θ) * b * x) (hN0 : 0 ≤ N) (hxp : x ≤ p)
    (hcrude : p ^ 2 * exp (-(8 * ρ ^ 2 * -log p + 2 * |ρ| * (1 - |ρ|) * (p⁻¹ * N) ^ 2) /
      (2 * (1 - ρ ^ 2))) ≤ S)
    (hS : S ≤ C * H) (hH : H ≤ 2 * gaussianTail b ^ 2 * exp (ρ / (1 + ρ) * b ^ 2))
    (hy0 : 0 ≤ (1 - θ) * b * (x / p) - b⁻¹) :
    -ρ / (1 - ρ) * (b * ((1 - θ) * b * (x / p) - b⁻¹)) ≤
      log (2 * C) + 4 * ρ ^ 2 / (1 - ρ ^ 2) * (log (2 * π) / 2 + log (1 + b)) := by
  have hb0 : 0 < b := by linarith
  have h1ρ : 0 < 1 + ρ := by linarith [hρ.1]
  have h1ρ' : 0 < 1 - ρ := by linarith [hρ.2]
  have hk : 0 < 2 * (1 - ρ ^ 2) := by nlinarith [hρ.1, hρ.2]
  obtain ⟨y, hy⟩ : ∃ y, y = (1 - θ) * b * (x / p) - b⁻¹ := ⟨_, rfl⟩
  rw [← hy] at hy0 ⊢
  have hpp : p⁻¹ * p = 1 := inv_mul_cancel₀ hp.ne'
  have hmle : p⁻¹ * N ≤ b - y := by
    have h2 := mul_le_mul_of_nonneg_left hN (inv_nonneg.2 hp.le)
    have e : p⁻¹ * ((b + b⁻¹) * p - (1 - θ) * b * x) = b - y := by
      rw [hy, div_eq_mul_inv]
      linear_combination (b + b⁻¹) * hpp
    linarith
  have hyb : y ≤ b := by
    have hx1 : x / p ≤ 1 := (div_le_one hp).2 hxp
    have h3 : (1 - θ) * b * (x / p) ≤ (1 - θ) * b * 1 :=
      mul_le_mul_of_nonneg_left hx1 (mul_nonneg (by linarith) hb0.le)
    have h4 : 0 < b⁻¹ := inv_pos.2 hb0
    have h5 : 0 ≤ θ * b := mul_nonneg hθ0 hb0.le
    linarith
  have hmA : (p⁻¹ * N) ^ 2 ≤ b ^ 2 - b * y := by
    have h0 : 0 ≤ p⁻¹ * N := mul_nonneg (inv_nonneg.2 hp.le) hN0
    have h5 : (p⁻¹ * N) ^ 2 ≤ (b - y) ^ 2 := pow_le_pow_left₀ h0 hmle 2
    nlinarith [mul_nonneg hy0 (sub_nonneg.2 hyb)]
  rw [hpb] at hH
  have hup : p ^ 2 * exp (-(8 * ρ ^ 2 * -log p + 2 * |ρ| * (1 - |ρ|) * (p⁻¹ * N) ^ 2) /
      (2 * (1 - ρ ^ 2))) ≤ p ^ 2 * (2 * C * exp (ρ / (1 + ρ) * b ^ 2)) := by
    refine hcrude.trans (hS.trans ?_)
    calc C * H ≤ C * (2 * p ^ 2 * exp (ρ / (1 + ρ) * b ^ 2)) :=
          mul_le_mul_of_nonneg_left hH (by linarith)
      _ = p ^ 2 * (2 * C * exp (ρ / (1 + ρ) * b ^ 2)) := by ring
  have hup2 := le_of_mul_le_mul_left hup (pow_pos hp 2)
  have hlog := log_le_log (exp_pos _) hup2
  rw [log_exp, log_mul (by linarith : (0 : ℝ) < 2 * C).ne' (exp_pos _).ne', log_exp] at hlog
  have hnlog := (neg_log_gaussianTail_bounds hb).2
  rw [hpb] at hnlog
  have hρabs : |ρ| = -ρ := abs_of_neg hρ.2
  rw [hρabs] at hlog
  have hc : 0 ≤ 2 * -ρ * (1 - -ρ) := by nlinarith [hρ.1, hρ.2]
  have hE : -(8 * ρ ^ 2 * (b ^ 2 / 2 + log (2 * π) / 2 + log (1 + b)) +
      2 * -ρ * (1 - -ρ) * (b ^ 2 - b * y)) / (2 * (1 - ρ ^ 2)) ≤
      -(8 * ρ ^ 2 * -log p + 2 * -ρ * (1 - -ρ) * (p⁻¹ * N) ^ 2) / (2 * (1 - ρ ^ 2)) := by
    refine div_le_div_of_nonneg_right ?_ hk.le
    have := mul_le_mul_of_nonneg_left hnlog (by positivity : (0 : ℝ) ≤ 8 * ρ ^ 2)
    have := mul_le_mul_of_nonneg_left hmA hc
    linarith
  have h1 : (1 - ρ ^ 2) ≠ 0 := by nlinarith [hρ.1, hρ.2]
  have h2 : 1 + ρ ≠ 0 := h1ρ.ne'
  have h3 : 1 - ρ ≠ 0 := h1ρ'.ne'
  have e : -(8 * ρ ^ 2 * (b ^ 2 / 2 + log (2 * π) / 2 + log (1 + b)) +
      2 * -ρ * (1 - -ρ) * (b ^ 2 - b * y)) / (2 * (1 - ρ ^ 2)) - ρ / (1 + ρ) * b ^ 2 =
      -ρ / (1 - ρ) * (b * y) - 4 * ρ ^ 2 / (1 - ρ ^ 2) * (log (2 * π) / 2 + log (1 + b)) := by
    field_simp
    ring
  linarith [hE, e, hlog]

theorem barycenter_mul_le_log {ρ C : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 0) (hC : 1 ≤ C)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) {b θ : ℝ} (hb : 1 ≤ b)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hpb : gaussianTail b = (stdGaussian (EuclideanSpace ℝ (Fin n))).real A)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (hum : ⟪u, ∫ y in A, y ∂stdGaussian (EuclideanSpace ℝ (Fin n))⟫ =
      ‖∫ y in A, y ∂stdGaussian (EuclideanSpace ℝ (Fin n))‖)
    (hS : noiseStability ρ A ≤ C * noiseStability ρ (halfSpace u b))
    (hy0 : 0 ≤ (1 - θ) * b * ((stdGaussian (EuclideanSpace ℝ (Fin n))).real
      (A ∩ {y | ⟪u, y⟫ < θ * b}) / (stdGaussian (EuclideanSpace ℝ (Fin n))).real A) - b⁻¹) :
    -ρ / (1 - ρ) * (b * ((1 - θ) * b * ((stdGaussian (EuclideanSpace ℝ (Fin n))).real
      (A ∩ {y | ⟪u, y⟫ < θ * b}) / (stdGaussian (EuclideanSpace ℝ (Fin n))).real A) - b⁻¹)) ≤
      log (2 * C) + 4 * ρ ^ 2 / (1 - ρ ^ 2) * (log (2 * π) / 2 + log (1 + b)) := by
  have hp : 0 < (stdGaussian (EuclideanSpace ℝ (Fin n))).real A := by
    rw [← hpb]; exact gaussianTail_pos b
  have hN := norm_setIntegral_le_of_inner_eq_norm hA (θ := θ) (by linarith) hpb hu hum
  have hcrude := sq_mul_exp_le_noiseStability hρ hA hp
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hp] at hcrude
  have hhalf := noiseStability_halfSpace_le hρ.1 hρ.2 hu hb
  exact mul_sub_le_log_of_le hρ hC hb hθ0 hθ1 hp hpb hN (norm_nonneg _)
    (measureReal_mono inter_subset_left) hcrude hS hhalf hy0

theorem mul_div_le_of_mul_sub_le {ρ C b θ x : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 0) (hC : 1 ≤ C)
    (hb : 1 ≤ b) (hθ1 : θ < 1)
    (h : 0 ≤ (1 - θ) * b * x - b⁻¹ → -ρ / (1 - ρ) * (b * ((1 - θ) * b * x - b⁻¹)) ≤
      log (2 * C) + 4 * ρ ^ 2 / (1 - ρ ^ 2) * (log (2 * π) / 2 + log (1 + b))) :
    b * x ≤ ((1 + (log (2 * C) + 4 * ρ ^ 2 / (1 - ρ ^ 2) * (log (2 * π) / 2)) / (-ρ / (1 - ρ))) /
      (1 - θ) + 4 * ρ ^ 2 / (1 - ρ ^ 2) / (-ρ / (1 - ρ) * (1 - θ)) * log (1 + b)) / b := by
  have hb0 : 0 < b := by linarith
  have h1ρ' : 0 < 1 - ρ := by linarith [hρ.2]
  have hk : 0 < -ρ / (1 - ρ) := div_pos (by linarith [hρ.2]) h1ρ'
  have hθ : 0 < 1 - θ := by linarith
  have hκ3 : 0 ≤ 4 * ρ ^ 2 / (1 - ρ ^ 2) := div_nonneg (by positivity) (by nlinarith [hρ.1, hρ.2])
  have hl2 : 0 ≤ log (2 * C) := log_nonneg (by linarith)
  have hlπ : 0 ≤ log (2 * π) := log_nonneg (by linarith [pi_gt_three])
  have hlb : 0 ≤ log (1 + b) := log_nonneg (by linarith)
  obtain ⟨k, hkdef⟩ : ∃ k, k = -ρ / (1 - ρ) := ⟨_, rfl⟩
  obtain ⟨κ, hκdef⟩ : ∃ κ, κ = 4 * ρ ^ 2 / (1 - ρ ^ 2) := ⟨_, rfl⟩
  rw [← hkdef] at h hk ⊢
  rw [← hκdef] at h hκ3 ⊢
  have hbb : b * b⁻¹ = 1 := mul_inv_cancel₀ hb0.ne'
  have hmain : (1 - θ) * k * (b * x * b) ≤ k + (log (2 * C) + κ * (log (2 * π) / 2)) +
      κ * log (1 + b) := by
    by_cases hy : 0 ≤ (1 - θ) * b * x - b⁻¹
    · have h1 := h hy
      have e : k * (b * ((1 - θ) * b * x - b⁻¹)) = (1 - θ) * k * (b * x * b) - k * (b * b⁻¹) := by
        ring
      rw [e, hbb] at h1
      linarith
    · push Not at hy
      have hy' : (1 - θ) * b * x < b⁻¹ := by linarith
      have h2 : (1 - θ) * b * x * b < b⁻¹ * b := mul_lt_mul_of_pos_right hy' hb0
      rw [inv_mul_cancel₀ hb0.ne'] at h2
      have h3 : (1 - θ) * k * (b * x * b) ≤ k := by nlinarith
      have h4 : 0 ≤ κ * (log (2 * π) / 2) := mul_nonneg hκ3 (by linarith)
      have h5 : 0 ≤ κ * log (1 + b) := mul_nonneg hκ3 hlb
      linarith
  have hid : (1 - θ) * k * ((1 + (log (2 * C) + κ * (log (2 * π) / 2)) / k) / (1 - θ) +
      κ / (k * (1 - θ)) * log (1 + b)) =
      k + (log (2 * C) + κ * (log (2 * π) / 2)) + κ * log (1 + b) := by
    have hk0 : k ≠ 0 := hk.ne'
    have hθ0' : 1 - θ ≠ 0 := hθ.ne'
    field_simp
  rw [le_div_iff₀ hb0]
  rw [← hid] at hmain
  exact le_of_mul_le_mul_left hmain (mul_pos hθ hk)

theorem mul_le_of_sq_mul_exp_le {ρ C p p' b b₀ a a₀ L Q K K₀ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 0)
    (hC : 1 ≤ C) (hp : 0 < p) (hp' : p / 2 ≤ p') (hb : b₀ ^ 2 ≤ b ^ 2 + 3) (ha : a₀ ≤ a)
    (hK : K ≤ K₀) (hL : 0 ≤ L) (hQ : 0 ≤ Q)
    (h : p' ^ 2 * exp (ρ / (1 + ρ) * b₀ ^ 2 + -ρ / (1 + ρ) * a * L * Q -
      -ρ / (1 - ρ) * 4 ^ 2 - -ρ / (1 + ρ) * (-4 * ρ / (1 - ρ) * K + 2)) ≤
        2 * C * p ^ 2 * exp (ρ / (1 + ρ) * b ^ 2)) :
    -ρ / (1 + ρ) * a₀ * L * Q ≤ log (8 * C) + 3 * (-ρ / (1 + ρ)) + 16 * (-ρ / (1 - ρ)) +
      -ρ / (1 + ρ) * (-4 * ρ / (1 - ρ) * K₀ + 2) := by
  have h1ρ : 0 < 1 + ρ := by linarith [hρ.1]
  have h1ρ' : 0 < 1 - ρ := by linarith [hρ.2]
  have hl : 0 < -ρ / (1 + ρ) := div_pos (by linarith [hρ.2]) h1ρ
  have hα : 0 ≤ -4 * ρ / (1 - ρ) := div_nonneg (by linarith [hρ.2]) h1ρ'.le
  obtain ⟨E, hE⟩ : ∃ E, E = ρ / (1 + ρ) * b₀ ^ 2 + -ρ / (1 + ρ) * a * L * Q -
      -ρ / (1 - ρ) * 4 ^ 2 - -ρ / (1 + ρ) * (-4 * ρ / (1 - ρ) * K + 2) := ⟨_, rfl⟩
  rw [← hE] at h
  have hp2 : p ^ 2 / 4 ≤ p' ^ 2 := by
    have h0 : 0 ≤ p / 2 := by linarith
    have := pow_le_pow_left₀ h0 hp' 2
    linarith [show (p / 2) ^ 2 = p ^ 2 / 4 by ring]
  have hexp : exp E ≤ 8 * C * exp (ρ / (1 + ρ) * b ^ 2) := by
    have h1 := (mul_le_mul_of_nonneg_right hp2 (exp_pos E).le).trans h
    have hpos : 0 < p ^ 2 := pow_pos hp 2
    by_contra hc
    push Not at hc
    have := mul_lt_mul_of_pos_left hc hpos
    linarith
  have hlog : E ≤ log (8 * C) + ρ / (1 + ρ) * b ^ 2 := by
    have h8 : 0 < 8 * C := by linarith
    have h2 := log_le_log (exp_pos E) hexp
    rwa [log_exp, log_mul h8.ne' (exp_pos _).ne', log_exp] at h2
  have hlam : ρ / (1 + ρ) = -(-ρ / (1 + ρ)) := by ring
  have s1 : -ρ / (1 + ρ) * b₀ ^ 2 ≤ -ρ / (1 + ρ) * (b ^ 2 + 3) :=
    mul_le_mul_of_nonneg_left hb hl.le
  have s2 : -ρ / (1 + ρ) * a₀ * L * Q ≤ -ρ / (1 + ρ) * a * L * Q :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha hl.le) hL) hQ
  have s3 : -ρ / (1 + ρ) * (-4 * ρ / (1 - ρ) * K + 2) ≤
      -ρ / (1 + ρ) * (-4 * ρ / (1 - ρ) * K₀ + 2) := by
    refine mul_le_mul_of_nonneg_left ?_ hl.le
    have := mul_le_mul_of_nonneg_left hK hα
    linarith
  have e16 : -ρ / (1 - ρ) * 4 ^ 2 = 16 * (-ρ / (1 - ρ)) := by ring
  rw [hlam] at hE hlog
  linarith

theorem measureReal_diff_normalBand_le {ρ C ε θ α c₀ L b : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 0)
    (hC : 1 ≤ C) (hε : 0 < ε) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hα : α = -4 * ρ / (1 - ρ))
    (hc₀ : c₀ = 1 + θ - α) (hc₀0 : 0 < c₀)
    (hΛ : 0 < log (8 * C) + 3 * (-ρ / (1 + ρ)) + 16 * (-ρ / (1 - ρ)) +
      -ρ / (1 + ρ) * (-4 * ρ / (1 - ρ) * (log (4 / θ) + 2 / θ) + 2))
    (hL6 : 6 * (log (8 * C) + 3 * (-ρ / (1 + ρ)) + 16 * (-ρ / (1 - ρ)) +
      -ρ / (1 + ρ) * (-4 * ρ / (1 - ρ) * (log (4 / θ) + 2 / θ) + 2)) ≤
        -ρ / (1 + ρ) * c₀ * ε * L)
    (hL3 : log (3 / ε) ≤ L) (hL0 : 0 ≤ L) (hb1 : 1 ≤ b) (hbc : 2 / c₀ ≤ b)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (hpb : gaussianTail b = (stdGaussian (EuclideanSpace ℝ (Fin n))).real A)
    (hp : 0 < (stdGaussian (EuclideanSpace ℝ (Fin n))).real A)
    (hphalf : (stdGaussian (EuclideanSpace ℝ (Fin n))).real A ≤ 1 / 2)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (horth : ∀ v, ⟪u, v⟫ = 0 → ⟪v, ∫ y in A, y ∂stdGaussian (EuclideanSpace ℝ (Fin n))⟫ = 0)
    (hS : noiseStability ρ A ≤ C * noiseStability ρ (halfSpace u b))
    (hq1 : (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A ∩ {y | ⟪u, y⟫ < θ * b}) ≤
      ε / 3 * (stdGaussian (EuclideanSpace ℝ (Fin n))).real A)
    (hq2 : 2 * b * (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A ∩ {y | ⟪u, y⟫ < θ * b}) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real A / 2) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A \ normalBand u b L) ≤
      ε * (stdGaussian (EuclideanSpace ℝ (Fin n))).real A := by
  have hb0 : 0 < b := by linarith
  have h1ρ : 0 < 1 + ρ := by linarith [hρ.1]
  have hl : 0 < -ρ / (1 + ρ) := div_pos (by linarith [hρ.2]) h1ρ
  have hhi : MeasurableSet {y : EuclideanSpace ℝ (Fin n) | θ * b ≤ ⟪u, y⟫} :=
    measurableSet_le measurable_const (by fun_prop)
  have hA0m := hA.inter hhi
  have hsum := measureReal_inter_add_measureReal_inter A u (θ * b)
  have hq0 : 0 ≤ (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A ∩ {y | ⟪u, y⟫ < θ * b}) :=
    measureReal_nonneg
  have hqb : (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A ∩ {y | ⟪u, y⟫ < θ * b}) ≤
      b * (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A ∩ {y | ⟪u, y⟫ < θ * b}) :=
    le_mul_of_one_le_left hq0 hb1
  have hp' : 3 / 4 * (stdGaussian (EuclideanSpace ℝ (Fin n))).real A ≤
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A ∩ {y | θ * b ≤ ⟪u, y⟫}) := by linarith
  have hp'0 : 0 < (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A ∩ {y | θ * b ≤ ⟪u, y⟫}) := by
    linarith
  have hp'le : (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A ∩ {y | θ * b ≤ ⟪u, y⟫}) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real A := by linarith
  obtain ⟨b₀, -, hb₀⟩ := exists_gaussianTail_eq hp'0 (hp'le.trans hphalf)
  have hbb₀ : b ≤ b₀ := le_of_gaussianTail_le (by rw [hb₀, hpb]; exact hp'le)
  have hb₀b : b₀ ≤ b + b⁻¹ := le_of_gaussianTail_le
    ((gaussianTail_add_inv_le hb0).trans (by rw [hpb, hb₀]; linarith))
  have hbinv : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb1
  have hbinv0 : 0 < b⁻¹ := inv_pos.2 hb0
  have hb₀1 : 1 ≤ b₀ := hb1.trans hbb₀
  have hb₀0 : 0 < b₀ := by linarith
  have hbb : b * b⁻¹ = 1 := mul_inv_cancel₀ hb0.ne'
  have hb₀sq : b₀ ^ 2 ≤ b ^ 2 + 3 := by
    have h1 := pow_le_pow_left₀ hb₀0.le hb₀b 2
    have e : (b + b⁻¹) ^ 2 = b ^ 2 + 2 * (b * b⁻¹) + b⁻¹ ^ 2 := by ring
    have h2 : b⁻¹ ^ 2 ≤ 1 := pow_le_one₀ hbinv0.le hbinv
    rw [e, hbb] at h1
    linarith
  obtain ⟨θ', hθ'⟩ : ∃ θ', θ' = θ * b / b₀ := ⟨_, rfl⟩
  have hθ'b : θ' * b₀ = θ * b := by rw [hθ', div_mul_cancel₀ _ hb₀0.ne']
  have hθ'0 : 0 < θ' := by rw [hθ']; exact div_pos (mul_pos hθ0 hb0) hb₀0
  have hθb : θ * b ≤ b := mul_le_of_le_one_left hb0.le hθ1.le
  have hθ'1 : θ' ≤ 1 := by rw [hθ', div_le_one hb₀0]; linarith
  have hb₀2 : b₀ ≤ 2 * b := by linarith
  have hθ'h : θ / 2 ≤ θ' := by
    rw [hθ', le_div_iff₀ hb₀0]
    have h := mul_le_mul_of_nonneg_left hb₀2 hθ0.le
    linarith
  have hθθ' : θ - θ' ≤ c₀ / 2 := by
    have e : (θ - θ') * b₀ = θ * (b₀ - b) := by linear_combination -hθ'b
    have h1 : θ * (b₀ - b) ≤ b₀ - b := mul_le_of_le_one_left (by linarith) hθ1.le
    have h2 : b⁻¹ ≤ c₀ / 2 := by
      have h3 := inv_anti₀ (div_pos two_pos hc₀0) hbc
      rwa [inv_div] at h3
    rcases le_or_gt (θ - θ') 0 with h | h
    · linarith
    · have : θ - θ' ≤ (θ - θ') * b₀ := le_mul_of_one_le_right h.le hb₀1
      linarith
  have ha₀ : c₀ / 2 ≤ 1 + θ' - -4 * ρ / (1 - ρ) := by rw [← hα]; linarith
  have hαθ' : -4 * ρ / (1 - ρ) ≤ 1 + θ' := by linarith
  have hK : log (2 / θ') + θ'⁻¹ ≤ log (4 / θ) + 2 / θ := by
    have h1 : 2 / θ' ≤ 4 / θ := by rw [div_le_div_iff₀ hθ'0 hθ0]; linarith
    have h2 : θ'⁻¹ ≤ 2 / θ := by rw [inv_eq_one_div, div_le_div_iff₀ hθ'0 hθ0]; linarith
    have h3 := log_le_log (div_pos two_pos hθ'0) h1
    linarith
  have hM : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 → ⟪u, v⟫ = 0 →
      ∫ y in A ∩ {y | θ * b ≤ ⟪u, y⟫}, ⟪v, y⟫ ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤
        4 * (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A ∩ {y | θ * b ≤ ⟪u, y⟫}) := by
    intro v hv huv
    have h := setIntegral_inter_inner_le hA (u := u) hv (horth v huv) (θ * b) (2 * b)
      (by linarith)
    have hφ := phi_two_mul_le hb1
    rw [hpb] at hφ
    linarith
  have hsub : A ∩ {y | θ * b ≤ ⟪u, y⟫} ⊆ {y | θ' * b₀ ≤ ⟪u, y⟫} := fun y hy ↦ by
    show θ' * b₀ ≤ ⟪u, y⟫
    rw [hθ'b]
    exact hy.2
  have key := sq_mul_exp_le_noiseStability_of_subset hρ hu hA0m hb₀1 hθ'0 hθ'1 hαθ' hL0 hb₀ hsub
    hM
  have hS0 : noiseStability ρ (A ∩ {y | θ * b ≤ ⟪u, y⟫}) ≤
      2 * C * (stdGaussian (EuclideanSpace ℝ (Fin n))).real A ^ 2 *
        exp (ρ / (1 + ρ) * b ^ 2) := by
    have h1 := noiseStability_mono (ρ := ρ) hA0m hA inter_subset_left
    have h2 := noiseStability_halfSpace_le hρ.1 hρ.2 hu hb1
    rw [hpb] at h2
    calc noiseStability ρ (A ∩ {y | θ * b ≤ ⟪u, y⟫}) ≤ noiseStability ρ A := h1
      _ ≤ C * noiseStability ρ (halfSpace u b) := hS
      _ ≤ C * (2 * (stdGaussian (EuclideanSpace ℝ (Fin n))).real A ^ 2 *
          exp (ρ / (1 + ρ) * b ^ 2)) := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = _ := by ring
  have hQ0 : 0 ≤ (stdGaussian (EuclideanSpace ℝ (Fin n))).real
      ((A ∩ {y | θ * b ≤ ⟪u, y⟫}) ∩ {y | ⟪u, y⟫ < b₀ - L / b₀}) /
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A ∩ {y | θ * b ≤ ⟪u, y⟫}) :=
    div_nonneg measureReal_nonneg hp'0.le
  have hlin := mul_le_of_sq_mul_exp_le hρ hC hp (by linarith) hb₀sq ha₀ hK hL0 hQ0
    (key.trans hS0)
  have hLpos : 0 < L := by
    by_contra hc
    push Not at hc
    have : -ρ / (1 + ρ) * c₀ * ε * L ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_pos (mul_pos hl hc₀0) hε).le hc
    linarith
  have hQ : (stdGaussian (EuclideanSpace ℝ (Fin n))).real
      ((A ∩ {y | θ * b ≤ ⟪u, y⟫}) ∩ {y | ⟪u, y⟫ < b₀ - L / b₀}) /
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A ∩ {y | θ * b ≤ ⟪u, y⟫}) ≤ ε / 3 := by
    by_contra hc
    push Not at hc
    have hpos : 0 < -ρ / (1 + ρ) * (c₀ / 2) * L := mul_pos (mul_pos hl (half_pos hc₀0)) hLpos
    have := mul_lt_mul_of_pos_left hc hpos
    linarith
  have hq₀ : (stdGaussian (EuclideanSpace ℝ (Fin n))).real
      ((A ∩ {y | θ * b ≤ ⟪u, y⟫}) ∩ {y | ⟪u, y⟫ < b₀ - L / b₀}) ≤
        ε / 3 * (stdGaussian (EuclideanSpace ℝ (Fin n))).real A := by
    have e := (div_mul_cancel₀ ((stdGaussian (EuclideanSpace ℝ (Fin n))).real
      ((A ∩ {y | θ * b ≤ ⟪u, y⟫}) ∩ {y | ⟪u, y⟫ < b₀ - L / b₀})) hp'0.ne').symm
    rw [e]
    calc _ ≤ ε / 3 * (stdGaussian (EuclideanSpace ℝ (Fin n))).real
          (A ∩ {y | θ * b ≤ ⟪u, y⟫}) := mul_le_mul_of_nonneg_right hQ hp'0.le
      _ ≤ ε / 3 * (stdGaussian (EuclideanSpace ℝ (Fin n))).real A :=
          mul_le_mul_of_nonneg_left hp'le (by linarith)
  have hthird : (stdGaussian (EuclideanSpace ℝ (Fin n))).real {y | b + L / b < ⟪u, y⟫} ≤
      ε / 3 * (stdGaussian (EuclideanSpace ℝ (Fin n))).real A := by
    rw [stdGaussian_real_inner_gt hu]
    have h := gaussianTail_add_le (x := b) (div_nonneg hL0 hb0.le)
    have e : b * (L / b) = L := by field_simp [hb0.ne']
    rw [e, hpb] at h
    have he : exp (-L) ≤ ε / 3 := by
      have h1 : exp (-L) ≤ exp (-log (3 / ε)) := exp_le_exp.2 (by linarith)
      rwa [exp_neg (log (3 / ε)), exp_log (div_pos three_pos hε), inv_div] at h1
    exact h.trans (mul_le_mul_of_nonneg_right he hp.le)
  have hsubset : A \ normalBand u b L ⊆ ((A ∩ {y | ⟪u, y⟫ < θ * b}) ∪
      ((A ∩ {y | θ * b ≤ ⟪u, y⟫}) ∩ {y | ⟪u, y⟫ < b₀ - L / b₀})) ∪
        {y | b + L / b < ⟪u, y⟫} := by
    rintro y ⟨hyA, hyB⟩
    have hyB' : L < |b * (⟪u, y⟫ - b)| := by
      simp only [normalBand, mem_ofPred_eq, not_le] at hyB
      exact hyB
    rcases le_or_gt 0 (b * (⟪u, y⟫ - b)) with h0 | h0
    · rw [abs_of_nonneg h0] at hyB'
      right
      show b + L / b < ⟪u, y⟫
      have : L / b < ⟪u, y⟫ - b := by rw [div_lt_iff₀ hb0]; linarith
      linarith
    · rw [abs_of_neg h0] at hyB'
      left
      by_cases hθy : ⟪u, y⟫ < θ * b
      · exact Or.inl ⟨hyA, hθy⟩
      · right
        refine ⟨⟨hyA, not_lt.1 hθy⟩, ?_⟩
        show ⟪u, y⟫ < b₀ - L / b₀
        have h1 : L / b < b - ⟪u, y⟫ := by rw [div_lt_iff₀ hb0]; linarith
        have h2 : L / b₀ ≤ L / b := div_le_div_of_nonneg_left hL0 hb0 hbb₀
        linarith
  have hU1 := measureReal_union_le (μ := stdGaussian (EuclideanSpace ℝ (Fin n)))
    ((A ∩ {y | ⟪u, y⟫ < θ * b}) ∪
      ((A ∩ {y | θ * b ≤ ⟪u, y⟫}) ∩ {y | ⟪u, y⟫ < b₀ - L / b₀}))
    {y | b + L / b < ⟪u, y⟫}
  have hU2 := measureReal_union_le (μ := stdGaussian (EuclideanSpace ℝ (Fin n)))
    (A ∩ {y | ⟪u, y⟫ < θ * b}) ((A ∩ {y | θ * b ≤ ⟪u, y⟫}) ∩ {y | ⟪u, y⟫ < b₀ - L / b₀})
  have hmono := measureReal_mono (μ := stdGaussian (EuclideanSpace ℝ (Fin n))) hsubset
  linarith

theorem smallSetBandConcentration_of_one_le :
    ∀ ρ : ℝ, -1 < ρ → ρ < 0 → ∀ C ε : ℝ, 1 ≤ C → 0 < ε → ∃ L p₀ : ℝ, 0 < p₀ ∧
      ∀ (d : ℕ) (A : Set (EuclideanSpace ℝ (Fin d))) (b : ℝ), MeasurableSet A →
        let p := (stdGaussian (EuclideanSpace ℝ (Fin d))).real A
        0 < p → p ≤ p₀ → gaussianTail b = p →
        (∀ w : EuclideanSpace ℝ (Fin d), ‖w‖ = 1 →
          noiseStability ρ A ≤ C * noiseStability ρ (halfSpace w b)) →
        ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 ∧
          (stdGaussian (EuclideanSpace ℝ (Fin d))).real (A \ normalBand u b L) ≤ ε * p := by
  intro ρ hρ1 hρ0 C ε hC hε
  have hρ : ρ ∈ Ioo (-1 : ℝ) 0 := ⟨hρ1, hρ0⟩
  have h1ρ : 0 < 1 + ρ := by linarith
  have h1ρ' : 0 < 1 - ρ := by linarith
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (1 - 3 * ρ) / (2 * (1 - ρ)) := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = -4 * ρ / (1 - ρ) := ⟨_, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = 1 + θ - α := ⟨_, rfl⟩
  have hθm : θ * (2 * (1 - ρ)) = 1 - 3 * ρ := by
    rw [hθ, div_mul_cancel₀ _ (by linarith : (0 : ℝ) < 2 * (1 - ρ)).ne']
  have hαm : α * (1 - ρ) = -4 * ρ := by rw [hα, div_mul_cancel₀ _ h1ρ'.ne']
  have hθ0 : 0 < θ := by nlinarith [hθm, h1ρ']
  have hθ1 : θ < 1 := by nlinarith [hθm, h1ρ']
  have hc₀m : c₀ * (2 * (1 - ρ)) = 3 * (1 + ρ) := by
    rw [hc₀]
    linear_combination hθm - 2 * hαm
  have hc₀0 : 0 < c₀ := by nlinarith [hc₀m, h1ρ', h1ρ]
  have hl : 0 < -ρ / (1 + ρ) := div_pos (by linarith) h1ρ
  have hk : 0 < -ρ / (1 - ρ) := div_pos (by linarith) h1ρ'
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = log (8 * C) + 3 * (-ρ / (1 + ρ)) + 16 * (-ρ / (1 - ρ)) +
      -ρ / (1 + ρ) * (-4 * ρ / (1 - ρ) * (log (4 / θ) + 2 / θ) + 2) := ⟨_, rfl⟩
  have hΛ0 : 0 < Λ := by
    have h1 : 0 < log (8 * C) := log_pos (by linarith)
    have h2 : 0 ≤ log (4 / θ) := log_nonneg (by rw [le_div_iff₀ hθ0]; linarith)
    have h3 : 0 ≤ 2 / θ := div_nonneg (by norm_num) hθ0.le
    have h4 : 0 ≤ -4 * ρ / (1 - ρ) := div_nonneg (by linarith) h1ρ'.le
    have h5 : 0 ≤ -ρ / (1 + ρ) * (-4 * ρ / (1 - ρ) * (log (4 / θ) + 2 / θ) + 2) :=
      mul_nonneg hl.le (add_nonneg (mul_nonneg h4 (add_nonneg h2 h3)) (by norm_num))
    rw [hΛ]
    linarith
  obtain ⟨L, hL⟩ : ∃ L : ℝ,
      L = max (6 * Λ / (-ρ / (1 + ρ) * c₀ * ε)) (max (log (3 / ε)) 0) := ⟨_, rfl⟩
  have hL6 : 6 * Λ ≤ -ρ / (1 + ρ) * c₀ * ε * L := by
    have h := le_max_left (6 * Λ / (-ρ / (1 + ρ) * c₀ * ε)) (max (log (3 / ε)) 0)
    rw [← hL, div_le_iff₀ (mul_pos (mul_pos hl hc₀0) hε)] at h
    linarith
  have hL3 : log (3 / ε) ≤ L := by rw [hL]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hL0 : 0 ≤ L := by rw [hL]; exact (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨B₁, hB₁, hB₁g⟩ := exists_forall_div_le
    ((1 + (log (2 * C) + 4 * ρ ^ 2 / (1 - ρ ^ 2) * (log (2 * π) / 2)) / (-ρ / (1 - ρ))) /
      (1 - θ)) (4 * ρ ^ 2 / (1 - ρ ^ 2) / (-ρ / (1 - ρ) * (1 - θ))) (min (ε / 3) (1 / 4))
    (lt_min (by linarith) (by norm_num))
  refine ⟨L, min (1 / 2) (gaussianTail (max B₁ (2 / c₀))),
    lt_min (by norm_num) (gaussianTail_pos _), ?_⟩
  intro d A b hA
  dsimp only
  intro hp hpp₀ hpb hS
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exfalso
    have hmin := min_le_left (1 / 2 : ℝ) (gaussianTail (max B₁ (2 / c₀)))
    rcases measureReal_eq_zero_or_eq_one A with h | h
    · linarith
    · linarith
  have hbB : max B₁ (2 / c₀) ≤ b :=
    le_of_gaussianTail_le (by rw [hpb]; exact hpp₀.trans (min_le_right _ _))
  have hb1 : 1 ≤ b := hB₁.trans ((le_max_left _ _).trans hbB)
  have hb0 : 0 < b := by linarith
  have hbc : 2 / c₀ ≤ b := (le_max_right _ _).trans hbB
  obtain ⟨u, hu, hum, horth⟩ :=
    exists_unit_inner_eq_norm hd (∫ y in A, y ∂stdGaussian (EuclideanSpace ℝ (Fin d)))
  have hSu := hS u hu
  have hx0 : 0 ≤ (stdGaussian (EuclideanSpace ℝ (Fin d))).real (A ∩ {y | ⟪u, y⟫ < θ * b}) /
      (stdGaussian (EuclideanSpace ℝ (Fin d))).real A := div_nonneg measureReal_nonneg hp.le
  have hη := mul_div_le_of_mul_sub_le hρ hC hb1 hθ1
    (fun hy ↦ barycenter_mul_le_log hρ hC hA hb1 hθ0.le hθ1.le hpb hu hum hSu hy)
  have hδ := hη.trans (hB₁g b ((le_max_left _ _).trans hbB))
  have hδ1 := hδ.trans (min_le_left _ _)
  have hδ2 := hδ.trans (min_le_right _ _)
  have hxb := le_mul_of_one_le_left hx0 hb1
  have e : (stdGaussian (EuclideanSpace ℝ (Fin d))).real (A ∩ {y | ⟪u, y⟫ < θ * b}) =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).real (A ∩ {y | ⟪u, y⟫ < θ * b}) /
        (stdGaussian (EuclideanSpace ℝ (Fin d))).real A *
          (stdGaussian (EuclideanSpace ℝ (Fin d))).real A :=
    (div_mul_cancel₀ _ hp.ne').symm
  have hq1 : (stdGaussian (EuclideanSpace ℝ (Fin d))).real (A ∩ {y | ⟪u, y⟫ < θ * b}) ≤
      ε / 3 * (stdGaussian (EuclideanSpace ℝ (Fin d))).real A := by
    rw [e]
    exact mul_le_mul_of_nonneg_right (hxb.trans hδ1) hp.le
  have hq2 : 2 * b * (stdGaussian (EuclideanSpace ℝ (Fin d))).real (A ∩ {y | ⟪u, y⟫ < θ * b}) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin d))).real A / 2 := by
    rw [e]
    have h := mul_le_mul_of_nonneg_right hδ2 hp.le
    linarith
  rw [hΛ] at hL6 hΛ0
  exact ⟨u, hu, measureReal_diff_normalBand_le hρ hC hε hθ0 hθ1 hα hc₀ hc₀0 hΛ0 hL6 hL3 hL0 hb1
    hbc hA hpb hp (hpp₀.trans (min_le_left _ _)) hu horth hSu hq1 hq2⟩

theorem smallSetBandConcentration : Statements.SmallSetBandConcentration := by
  intro ρ hρ1 hρ0 C ε hε
  obtain ⟨L, p₀, hp₀, h⟩ :=
    smallSetBandConcentration_of_one_le ρ hρ1 hρ0 (max C 1) ε (le_max_right C 1) hε
  refine ⟨L, p₀, hp₀, ?_⟩
  intro d A b hA p hp hpp hb hS
  refine h d A b hA hp hpp hb fun w hw ↦ (hS w hw).trans ?_
  exact mul_le_mul_of_nonneg_right (le_max_left C 1)
    (noiseStability_nonneg_of_measurableSet (B0070.measurableSet_halfSpace w b))

end B0124
