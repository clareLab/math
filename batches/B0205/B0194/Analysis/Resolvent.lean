module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Topology.MetricSpace.Antilipschitz

@[expose] public noncomputable section

namespace B0194

open scoped InnerProductSpace InnerProduct
open Filter Topology ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace E] in
theorem mul_norm_le_norm_of_coercive {L : E →L[ℂ] E} {c : ℝ}
    (hL : ∀ x, c * ‖x‖ ^ 2 ≤ RCLike.re ⟪L x, x⟫_ℂ) (x : E) : c * ‖x‖ ≤ ‖L x‖ := by
  have h1 := hL x
  have h2 : RCLike.re ⟪L x, x⟫_ℂ ≤ ‖L x‖ * ‖x‖ :=
    (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  rcases (norm_nonneg x).eq_or_lt with hx | hx
  · rw [← hx, mul_zero]
    exact norm_nonneg _
  · nlinarith

theorem bijective_of_coercive {L : E →L[ℂ] E} {c : ℝ} (hc : 0 < c)
    (hL : ∀ x, c * ‖x‖ ^ 2 ≤ RCLike.re ⟪L x, x⟫_ℂ) : Function.Bijective L := by
  have hbound : ∀ x, ‖x‖ ≤ (Real.toNNReal c⁻¹ : ℝ) * ‖L x‖ := by
    intro x
    rw [Real.coe_toNNReal _ (inv_nonneg.2 hc.le), inv_mul_eq_div, le_div_iff₀ hc]
    have := mul_norm_le_norm_of_coercive hL x
    linarith [mul_comm c ‖x‖]
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · have h := hbound (x - y)
    rw [map_sub, hxy, sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h)
  · have hcl : IsClosed (L.range : Set E) := by
      rw [LinearMap.coe_range]
      exact (L.antilipschitz_of_bound hbound).isClosed_range L.uniformContinuous
    have hperp : L.rangeᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro w hw
      have h0 : ⟪L w, w⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).1 hw (L w) ⟨w, rfl⟩
      have h1 := hL w
      rw [h0, map_zero] at h1
      have h2 : ‖w‖ ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
      exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)
    have htop := Submodule.topologicalClosure_eq_top_iff.2 hperp
    rw [hcl.submodule_topologicalClosure_eq] at htop
    have hy : y ∈ L.range := htop ▸ Submodule.mem_top
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, hx⟩

def gramShift (T : E →L[ℂ] F) (ε : ℝ) : E →L[ℂ] E :=
  T† ∘L T + (ε : ℂ) • ContinuousLinearMap.id ℂ E

theorem gramShift_apply (T : E →L[ℂ] F) (ε : ℝ) (x : E) :
    gramShift T ε x = (T†) (T x) + (ε : ℂ) • x :=
  rfl

theorem re_inner_gram (T : E →L[ℂ] F) (x : E) : RCLike.re ⟪(T†) (T x), x⟫_ℂ = ‖T x‖ ^ 2 :=
  (T.apply_norm_sq_eq_inner_adjoint_left x).symm

theorem re_inner_gramShift (T : E →L[ℂ] F) (ε : ℝ) (x : E) :
    RCLike.re ⟪gramShift T ε x, x⟫_ℂ = ‖T x‖ ^ 2 + ε * ‖x‖ ^ 2 := by
  have h2 : RCLike.re ⟪(ε : ℂ) • x, x⟫_ℂ = ε * ‖x‖ ^ 2 := by
    rw [inner_smul_left, Complex.conj_ofReal, RCLike.re_to_complex, Complex.re_ofReal_mul,
      ← RCLike.re_to_complex, inner_self_eq_norm_sq]
  rw [gramShift_apply, inner_add_left, map_add, re_inner_gram, h2]

theorem bijective_gramShift (T : E →L[ℂ] F) {ε : ℝ} (hε : 0 < ε) :
    Function.Bijective (gramShift T ε) :=
  bijective_of_coercive hε fun x => by
    rw [re_inner_gramShift]
    nlinarith [sq_nonneg ‖T x‖]

def gramEquiv (T : E →L[ℂ] F) {ε : ℝ} (hε : 0 < ε) : E ≃L[ℂ] E :=
  ContinuousLinearEquiv.ofBijective (gramShift T ε)
    (LinearMap.ker_eq_bot.2 (bijective_gramShift T hε).1)
    (LinearMap.range_eq_top.2 (bijective_gramShift T hε).2)

theorem gramShift_gramEquiv_symm (T : E →L[ℂ] F) {ε : ℝ} (hε : 0 < ε) (v : E) :
    gramShift T ε ((gramEquiv T hε).symm v) = v :=
  ContinuousLinearEquiv.ofBijective_apply_symm_apply _ _ _ v

theorem gramEquiv_symm_gramShift (T : E →L[ℂ] F) {ε : ℝ} (hε : 0 < ε) (v : E) :
    (gramEquiv T hε).symm (gramShift T ε v) = v :=
  ContinuousLinearEquiv.ofBijective_symm_apply_apply _ _ _ v

theorem gram_gramEquiv_symm (T : E →L[ℂ] F) {ε : ℝ} (hε : 0 < ε) (v : E) :
    (T†) (T ((gramEquiv T hε).symm v)) = v - (ε : ℂ) • (gramEquiv T hε).symm v := by
  have h := gramShift_gramEquiv_symm T hε v
  rw [gramShift_apply] at h
  rw [eq_sub_iff_add_eq, h]

theorem mul_norm_gramEquiv_symm_le (T : E →L[ℂ] F) {ε : ℝ} (hε : 0 < ε) (v : E) :
    ε * ‖(gramEquiv T hε).symm v‖ ≤ ‖v‖ := by
  have h := mul_norm_le_norm_of_coercive (L := gramShift T ε) (c := ε) (fun x => by
    rw [re_inner_gramShift]
    nlinarith [sq_nonneg ‖T x‖]) ((gramEquiv T hε).symm v)
  rwa [gramShift_gramEquiv_symm] at h

theorem norm_gram_gramEquiv_symm_le (T : E →L[ℂ] F) {ε : ℝ} (hε : 0 < ε) (v : E) :
    ‖(T†) (T ((gramEquiv T hε).symm v))‖ ≤ ‖v‖ := by
  have hv : v = (T†) (T ((gramEquiv T hε).symm v)) + (ε : ℂ) • (gramEquiv T hε).symm v :=
    (gramShift_gramEquiv_symm T hε v).symm
  have hre : RCLike.re
      ⟪(T†) (T ((gramEquiv T hε).symm v)), (ε : ℂ) • (gramEquiv T hε).symm v⟫_ℂ =
      ε * ‖T ((gramEquiv T hε).symm v)‖ ^ 2 := by
    rw [inner_smul_right, RCLike.re_to_complex, Complex.re_ofReal_mul, ← RCLike.re_to_complex,
      re_inner_gram]
  have hsq : ‖(T†) (T ((gramEquiv T hε).symm v))‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    conv_rhs => rw [hv]
    rw [norm_add_sq (𝕜 := ℂ), hre]
    nlinarith [mul_nonneg hε.le (sq_nonneg ‖T ((gramEquiv T hε).symm v)‖),
      sq_nonneg ‖(ε : ℂ) • (gramEquiv T hε).symm v‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

theorem gramEquiv_symm_of_mem_ker (T : E →L[ℂ] F) {ε : ℝ} (hε : 0 < ε) {u : E} (hu : T u = 0) :
    (gramEquiv T hε).symm u = ((ε : ℂ)⁻¹) • u := by
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have h : gramShift T ε (((ε : ℂ)⁻¹) • u) = u := by
    rw [gramShift_apply]
    simp only [map_smul, hu, map_zero, smul_zero, zero_add, smul_smul, mul_inv_cancel₀ hε',
      one_smul]
  conv_lhs => rw [← h]
  exact gramEquiv_symm_gramShift T hε _

theorem norm_gram_gramEquiv_symm_gram_sub_le (T : E →L[ℂ] F) {ε : ℝ} (hε : 0 < ε) (y : E) :
    ‖(T†) (T ((gramEquiv T hε).symm ((T†) (T y)))) - (T†) (T y)‖ ≤ 2 * ε * ‖y‖ := by
  have h1 : (gramEquiv T hε).symm ((T†) (T y)) = y - (ε : ℂ) • (gramEquiv T hε).symm y := by
    have h := gramEquiv_symm_gramShift T hε y
    rw [gramShift_apply, map_add, map_smul] at h
    rw [eq_sub_iff_add_eq, h]
  have h2 : (T†) (T ((gramEquiv T hε).symm ((T†) (T y)))) - (T†) (T y) =
      -((ε : ℂ) • y) + ((ε : ℂ) * ε) • (gramEquiv T hε).symm y := by
    rw [gram_gramEquiv_symm, h1]
    simp only [smul_sub, smul_smul]
    abel
  have h3 := mul_norm_gramEquiv_symm_le T hε y
  rw [h2]
  have h4 := norm_add_le (-((ε : ℂ) • y)) (((ε : ℂ) * ε) • (gramEquiv T hε).symm y)
  have h5 : ‖-((ε : ℂ) • y)‖ = ε * ‖y‖ := by
    rw [norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg hε.le]
  have h6 : ‖((ε : ℂ) * ε) • (gramEquiv T hε).symm y‖ = ε * (ε * ‖(gramEquiv T hε).symm y‖) := by
    rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le, mul_assoc]
  nlinarith [mul_le_mul_of_nonneg_left h3 hε.le]

theorem norm_gram_gramEquiv_symm_sub_le (T : E →L[ℂ] F) {ε : ℝ} (hε : 0 < ε) (p y : E) :
    ‖(T†) (T ((gramEquiv T hε).symm p)) - p‖ ≤ 2 * ‖p - (T†) (T y)‖ + 2 * ε * ‖y‖ := by
  have h1 := norm_gram_gramEquiv_symm_le T hε (p - (T†) (T y))
  have h2 := norm_gram_gramEquiv_symm_gram_sub_le T hε y
  have hsplit : (T†) (T ((gramEquiv T hε).symm p)) - p =
      (T†) (T ((gramEquiv T hε).symm (p - (T†) (T y)))) +
        ((T†) (T ((gramEquiv T hε).symm ((T†) (T y)))) - (T†) (T y)) - (p - (T†) (T y)) := by
    rw [map_sub ((gramEquiv T hε).symm), map_sub T, map_sub (T†)]
    abel
  rw [hsplit]
  have h3 := norm_sub_le ((T†) (T ((gramEquiv T hε).symm (p - (T†) (T y)))) +
    ((T†) (T ((gramEquiv T hε).symm ((T†) (T y)))) - (T†) (T y))) (p - (T†) (T y))
  have h4 := norm_add_le ((T†) (T ((gramEquiv T hε).symm (p - (T†) (T y)))))
    ((T†) (T ((gramEquiv T hε).symm ((T†) (T y)))) - (T†) (T y))
  linarith

theorem tendsto_gram_gramEquiv_symm_of_mem_closure (T : E →L[ℂ] F) {p : E}
    (hp : p ∈ (T† ∘L T).range.topologicalClosure) :
    Tendsto (fun k : ℕ => (T†) (T ((gramEquiv T (Nat.one_div_pos_of_nat (n := k))).symm p)))
      atTop (𝓝 p) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hp
  obtain ⟨w, hw, hdist⟩ := hp (η / 4) (by positivity)
  obtain ⟨y, rfl⟩ := LinearMap.mem_range.1 hw
  have hy : ‖p - (T†) (T y)‖ < η / 4 := by
    rw [dist_eq_norm] at hdist
    exact hdist
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (K := ℝ)
    (show 0 < η / 4 / (2 * ‖y‖ + 1) by positivity)
  refine ⟨N, fun k hk => ?_⟩
  have hεk : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
  have h1 := norm_gram_gramEquiv_symm_sub_le T (Nat.one_div_pos_of_nat (n := k)) p y
  have hsmall : 2 * (1 / ((k : ℝ) + 1)) * ‖y‖ < η / 4 := by
    have h2 : 1 / ((k : ℝ) + 1) < η / 4 / (2 * ‖y‖ + 1) := lt_of_le_of_lt hεk hN
    rw [lt_div_iff₀ (by positivity)] at h2
    nlinarith [norm_nonneg y]
  rw [dist_eq_norm]
  exact lt_of_le_of_lt h1 (by linarith)

theorem orthogonal_ker_eq_closure_range_gram (T : E →L[ℂ] F) :
    (T.ker)ᗮ = (T† ∘L T).range.topologicalClosure := by
  rw [← T.ker_adjoint_comp_self, orthogonal_ker, adjoint_comp, adjoint_adjoint]

theorem tendsto_gram_gramEquiv_symm (T : E →L[ℂ] F) (v : E) :
    Tendsto (fun k : ℕ => (T†) (T ((gramEquiv T (Nat.one_div_pos_of_nat (n := k))).symm v)))
      atTop (𝓝 ((T.ker)ᗮ.starProjection v)) := by
  have : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
  have hsplit := (T.ker).starProjection_add_starProjection_orthogonal v
  have hq : T ((T.ker).starProjection v) = 0 :=
    LinearMap.mem_ker.1 ((T.ker).starProjection_apply_mem v)
  have hp : (T.ker)ᗮ.starProjection v ∈ (T† ∘L T).range.topologicalClosure :=
    (SetLike.ext_iff.1 (orthogonal_ker_eq_closure_range_gram T) _).1
      ((T.ker)ᗮ.starProjection_apply_mem v)
  have hzero : ∀ k : ℕ,
      (T†) (T ((gramEquiv T (Nat.one_div_pos_of_nat (n := k))).symm
        ((T.ker).starProjection v))) = 0 := by
    intro k
    rw [gramEquiv_symm_of_mem_ker T Nat.one_div_pos_of_nat hq, map_smul, hq, smul_zero, map_zero]
  have heq : (fun k : ℕ => (T†) (T ((gramEquiv T (Nat.one_div_pos_of_nat (n := k))).symm v))) =
      fun k : ℕ => (T†) (T ((gramEquiv T (Nat.one_div_pos_of_nat (n := k))).symm
        ((T.ker)ᗮ.starProjection v))) := by
    funext k
    conv_lhs => rw [← hsplit]
    rw [map_add, map_add, map_add, hzero k, zero_add]
  rw [heq]
  exact tendsto_gram_gramEquiv_symm_of_mem_closure T hp

end B0194
