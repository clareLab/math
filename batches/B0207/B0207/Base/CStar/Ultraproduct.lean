module

public import B0207.Base.Statements.Main
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

namespace B0207

open Filter Topology
open scoped ENNReal

theorem tendsto_limUnder_of_eventually_norm_le {ι : Type*} {U : Ultrafilter ι} {g : ι → ℂ}
    {M : ℝ} (hg : ∀ᶠ i in (U : Filter ι), ‖g i‖ ≤ M) :
    Tendsto g U (𝓝 (limUnder (U : Filter ι) g)) := by
  obtain ⟨x, -, hx⟩ := (isCompact_closedBall (0 : ℂ) M).ultrafilter_le_nhds (U.map g)
    (by
      rw [Ultrafilter.coe_map, le_principal_iff]
      exact mem_map.2 (hg.mono fun i hi => mem_closedBall_zero_iff.2 hi))
  rw [Ultrafilter.coe_map] at hx
  exact tendsto_nhds_limUnder ⟨x, hx⟩

variable {ι : Type*} {A : ι → Type*} [∀ i, NormedAddCommGroup (A i)] [∀ i, NormedSpace ℂ (A i)]

theorem norm_apply_apply_le {ψ : ∀ i, StrongDual ℂ (A i)} {M : ℝ} (hψ : ∀ i, ‖ψ i‖ ≤ M)
    (b : lp A ∞) (i : ι) : ‖ψ i (b i)‖ ≤ M * ‖b‖ :=
  ((ψ i).le_opNorm (b i)).trans (mul_le_mul (hψ i)
    (lp.norm_apply_le_norm ENNReal.top_ne_zero b i) (norm_nonneg _) ((norm_nonneg _).trans (hψ i)))

theorem tendsto_apply_limUnder (U : Ultrafilter ι) {ψ : ∀ i, StrongDual ℂ (A i)} {M : ℝ}
    (hψ : ∀ i, ‖ψ i‖ ≤ M) (b : lp A ∞) :
    Tendsto (fun i => ψ i (b i)) U (𝓝 (limUnder (U : Filter ι) fun i => ψ i (b i))) :=
  tendsto_limUnder_of_eventually_norm_le (Eventually.of_forall (norm_apply_apply_le hψ b))

noncomputable def ultraproductFunctional (U : Ultrafilter ι) (ψ : ∀ i, StrongDual ℂ (A i))
    (M : ℝ) (hψ : ∀ i, ‖ψ i‖ ≤ M) : StrongDual ℂ (lp A ∞) :=
  LinearMap.mkContinuous
    { toFun := fun b => limUnder (U : Filter ι) fun i => ψ i (b i)
      map_add' := fun b c => by
        refine tendsto_nhds_unique (tendsto_apply_limUnder U hψ (b + c)) ?_
        refine Tendsto.congr (fun i => ?_)
          ((tendsto_apply_limUnder U hψ b).add (tendsto_apply_limUnder U hψ c))
        exact (map_add (ψ i) (b i) (c i)).symm
      map_smul' := fun t b => by
        refine tendsto_nhds_unique (tendsto_apply_limUnder U hψ (t • b)) ?_
        refine Tendsto.congr (fun i => ?_) ((tendsto_apply_limUnder U hψ b).const_smul t)
        exact (map_smul (ψ i) t (b i)).symm }
    M fun b => le_of_tendsto' (tendsto_apply_limUnder U hψ b).norm (norm_apply_apply_le hψ b)

theorem tendsto_ultraproductFunctional (U : Ultrafilter ι) {ψ : ∀ i, StrongDual ℂ (A i)}
    {M : ℝ} (hψ : ∀ i, ‖ψ i‖ ≤ M) (b : lp A ∞) :
    Tendsto (fun i => ψ i (b i)) U (𝓝 (ultraproductFunctional U ψ M hψ b)) :=
  tendsto_apply_limUnder U hψ b

theorem norm_ultraproductFunctional_le (U : Ultrafilter ι) {ψ : ∀ i, StrongDual ℂ (A i)}
    {M : ℝ} (hψ : ∀ i, ‖ψ i‖ ≤ M) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ᶠ i in (U : Filter ι), ‖ψ i‖ ≤ K) : ‖ultraproductFunctional U ψ M hψ‖ ≤ K := by
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun b => ?_
  refine le_of_tendsto (tendsto_ultraproductFunctional U hψ b).norm (h.mono fun i hi => ?_)
  exact ((ψ i).le_opNorm (b i)).trans
    (mul_le_mul hi (lp.norm_apply_le_norm ENNReal.top_ne_zero b i) (norm_nonneg _) hK)

theorem le_norm_ultraproductFunctional (U : Ultrafilter ι) {ψ : ∀ i, StrongDual ℂ (A i)}
    {M : ℝ} (hψ : ∀ i, ‖ψ i‖ ≤ M) {r : ℝ} (h : ∀ᶠ i in (U : Filter ι), r < ‖ψ i‖) :
    r ≤ ‖ultraproductFunctional U ψ M hψ‖ := by
  have hex : ∀ i, ∃ x : A i, ‖x‖ ≤ 1 ∧ (r < ‖ψ i‖ → r < ‖ψ i x‖) := fun i => by
    by_cases hr : r < ‖ψ i‖
    · obtain ⟨x, hx, hrx⟩ := (ψ i).exists_lt_apply_of_lt_opNorm hr
      exact ⟨x, hx.le, fun _ => hrx⟩
    · exact ⟨0, by simp, fun h' => absurd h' hr⟩
  choose b hb1 hb2 using hex
  let B : lp A ∞ := ⟨b, memℓp_infty ⟨1, by rintro _ ⟨i, rfl⟩; exact hb1 i⟩⟩
  have hB : ‖B‖ ≤ 1 := lp.norm_le_of_forall_le zero_le_one fun i => hb1 i
  have h1 : r ≤ ‖ultraproductFunctional U ψ M hψ B‖ :=
    ge_of_tendsto (tendsto_ultraproductFunctional U hψ B).norm
      (h.mono fun i hi => (hb2 i hi).le)
  calc r ≤ ‖ultraproductFunctional U ψ M hψ B‖ := h1
    _ ≤ ‖ultraproductFunctional U ψ M hψ‖ * ‖B‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖ultraproductFunctional U ψ M hψ‖ := mul_le_of_le_one_right (norm_nonneg _) hB

theorem ultraproductFunctional_sub (U : Ultrafilter ι) {ψ ψ' : ∀ i, StrongDual ℂ (A i)}
    {M M' : ℝ} (hψ : ∀ i, ‖ψ i‖ ≤ M) (hψ' : ∀ i, ‖ψ' i‖ ≤ M') :
    ultraproductFunctional U ψ M hψ - ultraproductFunctional U ψ' M' hψ' =
      ultraproductFunctional U (ψ - ψ') (M + M')
        (fun i => (norm_sub_le (ψ i) (ψ' i)).trans (add_le_add (hψ i) (hψ' i))) := by
  ext b
  refine tendsto_nhds_unique ?_ (tendsto_ultraproductFunctional U _ b)
  exact ((tendsto_ultraproductFunctional U hψ b).sub (tendsto_ultraproductFunctional U hψ' b))

theorem exists_hasDistortionLE_univ {α : Type*} (U : Ultrafilter ι) (S : ι → Set α)
    (hS : ∀ x, ∀ᶠ i in (U : Filter ι), x ∈ S i) (d : α → α → ℝ) (D : ℝ)
    (f : ∀ i, α → StrongDual ℂ (A i)) (hf : ∀ i, HasDistortionLE d (‖·‖) (S i) (f i) D) :
    ∃ F : α → StrongDual ℂ (lp A ∞), HasDistortionLE d (‖·‖) Set.univ F D := by
  classical
  rcases isEmpty_or_nonempty α with hα | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ => 0, 1, one_pos, fun x => isEmptyElim x⟩
  choose c hc hcf using hf
  have hnorm : ∀ i, ‖(((c i)⁻¹ : ℝ) : ℂ)‖ = (c i)⁻¹ := fun i => by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hc i).le)]
  let φ : α → ∀ i, StrongDual ℂ (A i) := fun x i =>
    if x ∈ S i ∧ x₀ ∈ S i then (((c i)⁻¹ : ℝ) : ℂ) • (f i x - f i x₀) else 0
  have hφ : ∀ x i, ‖φ x i‖ ≤ |D * d x x₀| := by
    intro x i
    simp only [φ]
    split_ifs with hx
    · rw [norm_smul, hnorm]
      calc (c i)⁻¹ * ‖f i x - f i x₀‖ ≤ (c i)⁻¹ * (D * c i * d x x₀) :=
            mul_le_mul_of_nonneg_left (hcf i x hx.1 x₀ hx.2).2 (inv_nonneg.2 (hc i).le)
        _ = D * d x x₀ := by
            rw [mul_comm D, mul_assoc, ← mul_assoc, inv_mul_cancel₀ (hc i).ne', one_mul]
        _ ≤ |D * d x x₀| := le_abs_self _
    · rw [norm_zero]
      exact abs_nonneg _
  have hdiff : ∀ x y i, x ∈ S i → y ∈ S i → x₀ ∈ S i →
      ‖φ x i - φ y i‖ = (c i)⁻¹ * ‖f i x - f i y‖ := by
    intro x y i hx hy h0
    have e : φ x i - φ y i = (((c i)⁻¹ : ℝ) : ℂ) • (f i x - f i y) := by
      simp only [φ, hx, hy, h0, and_self, ite_true, smul_sub]
      abel
    rw [e, norm_smul, hnorm]
  have hev : ∀ x y, ∀ᶠ i in (U : Filter ι), x ∈ S i ∧ y ∈ S i ∧ x₀ ∈ S i :=
    fun x y => (hS x).and ((hS y).and (hS x₀))
  refine ⟨fun x => ultraproductFunctional U (φ x) _ (hφ x), 1, one_pos, fun x _ y _ => ?_⟩
  beta_reduce
  rw [ultraproductFunctional_sub, one_mul, mul_one]
  obtain ⟨i, hx, hy, h0⟩ := (hev x y).exists
  have hDd : 0 ≤ D * d x y := by
    have h2 := (norm_nonneg _).trans (hcf i x hx y hy).2
    have h3 : D * c i * d x y = c i * (D * d x y) := by ring
    rw [h3] at h2
    exact le_of_mul_le_mul_left (by rw [mul_zero]; exact h2) (hc i)
  constructor
  · refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
    by_contra hlt'
    have hlt := not_le.1 hlt'
    refine absurd hr (not_lt.2 ?_)
    refine le_norm_ultraproductFunctional U _ ?_
    filter_upwards [hev x y] with j ⟨hxj, hyj, h0j⟩
    rw [Pi.sub_apply, hdiff x y j hxj hyj h0j]
    refine hlt.trans_le ((le_inv_mul_iff₀ (hc j)).2 ?_)
    exact (hcf j x hxj y hyj).1
  · refine norm_ultraproductFunctional_le U _ hDd ?_
    filter_upwards [hev x y] with j ⟨hxj, hyj, h0j⟩
    rw [Pi.sub_apply, hdiff x y j hxj hyj h0j, inv_mul_le_iff₀ (hc j)]
    have h3 : D * c j * d x y = c j * (D * d x y) := by ring
    rw [← h3]
    exact (hcf j x hxj y hyj).2

end B0207
