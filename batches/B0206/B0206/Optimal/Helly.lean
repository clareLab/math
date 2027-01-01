module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

namespace B0206.Optimal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem exists_eq_sum_of_ker_le {k : ℕ} (L : Fin k → StrongDual ℝ V) (f : StrongDual ℝ V)
    (h : ∀ v, (∀ i, L i v = 0) → f v = 0) : ∃ a : Fin k → ℝ, f = ∑ i, a i • L i := by
  have hker : ⨅ i, LinearMap.ker ((L i : V →L[ℝ] ℝ) : V →ₗ[ℝ] ℝ) ≤
      LinearMap.ker (f : V →ₗ[ℝ] ℝ) := by
    intro v hv
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv ⊢
    exact h v hv
  obtain ⟨a, ha⟩ :=
    (Submodule.mem_span_range_iff_exists_fun ℝ).1 (mem_span_of_iInf_ker_le_ker hker)
  refine ⟨a, ContinuousLinearMap.ext fun v => ?_⟩
  have hv := congrArg (fun g : V →ₗ[ℝ] ℝ => g v) ha
  simp only [LinearMap.sum_apply, LinearMap.smul_apply,
    ContinuousLinearMap.coe_coe, smul_eq_mul] at hv
  simp only [sum_apply, smul_apply,
    smul_eq_mul]
  exact hv.symm

theorem exists_apply_eq_of_bidual (Φ : StrongDual ℝ (StrongDual ℝ V)) {k : ℕ}
    (ξ : Fin k → StrongDual ℝ V) : ∃ v : V, ∀ i, ξ i v = Φ (ξ i) := by
  by_contra hno
  let T : V →ₗ[ℝ] (Fin k → ℝ) := LinearMap.pi fun i => (ξ i : V →ₗ[ℝ] ℝ)
  have hc : (fun i => Φ (ξ i)) ∉ LinearMap.range T := by
    rintro ⟨v, hv⟩
    exact hno ⟨v, fun i => congrFun hv i⟩
  obtain ⟨ℓ, hℓc, hℓ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hc inferInstance
  let g : StrongDual ℝ V := ∑ i, ℓ (Pi.single i 1) • ξ i
  have hT : ∀ v, ℓ (T v) = 0 := by
    intro v
    have hmem : ℓ (T v) ∈ (LinearMap.range T).map ℓ := ⟨T v, ⟨v, rfl⟩, rfl⟩
    rw [hℓ] at hmem
    exact hmem
  have hg : g = 0 := by
    ext v
    have hv := hT v
    rw [LinearMap.pi_apply_eq_sum_univ ℓ] at hv
    simp only [T, LinearMap.pi_apply, ContinuousLinearMap.coe_coe, smul_eq_mul] at hv
    simp only [g, sum_apply, smul_apply,
      smul_eq_mul, zero_apply]
    refine Eq.trans ?_ hv
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    congr 2
    funext j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Ne.symm hij, hij]
  apply hℓc
  rw [LinearMap.pi_apply_eq_sum_univ ℓ]
  have hΦ := congrArg Φ hg
  simp only [g, map_sum, map_smul, smul_eq_mul, map_zero] at hΦ
  refine Eq.trans ?_ hΦ
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]
  congr 2
  funext j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [Ne.symm hij, hij]

theorem helly (Φ : StrongDual ℝ (StrongDual ℝ V)) {k : ℕ} (ξ : Fin k → StrongDual ℝ V) {R : ℝ}
    (hR : ‖Φ‖ < R) : ∃ v : V, ‖v‖ ≤ R ∧ ∀ i, ξ i v = Φ (ξ i) := by
  have hR0 : 0 < R := lt_of_le_of_lt (ContinuousLinearMap.opNorm_nonneg Φ) hR
  obtain ⟨v₀, hv₀⟩ := exists_apply_eq_of_bidual Φ ξ
  by_contra hno
  push Not at hno
  let A : Set V := {v | ∀ i, ξ i v = Φ (ξ i)}
  have hA : Convex ℝ A := by
    intro v hv w hw s t _ _ hst i
    simp only [map_add, map_smul, smul_eq_mul, hv i, hw i]
    rw [← add_mul, hst, one_mul]
  have hdisj : Disjoint (Metric.ball (0 : V) R) A := by
    rw [Set.disjoint_left]
    intro v hv hvA
    obtain ⟨i, hi⟩ := hno v (mem_ball_zero_iff.1 hv).le
    exact hi (hvA i)
  obtain ⟨f, u, hfu, hfA⟩ :=
    geometric_hahn_banach_open (convex_ball 0 _) Metric.isOpen_ball hA hdisj
  have hu : 0 < u := by
    simpa using hfu 0 (Metric.mem_ball_self hR0)
  have hfker : ∀ v, (∀ i, ξ i v = 0) → f v = 0 := by
    intro v hv
    by_contra hne
    have hmem : v₀ + ((u - f v₀ - 1) / f v) • v ∈ A := by
      intro i
      simp only [map_add, map_smul, smul_eq_mul, hv i, mul_zero, add_zero, hv₀ i]
    have h := hfA _ hmem
    simp only [map_add, map_smul, smul_eq_mul] at h
    rw [div_mul_cancel₀ _ hne] at h
    linarith
  obtain ⟨a, ha⟩ := exists_eq_sum_of_ker_le ξ f hfker
  have hΦf : Φ f = f v₀ := by
    rw [ha]
    simp only [map_sum, map_smul, smul_eq_mul, sum_apply,
      smul_apply, hv₀]
  have hnorm : R * ‖f‖ ≤ u := by
    by_contra hlt
    push Not at hlt
    have hr : u / R < ‖f‖ := by
      rw [div_lt_iff₀ hR0]
      linarith
    obtain ⟨x, hx, hfx⟩ := f.exists_lt_apply_of_lt_opNorm hr
    rw [Real.norm_eq_abs] at hfx
    have hball : ∀ c : ℝ, |c| = 1 → c • (R • x) ∈ Metric.ball (0 : V) R := by
      intro c hc
      rw [mem_ball_zero_iff, norm_smul, norm_smul, Real.norm_eq_abs, hc, one_mul,
        Real.norm_eq_abs, abs_of_pos hR0]
      nlinarith
    rcases le_or_gt 0 (f x) with hpos | hneg
    · have h := hfu _ (hball 1 (by simp))
      simp only [one_smul, map_smul, smul_eq_mul] at h
      rw [abs_of_nonneg hpos, div_lt_iff₀ hR0] at hfx
      linarith
    · have h := hfu _ (hball (-1) (by simp))
      simp only [neg_smul, one_smul, map_neg, map_smul, smul_eq_mul] at h
      rw [abs_of_neg hneg, div_lt_iff₀ hR0] at hfx
      linarith
  have hΦle : Φ f ≤ ‖Φ‖ * ‖f‖ := by
    have h := Φ.le_opNorm f
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  have h1 : u ≤ f v₀ := hfA v₀ hv₀
  have hf0 : ‖f‖ = 0 := by
    have h2 : (R - ‖Φ‖) * ‖f‖ ≤ 0 := by nlinarith
    have h3 : 0 < R - ‖Φ‖ := by linarith
    nlinarith [norm_nonneg f, mul_nonneg h3.le (norm_nonneg f)]
  rw [hf0, mul_zero] at hΦle
  linarith

end B0206.Optimal
