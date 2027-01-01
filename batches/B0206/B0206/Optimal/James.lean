module

public import B0206.Optimal.Helly
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Module.RieszLemma
public import Mathlib.Analysis.Convex.Cone.Extension

@[expose] public section

namespace B0206.Optimal

open NormedSpace

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem exists_bidual_far_from_range [CompleteSpace Z]
    (hZ : ¬ Function.Surjective (inclusionInDoubleDual ℝ Z)) {r : ℝ} (hr : r < 1) :
    ∃ Φ : StrongDual ℝ (StrongDual ℝ Z), 0 < ‖Φ‖ ∧
      ∀ z, r * ‖Φ‖ ≤ ‖Φ - inclusionInDoubleDual ℝ Z z‖ := by
  let J := inclusionInDoubleDualLi (E := Z) ℝ
  obtain ⟨x₀, hx₀, hdist⟩ :=
    @riesz_lemma ℝ _ (StrongDual ℝ (StrongDual ℝ Z)) _ _ (LinearMap.range J.toLinearMap) (by
      rw [LinearMap.coe_range]
      exact J.isometry.isUniformInducing.isComplete_range.isClosed) (by
      by_contra h
      push Not at h
      apply hZ
      intro x
      obtain ⟨z, hz⟩ := h x
      exact ⟨z, hz⟩) r hr
  have hx₀0 : x₀ ≠ 0 := fun h => hx₀ (h ▸ Submodule.zero_mem _)
  refine ⟨x₀, lt_of_le_of_ne (ContinuousLinearMap.opNorm_nonneg x₀)
    (fun h => hx₀0 ((ContinuousLinearMap.opNorm_zero_iff x₀).1 h.symm)), fun z => ?_⟩
  exact hdist (J z) ⟨z, rfl⟩

theorem exists_annihilating_functional (Φ : StrongDual ℝ (StrongDual ℝ Z)) {r θ s : ℝ}
    (hθ : 0 < θ) (hθr : θ < r) (hs : 0 < s)
    (hΦ : ∀ z, r * s ≤ ‖Φ - inclusionInDoubleDual ℝ Z z‖) {m : ℕ} (x : Fin m → Z) :
    ∃ ξ : StrongDual ℝ Z, ‖ξ‖ ≤ 1 ∧ Φ ξ = θ * s ∧ ∀ i, ξ (x i) = 0 := by
  set θ' := (θ + r) / 2 * s with hθ'def
  have hθ'1 : θ * s < θ' := by rw [hθ'def]; nlinarith
  have hθ'2 : θ' < r * s := by rw [hθ'def]; nlinarith
  have hθ'0 : 0 ≤ θ' := by nlinarith
  by_contra hno
  have hclaim : ∀ ξ : StrongDual ℝ Z, (∀ i, ξ (x i) = 0) → Φ ξ ≤ θ' * ‖ξ‖ := by
    intro ξ hξ
    by_contra hlt
    push Not at hlt
    have hpos : 0 < Φ ξ := lt_of_le_of_lt (mul_nonneg hθ'0 (norm_nonneg _)) hlt
    apply hno
    refine ⟨(θ * s / Φ ξ) • ξ, ?_, ?_, fun i => ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (mul_pos hθ hs) hpos),
        div_mul_eq_mul_div, div_le_one hpos]
      nlinarith [norm_nonneg ξ]
    · rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne']
    · rw [smul_apply, hξ i, smul_zero]
  obtain ⟨M, hM⟩ : ∃ M : Submodule ℝ (StrongDual ℝ Z), ∀ ξ, ξ ∈ M ↔ ∀ i, ξ (x i) = 0 :=
    ⟨⨅ i, LinearMap.ker ((inclusionInDoubleDual ℝ Z (x i) : StrongDual ℝ Z →L[ℝ] ℝ) :
      StrongDual ℝ Z →ₗ[ℝ] ℝ), fun ξ => by simp⟩
  obtain ⟨g, hg1, hg2⟩ := exists_extension_of_le_sublinear
    ⟨M, (Φ : StrongDual ℝ Z →ₗ[ℝ] ℝ).comp M.subtype⟩ (fun ξ => θ' * ‖ξ‖)
    (fun a ha ξ => by simp only [norm_smul, Real.norm_eq_abs, abs_of_pos ha]; ring)
    (fun ξ η => by nlinarith [mul_le_mul_of_nonneg_left (norm_add_le ξ η) hθ'0])
    (fun ξ => hclaim ξ.1 ((hM ξ.1).1 ξ.2))
  have hgabs : ∀ ξ, ‖g ξ‖ ≤ θ' * ‖ξ‖ := by
    intro ξ
    have h1 := hg2 ξ
    have h2 := hg2 (-ξ)
    simp only [map_neg, norm_neg] at h2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  let G : StrongDual ℝ (StrongDual ℝ Z) := g.mkContinuous θ' hgabs
  have hGn : ‖G‖ ≤ θ' := LinearMap.mkContinuous_norm_le g hθ'0 hgabs
  have hker : ∀ ξ, (∀ i, inclusionInDoubleDual ℝ Z (x i) ξ = 0) → (Φ - G) ξ = 0 := by
    intro ξ hξ
    have hmem : ξ ∈ M := (hM ξ).2 fun i => by simpa using hξ i
    have h := hg1 ⟨ξ, hmem⟩
    simp only [sub_apply, G, LinearMap.mkContinuous_apply]
    rw [h]
    simp
  obtain ⟨a, ha⟩ :=
    exists_eq_sum_of_ker_le (fun i => inclusionInDoubleDual ℝ Z (x i)) (Φ - G) hker
  have hz : Φ - G = inclusionInDoubleDual ℝ Z (∑ i, a i • x i) := by
    rw [ha, map_sum]
    simp only [map_smul]
  have hd := hΦ (∑ i, a i • x i)
  rw [← hz] at hd
  have e : ‖Φ - (Φ - G)‖ = ‖G‖ := congrArg norm (sub_sub_cancel Φ G)
  linarith

theorem james_finite [CompleteSpace Z] (hZ : ¬ Function.Surjective (inclusionInDoubleDual ℝ Z))
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (n : ℕ) :
    ∃ (x : Fin n → Z) (ξ : Fin n → StrongDual ℝ Z), (∀ i, ‖x i‖ ≤ 1) ∧ (∀ j, ‖ξ j‖ ≤ 1) ∧
      ∀ i j, ξ j (x i) = if j ≤ i then θ else 0 := by
  set θ₀ := (1 + θ) / 2 with hθ₀def
  have hθ₀ : θ < θ₀ := by linarith
  have hθ₀1 : θ₀ < 1 := by linarith
  have hθ₀0 : 0 < θ₀ := by linarith
  obtain ⟨Φ, hΦpos, hΦ⟩ := exists_bidual_far_from_range hZ (r := (θ₀ + 1) / 2) (by linarith)
  set s := ‖Φ‖ with hsdef
  set R := s * (θ₀ / θ) with hRdef
  have hsR : s < R := by
    rw [hRdef]
    have : 1 < θ₀ / θ := (one_lt_div hθ0).2 hθ₀
    nlinarith
  have step : ∀ m : ℕ, ∃ (x : ℕ → Z) (ξ : ℕ → StrongDual ℝ Z),
      (∀ i < m, ‖x i‖ ≤ R ∧ ‖ξ i‖ ≤ 1 ∧ Φ (ξ i) = θ₀ * s) ∧
      ∀ i < m, ∀ j < m, ξ j (x i) = if j ≤ i then θ₀ * s else 0 := by
    intro m
    induction m with
    | zero => exact ⟨0, 0, fun i hi => absurd hi (Nat.not_lt_zero i),
        fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ m ih =>
      obtain ⟨x, ξ, h1, h2⟩ := ih
      obtain ⟨η, hη1, hη2, hη3⟩ := exists_annihilating_functional Φ hθ₀0 (by linarith) hΦpos
        hΦ (fun i : Fin m => x i)
      let ξ' : ℕ → StrongDual ℝ Z := Function.update ξ m η
      have hξ'm : ξ' m = η := Function.update_self m η ξ
      have hξ'lt : ∀ i < m, ξ' i = ξ i := fun i hi => Function.update_of_ne hi.ne η ξ
      obtain ⟨v, hv1, hv2⟩ := helly Φ (fun i : Fin (m + 1) => ξ' i) hsR
      let x' : ℕ → Z := Function.update x m v
      have hx'm : x' m = v := Function.update_self m v x
      have hx'lt : ∀ i < m, x' i = x i := fun i hi => Function.update_of_ne hi.ne v x
      have hΦξ' : ∀ i < m + 1, Φ (ξ' i) = θ₀ * s := by
        intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · rw [hξ'lt i hi]
          exact (h1 i hi).2.2
        · rw [hξ'm, hη2]
      refine ⟨x', ξ', fun i hi => ?_, fun i hi j hj => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · rw [hx'lt i hi, hξ'lt i hi]
          exact h1 i hi
        · rw [hx'm, hξ'm]
          exact ⟨hv1, hη1, hη2⟩
      · have hvj : ξ' j v = θ₀ * s := by
          rw [hv2 ⟨j, hj⟩]
          exact hΦξ' j hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · rw [hx'lt i hi]
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · rw [hξ'lt j hj]
            exact h2 i hi j hj
          · rw [hξ'm, hη3 ⟨i, hi⟩, ite_eq_right (by omega)]
        · rw [hx'm, hvj, ite_eq_left (by omega)]
  obtain ⟨x, ξ, h1, h2⟩ := step n
  have hc : 0 < θ / (θ₀ * s) := div_pos hθ0 (mul_pos hθ₀0 hΦpos)
  refine ⟨fun i => (θ / (θ₀ * s)) • x i, fun j => ξ j, fun i => ?_, fun j => (h1 j j.2).2.1,
    fun i j => ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    have h := (h1 i i.2).1
    calc θ / (θ₀ * s) * ‖x i‖ ≤ θ / (θ₀ * s) * R := mul_le_mul_of_nonneg_left h hc.le
      _ = 1 := by
        rw [hRdef]
        field_simp
  · rw [map_smul, smul_eq_mul, h2 i i.2 j j.2]
    by_cases hji : j ≤ i
    · rw [ite_eq_left (Fin.le_def.1 hji), ite_eq_left hji]
      field_simp
    · rw [ite_eq_right (fun h => hji (Fin.le_def.2 h)), ite_eq_right hji, mul_zero]

end B0206.Optimal
