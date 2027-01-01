module

public import B0206.Mixed.Duality

@[expose] public section

namespace B0206.Mixed

open Finset Filter Topology

section Transfer

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

theorem matrixBoundFun_comp {N : W → ℝ} {r s K : ℝ} (h : MatrixBoundFun N r s K)
    (Φ : V →ₗ[ℝ] W) : MatrixBoundFun (fun v => N (Φ v)) r s K := by
  intro m n M c hM x
  have := h m n M c hM (fun j => Φ (x j))
  simpa only [map_sum, map_smul] using this

theorem orthoBoundFun_comp {N : W → ℝ} {n : ℕ} {K : ℝ} (h : OrthoBoundFun N n K)
    (Φ : V →ₗ[ℝ] W) : OrthoBoundFun (fun v => N (Φ v)) n K := by
  intro U hU x
  have := h U hU (fun j => Φ (x j))
  simpa only [map_sum, map_smul] using this

theorem orthoBoundFun_of_comp_surjective {N : W → ℝ} {n : ℕ} {K : ℝ} (Φ : V →ₗ[ℝ] W)
    (hΦ : Function.Surjective Φ) (h : OrthoBoundFun (fun v => N (Φ v)) n K) :
    OrthoBoundFun N n K := by
  intro U hU x
  choose y hy using fun j => hΦ (x j)
  have := h U hU y
  simpa only [map_sum, map_smul, hy] using this

end Transfer

section Quotient

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {N : V → ℝ}

theorem quotNormOn_le (hN : IsNormFun N) (Y Z : Submodule ℝ V) {x : Y ⧸ Z.comap Y.subtype}
    (y : Y) (hy : Submodule.Quotient.mk y = x) : quotNormOn N Y Z x ≤ N y := by
  unfold quotNormOn
  exact ciInf_le (f := fun y : {y : Y // Submodule.Quotient.mk y = x} => N (y.1 : V))
    ⟨0, by rintro _ ⟨z, rfl⟩; exact hN.nonneg _⟩ ⟨y, hy⟩

theorem le_quotNormOn (Y Z : Submodule ℝ V) {x : Y ⧸ Z.comap Y.subtype} {C : ℝ}
    (h : ∀ y : Y, Submodule.Quotient.mk y = x → C ≤ N y) : C ≤ quotNormOn N Y Z x := by
  have : Nonempty {y : Y // Submodule.Quotient.mk y = x} := by
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨⟨y, hy⟩⟩
  exact le_ciInf fun y => h y.1 y.2

theorem isNormFun_quotNormOn [FiniteDimensional ℝ V] (hN : IsNormFun N) (Y Z : Submodule ℝ V) :
    IsNormFun (quotNormOn N Y Z) where
  nonneg x := le_quotNormOn Y Z fun y _ => hN.nonneg _
  add_le x₁ x₂ := by
    have key : ∀ y₁ y₂ : Y, Submodule.Quotient.mk y₁ = x₁ → Submodule.Quotient.mk y₂ = x₂ →
        quotNormOn N Y Z (x₁ + x₂) ≤ N y₁ + N y₂ := by
      intro y₁ y₂ h₁ h₂
      have h := quotNormOn_le hN Y Z (y₁ + y₂) (by rw [Submodule.Quotient.mk_add, h₁, h₂])
      have h' := hN.add_le (y₁ : V) y₂
      rw [Submodule.coe_add] at h
      linarith
    have h1 : ∀ y₁ : Y, Submodule.Quotient.mk y₁ = x₁ →
        quotNormOn N Y Z (x₁ + x₂) - N y₁ ≤ quotNormOn N Y Z x₂ := fun y₁ h₁ =>
      le_quotNormOn Y Z fun y₂ h₂ => by linarith [key y₁ y₂ h₁ h₂]
    have h2 : quotNormOn N Y Z (x₁ + x₂) - quotNormOn N Y Z x₂ ≤ quotNormOn N Y Z x₁ :=
      le_quotNormOn Y Z fun y₁ h₁ => by linarith [h1 y₁ h₁]
    linarith
  smul c x := by
    have key : ∀ (c : ℝ) (x : Y ⧸ Z.comap Y.subtype),
        quotNormOn N Y Z (c • x) ≤ |c| * quotNormOn N Y Z x := by
      intro c x
      rcases eq_or_ne c 0 with hc | hc
      · subst hc
        have h := quotNormOn_le hN Y Z (x := (0 : ℝ) • x) (0 : Y)
          (by rw [Submodule.Quotient.mk_zero, zero_smul])
        rw [Submodule.coe_zero, normFun_zero hN] at h
        simpa using h
      · have hpos : 0 < |c| := abs_pos.2 hc
        rw [← div_le_iff₀' hpos]
        refine le_quotNormOn Y Z fun y hy => ?_
        have h := quotNormOn_le hN Y Z (c • y) (by rw [Submodule.Quotient.mk_smul, hy])
        rw [Submodule.coe_smul, hN.smul] at h
        rw [div_le_iff₀' hpos]
        exact h
    refine le_antisymm (key c x) ?_
    rcases eq_or_ne c 0 with hc | hc
    · subst hc
      simp only [abs_zero, zero_mul]
      exact le_quotNormOn Y Z fun y _ => hN.nonneg _
    · have h := key c⁻¹ (c • x)
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul, abs_inv] at h
      have hpos : 0 < |c| := abs_pos.2 hc
      calc |c| * quotNormOn N Y Z x ≤ |c| * (|c|⁻¹ * quotNormOn N Y Z (c • x)) :=
            mul_le_mul_of_nonneg_left h hpos.le
        _ = quotNormOn N Y Z (c • x) := by rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  eq_zero x hx := by
    let _ := normFunNormedAddCommGroup hN
    let _ : NormedSpace ℝ (NormFunSpace N) :=
      { (inferInstance : Module ℝ (NormFunSpace N)) with
        norm_smul_le := fun c x => by rw [Real.norm_eq_abs]; exact (hN.smul c x).le }
    obtain ⟨y₀, hy₀⟩ := Submodule.Quotient.mk_surjective _ x
    have hseq : ∀ k : ℕ, ∃ y : Y, Submodule.Quotient.mk y = x ∧ N y < 1 / ((k : ℝ) + 1) := by
      intro k
      have hlt : quotNormOn N Y Z x < 1 / ((k : ℝ) + 1) := by rw [hx]; positivity
      have : Nonempty {y : Y // Submodule.Quotient.mk y = x} := ⟨⟨y₀, hy₀⟩⟩
      obtain ⟨⟨y, hy⟩, h⟩ := exists_lt_of_ciInf_lt hlt
      exact ⟨y, hy, h⟩
    choose ys hys hNs using hseq
    let W : Submodule ℝ (NormFunSpace N) := Z
    have hW : IsClosed (W : Set (NormFunSpace N)) := Submodule.isClosed_of_finiteDimensional W
    have hz : ∀ k, (show NormFunSpace N from ((ys k : Y) : V) - (y₀ : V)) ∈ W := by
      intro k
      have h : Submodule.Quotient.mk (ys k) = (Submodule.Quotient.mk y₀ :
          Y ⧸ Z.comap Y.subtype) := (hys k).trans hy₀.symm
      rw [Submodule.Quotient.eq, Submodule.mem_comap] at h
      change _ ∈ Z
      simpa using h
    have hlim : Tendsto (fun k => (show NormFunSpace N from ((ys k : Y) : V))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k => (hNs k).le) ?_
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim2 : Tendsto (fun k => (show NormFunSpace N from ((ys k : Y) : V) - (y₀ : V)))
        atTop (𝓝 (0 - (show NormFunSpace N from (y₀ : V)))) :=
      hlim.sub tendsto_const_nhds
    have hmem := hW.mem_of_tendsto hlim2 (Eventually.of_forall hz)
    have hy₀Z : (y₀ : V) ∈ Z := by
      have h' := W.neg_mem hmem
      rw [zero_sub, neg_neg] at h'
      exact h'
    rw [← hy₀, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    exact hy₀Z

end Quotient

end B0206.Mixed
