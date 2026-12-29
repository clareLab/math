module

public import B0182.Correspondence.OrbitFactor
public import B0182.Correspondence.Inverse

@[expose] public section

namespace B0182

open Finset MeasureTheory Filter Topology Metric
open scoped BigOperators ComplexConjugate ENNReal

attribute [local instance] shiftAction measurableConstVAdd_closedBall

section Polynomial

variable {Γ X Y : Type*} [AddCommGroup Γ] [MeasurableSpace X] [MeasurableSpace Y]
  [AddAction Γ X] [AddAction Γ Y]

theorem isPolynomial_comp_of_factor {ν : Measure Y} {π : Y → X} (hπ : Measurable π)
    (hequiv : ∀ (γ : Γ) y, π (γ +ᵥ y) = γ +ᵥ π y) {k : ℕ} {P : X → UnitAddCircle}
    (hP : Statements.IsPolynomial Γ (Measure.map π ν) k P) :
    Statements.IsPolynomial Γ ν k (P ∘ π) := by
  refine ⟨hP.1.comp hπ, fun γ => ?_⟩
  filter_upwards [ae_of_ae_map hπ.aemeasurable (hP.2 γ)] with y hy
  simpa only [Function.comp_apply, hequiv] using hy

omit [MeasurableSpace Y] [AddAction Γ Y] in
theorem isPolynomial_neg {μ : Measure X} {k : ℕ} {P : X → UnitAddCircle}
    (hP : Statements.IsPolynomial Γ μ k P) :
    Statements.IsPolynomial Γ μ k fun x => -P x := by
  refine ⟨hP.1.neg, fun γ => ?_⟩
  filter_upwards [hP.2 γ] with x hx
  simp only [smul_neg, Finset.sum_neg_distrib, hx, neg_zero]

end Polynomial

theorem coe_toCircle_eq_conj (q : UnitAddCircle) :
    (AddCircle.toCircle q : ℂ) = conj (AddCircle.toCircle (-q) : ℂ) := by
  rw [AddCircle.toCircle_neg, Circle.coe_inv_eq_conj, Complex.conj_conj]

variable {m : ℕ} [NeZero m]

theorem exists_isPolynomial_of_isAbramov {k : ℕ}
    (habr : ∀ μ : Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1),
      Statements.IsSystem (ℕ →₀ ZMod m) μ → Statements.IsErgodicAction (ℕ →₀ ZMod m) μ →
        Statements.IsOfOrderAtMost (ℕ →₀ ZMod m) μ k → Statements.IsAbramov (ℕ →₀ ZMod m) μ k)
    (ν : Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1))
    (hsys : Statements.IsSystem (ℕ →₀ ZMod m) ν)
    (herg : Statements.IsErgodicAction (ℕ →₀ ZMod m) ν)
    (hpos : 0 < Statements.ghkPow (Γ := ℕ →₀ ZMod m) ν (k + 1) evalZero) :
    ∃ P : ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1) → UnitAddCircle,
      Statements.IsPolynomial (ℕ →₀ ZMod m) ν k P ∧
        ∫ ζ, evalZero ζ * conj (AddCircle.toCircle (P ζ) : ℂ) ∂ν ≠ 0 := by
  have := hsys.isProbabilityMeasure
  have := hsys.vaddInvariantMeasure
  let : ∀ n, Fintype (supportedBelow m n) := fun n =>
    @Fintype.ofFinite _ (finite_supportedBelow m n)
  have hE : Monotone (supportedBelow m) := fun _ _ h => supportedBelow_mono h
  have hcover : ∀ γ : ℕ →₀ ZMod m, ∃ n, γ ∈ supportedBelow m n := exists_mem_supportedBelow
  have hf : evalZero ∈ unitBallFunctions ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1) :=
    ⟨measurable_evalZero, norm_evalZero_le⟩
  obtain ⟨u, hu1, hu, hle⟩ :=
    exists_isDualLimit_le_re_integral (μ := ν) (supportedBelow m) hE k hf
  have hu' : u ∈ dualLimitFunctions ν (supportedBelow m) (k + 1) := ⟨hu1, hu⟩
  set π := orbitMap (Γ := ℕ →₀ ZMod m) u with hπdef
  have hπ : Measurable π := measurable_orbitMap hu1.1
  set ν' := Measure.map π ν with hν'
  have : IsProbabilityMeasure ν' :=
    (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).2 inferInstance
  have hinv' : ∀ l : ℕ →₀ ZMod m, Measure.map (l +ᵥ ·) ν' = ν' := fun l => by
    rw [hν', Measure.map_map (measurable_const_vadd l) hπ]
    have e : (fun ζ => l +ᵥ ζ) ∘ π = π ∘ fun y => l +ᵥ y := by
      funext y
      exact (orbitMap_vadd u l y).symm
    rw [e, ← Measure.map_map hπ (measurable_const_vadd l), (measurePreserving_vadd l ν).map_eq]
  have hsys' := isSystem_of_map_eq ν' hinv'
  have herg' := isErgodicAction_of_factor hπ rfl (orbitMap_vadd u) herg
  have habr' := habr ν' hsys' herg' (isOfOrderAtMost_map_orbitMap hE hcover hu')
  by_contra hall
  push Not at hall
  set c := Statements.ghkPow (Γ := ℕ →₀ ZMod m) ν (k + 1) evalZero with hc
  obtain ⟨n, a, P, hP, happ⟩ := habr' evalZero (memLp_of_mem_unitBallFunctions hf) (c / 2)
    (half_pos hpos)
  have hPm : ∀ i, Measurable fun ζ => (AddCircle.toCircle (P i ζ) : ℂ) := fun i =>
    measurable_toCircle_comp (hP i).1
  set S : ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1) → ℂ := fun y =>
    ∑ i, a i * (AddCircle.toCircle (P i (π y)) : ℂ) with hS
  have hSm : Measurable S := Finset.measurable_sum _ fun i _ =>
    measurable_const.mul ((hPm i).comp hπ)
  have hSB : ∀ y, ‖S y‖ ≤ ∑ i, ‖a i‖ := fun y => by
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [norm_mul, Circle.norm_coe, mul_one]
  have hevalπ : ∀ y, evalZero (π y) = u y := fun y => by
    change (orbitMap u y 0 : ℂ) = u y
    rw [coe_orbitMap_apply hu1, zero_vadd]
  have happ' : eLpNorm (fun y => u y - S y) 2 ν < ENNReal.ofReal (c / 2) := by
    have hg : Measurable fun ζ => evalZero ζ - ∑ i, a i * (AddCircle.toCircle (P i ζ) : ℂ) :=
      measurable_evalZero.sub (Finset.measurable_sum _ fun i _ => measurable_const.mul (hPm i))
    rw [hν', eLpNorm_map_measure hg.aestronglyMeasurable hπ.aemeasurable] at happ
    convert happ using 2
    funext y
    simp only [Function.comp_apply, hevalπ, hS]
  have hzero : ∫ y, evalZero y * S y ∂ν = 0 := by
    have hint : ∀ i, Integrable (fun y => evalZero y * (a i *
        (AddCircle.toCircle (P i (π y)) : ℂ))) ν := fun i =>
      integrable_of_bound (measurable_evalZero.mul (measurable_const.mul ((hPm i).comp hπ)))
        (C := ‖a i‖) fun y => by
          rw [norm_mul, norm_mul, Circle.norm_coe, mul_one]
          exact mul_le_of_le_one_left (norm_nonneg _) (norm_evalZero_le y)
    simp only [hS, Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ => hint i]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 := hall (fun y => -P i (π y))
      (isPolynomial_neg (isPolynomial_comp_of_factor hπ (orbitMap_vadd u) (hP i)))
    have e : (fun y => evalZero y * (a i * (AddCircle.toCircle (P i (π y)) : ℂ))) =
        fun y => a i * (evalZero y * conj (AddCircle.toCircle (-P i (π y)) : ℂ)) := by
      funext y
      rw [coe_toCircle_eq_conj (P i (π y))]
      ring
    rw [e, integral_const_mul, h0, mul_zero]
  have hbound : ‖∫ y, evalZero y * (u y - S y) ∂ν‖ ≤ 1 * (c / 2) :=
    norm_integral_mul_le_of_eLpNorm_lt zero_le_one norm_evalZero_le (hu1.1.sub hSm)
      (B := 1 + ∑ i, ‖a i‖) (fun y => (norm_sub_le _ _).trans (add_le_add (hu1.2 y) (hSB y)))
      happ'
  have e : ∫ y, evalZero y * u y ∂ν = ∫ y, evalZero y * (u y - S y) ∂ν := by
    have hi1 : Integrable (fun y => evalZero y * (u y - S y)) ν :=
      integrable_of_bound (measurable_evalZero.mul (hu1.1.sub hSm)) (C := 1 + ∑ i, ‖a i‖)
        fun y => by
          rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (norm_evalZero_le y)).trans
            ((norm_sub_le _ _).trans (add_le_add (hu1.2 y) (hSB y)))
    have hi2 : Integrable (fun y => evalZero y * S y) ν :=
      integrable_of_bound (measurable_evalZero.mul hSm) (C := ∑ i, ‖a i‖) fun y => by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (norm_evalZero_le y)).trans (hSB y)
    have h3 := integral_add hi1 hi2
    rw [hzero, add_zero] at h3
    rw [← h3]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    ring
  have h1 : c ≤ ‖∫ y, evalZero y * u y ∂ν‖ := hle.trans (Complex.re_le_norm _)
  rw [e] at h1
  linarith

theorem strongInverse_of_isAbramov {k : ℕ} {ι : Type} (G : ι → Type) [∀ i, AddCommGroup (G i)]
    [∀ i, Fintype (G i)] (hG : ∀ i (g : G i), m • g = 0)
    (habr : ∀ μ : Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1),
      Statements.IsSystem (ℕ →₀ ZMod m) μ → Statements.IsErgodicAction (ℕ →₀ ZMod m) μ →
        Statements.IsOfOrderAtMost (ℕ →₀ ZMod m) μ k → Statements.IsAbramov (ℕ →₀ ZMod m) μ k) :
    Statements.StrongInverse m k G :=
  strongInverse_of_inverse G hG fun ν hsys herg hpos =>
    exists_isPolynomial_of_isAbramov habr ν hsys herg hpos

end B0182
