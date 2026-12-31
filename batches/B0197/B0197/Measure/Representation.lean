module

public import B0197.Measure.Variation
public import B0197.Embedding.Dual
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

namespace B0197

open MeasureTheory Filter Topology Set
open scoped NNReal CompactlySupported ZeroAtInfty

noncomputable section

theorem exists_extension_of_le {F E : Type*} [AddCommGroup F] [Module ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ι : F →ₗ[ℝ] E) (u : F →ₗ[ℝ] ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hu : ∀ a, |u a| ≤ c * ‖ι a‖) :
    ∃ g : StrongDual ℝ E, ‖g‖ ≤ c ∧ ∀ a, g (ι a) = u a := by
  have hker : LinearMap.ker ι ≤ LinearMap.ker u := fun a ha => by
    have h := hu a
    rw [LinearMap.mem_ker.1 ha, norm_zero, mul_zero] at h
    exact LinearMap.mem_ker.2 (abs_nonpos_iff.1 h)
  have hinj : Function.Injective ((LinearMap.ker ι).liftQ ι le_rfl) :=
    LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  obtain ⟨g, hg, hga⟩ := exists_extension_of_injective ((LinearMap.ker ι).liftQ ι le_rfl) hinj
    ((LinearMap.ker ι).liftQ u hker) hc (fun q => by
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      simpa only [Submodule.liftQ_apply] using hu a)
  exact ⟨g, hg, fun a => by
    simpa only [Submodule.liftQ_apply] using hga (Submodule.Quotient.mk a)⟩

variable {X : Type*} [TopologicalSpace X] {E : Type*} [NormedAddCommGroup E]

def zeroAtInftyOfCompact (G : C_c(X, E)) : C₀(X, E) :=
  ⟨⟨G, map_continuous G⟩, ZeroAtInftyContinuousMapClass.zero_at_infty G⟩

theorem zeroAtInftyOfCompact_apply (G : C_c(X, E)) (x : X) : zeroAtInftyOfCompact G x = G x :=
  rfl

theorem norm_apply_le_zeroAtInfty (G : C₀(X, E)) (x : X) : ‖G x‖ ≤ ‖G‖ := by
  have h := BoundedContinuousFunction.norm_coe_le_norm G.toBCF x
  rwa [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] at h

omit [TopologicalSpace X] in
theorem integral_norm_le_mul_norm_toLp [MeasurableSpace X] (m : Measure X) [IsFiniteMeasure m]
    {f : X → E} (hf : MemLp f 2 m) :
    ∫ x, ‖f x‖ ∂m ≤ m.real univ ^ (1 / (2 : ℝ)) * ‖hf.toLp f‖ := by
  have hN : MemLp (fun x => ‖f x‖) 2 m := hf.norm
  have h1 := real_inner_le_norm
    (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top m univ) (1 : ℝ)) (hN.toLp _)
  rw [L2.inner_indicatorConstLp_one, Measure.restrict_univ,
    norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul,
    ENNReal.toReal_ofNat] at h1
  have h2 : ∫ x, (hN.toLp fun x => ‖f x‖) x ∂m = ∫ x, ‖f x‖ ∂m :=
    integral_congr_ae hN.coeFn_toLp
  have h3 : ‖hN.toLp fun x => ‖f x‖‖ = ‖hf.toLp f‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm f hf.aestronglyMeasurable]
  rwa [h2, h3] at h1

theorem memLp_compact [MeasurableSpace X] [BorelSpace X] (m : Measure X) [IsFiniteMeasure m]
    (G : C_c(X, E)) : MemLp (G : X → E) 2 m :=
  (map_continuous G).memLp_of_hasCompactSupport G.hasCompactSupport

variable [InnerProductSpace ℝ E]

def compactFunctional (Λ : StrongDual ℝ C₀(X, E)) : C_c(X, E) →ₗ[ℝ] ℝ where
  toFun G := Λ (zeroAtInftyOfCompact G)
  map_add' G H := by
    rw [← map_add]
    rfl
  map_smul' c G := by
    rw [RingHom.id_apply, smul_eq_mul, ← smul_eq_mul, ← map_smul]
    rfl

variable [MeasurableSpace X] [BorelSpace X]

def compactToLp (m : Measure X) [IsFiniteMeasure m] : C_c(X, E) →ₗ[ℝ] Lp E 2 m where
  toFun G := (memLp_compact m G).toLp G
  map_add' G H := by
    rw [← MemLp.toLp_add]
    rfl
  map_smul' c G := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    rfl

theorem compactToLp_apply (m : Measure X) [IsFiniteMeasure m] (G : C_c(X, E)) :
    compactToLp m G = (memLp_compact m G).toLp G := rfl

theorem exists_lp_representation [T2Space X] [LocallyCompactSpace X] [CompleteSpace E]
    (Λ : StrongDual ℝ C₀(X, E)) :
    ∃ ρ : Lp E 2 (variationMeasure Λ), ∀ G : C_c(X, E),
      Λ (zeroAtInftyOfCompact G) = ∫ x, inner ℝ (ρ x) (G x) ∂(variationMeasure Λ) := by
  have hu : ∀ G : C_c(X, E), |compactFunctional Λ G| ≤
      (variationMeasure Λ).real univ ^ (1 / (2 : ℝ)) *
        ‖compactToLp (variationMeasure Λ) G‖ := fun G =>
    (abs_apply_le_integral_norm Λ G.hasCompactSupport).trans
      (integral_norm_le_mul_norm_toLp _ (memLp_compact _ G))
  obtain ⟨g, -, hg⟩ := exists_extension_of_le (compactToLp (variationMeasure Λ))
    (compactFunctional Λ) (Real.rpow_nonneg measureReal_nonneg _) hu
  refine ⟨(InnerProductSpace.toDual ℝ (Lp E 2 (variationMeasure Λ))).symm g, fun G => ?_⟩
  have h1 : Λ (zeroAtInftyOfCompact G) = g (compactToLp (variationMeasure Λ) G) := (hg G).symm
  rw [h1, ← InnerProductSpace.toDual_symm_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_compact (variationMeasure Λ) G).coeFn_toLp] with x hx
  rw [compactToLp_apply, hx]

theorem ae_norm_le_one_of_abs_integral_le [T2Space X] [LocallyCompactSpace X] [NormalSpace X]
    (m : Measure X) [IsFiniteMeasure m] [m.Regular] (ρ : Lp E 2 m)
    (hcs : ∀ G : C_c(X, E), |∫ x, inner ℝ (ρ x) (G x) ∂m| ≤ ∫ x, ‖G x‖ ∂m) :
    ∀ᵐ x ∂m, ‖ρ x‖ ≤ 1 := by
  set c := m.real univ ^ (1 / (2 : ℝ))
  have hc : 0 ≤ c := Real.rpow_nonneg measureReal_nonneg _
  have hρs : StronglyMeasurable fun x => ρ x := Lp.stronglyMeasurable ρ
  have hρn : Measurable fun x => ‖ρ x‖ := hρs.norm.measurable
  set A := {x | 1 < ‖ρ x‖}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hρn
  set φ : X → E := A.indicator fun x => ‖ρ x‖⁻¹ • ρ x
  have hφs : StronglyMeasurable φ :=
    (hρn.inv.stronglyMeasurable.smul hρs).indicator hA
  have hφA : ∀ x ∈ A, φ x = ‖ρ x‖⁻¹ • ρ x := fun x hx => indicator_of_mem hx _
  have hφA' : ∀ x ∉ A, φ x = 0 := fun x hx => indicator_of_notMem hx _
  have hpos : ∀ x ∈ A, 0 < ‖ρ x‖ := fun x hx => one_pos.trans hx
  have hφn : ∀ x, ‖φ x‖ = A.indicator 1 x := fun x => by
    by_cases hx : x ∈ A
    · rw [hφA x hx, indicator_of_mem hx, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (hpos x hx).ne', Pi.one_apply]
    · rw [hφA' x hx, indicator_of_notMem hx, norm_zero]
  have hφi : ∀ x, inner ℝ (ρ x) (φ x) = A.indicator (fun x => ‖ρ x‖) x := fun x => by
    by_cases hx : x ∈ A
    · rw [hφA x hx, indicator_of_mem hx, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [(hpos x hx).ne']
    · rw [hφA' x hx, indicator_of_notMem hx, inner_zero_right]
  have hφ2 : MemLp φ 2 m := MemLp.of_bound hφs.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by
      rw [hφn]
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx, Pi.one_apply]
      · rw [indicator_of_notMem hx]
        exact zero_le_one)
  have hρ1 : Integrable (fun x => ‖ρ x‖) m := ((Lp.memLp ρ).integrable one_le_two).norm
  have key : ∀ ε : ℝ, 0 < ε →
      ∫ x, A.indicator (fun x => ‖ρ x‖) x ∂m ≤ m.real A + (‖ρ‖ + c) * ε := by
    intro ε hε
    obtain ⟨g, hgc, hgε, hgcont, hg2⟩ := hφ2.exists_hasCompactSupport_eLpNorm_sub_le
      ENNReal.ofNat_ne_top (ε := ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε).ne'
    set G : C_c(X, E) := ⟨⟨g, hgcont⟩, hgc⟩
    have hd : ‖hφ2.toLp φ - hg2.toLp g‖ ≤ ε := by
      rw [← MemLp.toLp_sub, Lp.norm_toLp]
      exact ENNReal.toReal_le_of_le_ofReal hε.le hgε
    have hi1 : ∫ x, inner ℝ (ρ x) (φ x) ∂m = inner ℝ ρ (hφ2.toLp φ) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hφ2.coeFn_toLp] with x hx
      rw [hx]
    have hi2 : ∫ x, inner ℝ (ρ x) (g x) ∂m = inner ℝ ρ (hg2.toLp g) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hg2.coeFn_toLp] with x hx
      rw [hx]
    have hb1 : inner ℝ ρ (hφ2.toLp φ) ≤ ∫ x, ‖g x‖ ∂m + ‖ρ‖ * ε := by
      have e : hφ2.toLp φ = hg2.toLp g + (hφ2.toLp φ - hg2.toLp g) := by abel
      rw [e, inner_add_right]
      have h1 : inner ℝ ρ (hg2.toLp g) ≤ ∫ x, ‖g x‖ ∂m := by
        rw [← hi2]
        exact (le_abs_self _).trans (hcs G)
      have h2 := real_inner_le_norm ρ (hφ2.toLp φ - hg2.toLp g)
      have h3 := mul_le_mul_of_nonneg_left hd (norm_nonneg ρ)
      linarith
    have hgi : Integrable g m := hg2.integrable one_le_two
    have hφi' : Integrable φ m := hφ2.integrable one_le_two
    have hb2 : ∫ x, ‖g x‖ ∂m ≤ m.real A + c * ε := by
      have h1 : ∫ x, ‖g x‖ ∂m ≤ ∫ x, ‖φ x‖ ∂m + ∫ x, ‖(g - φ) x‖ ∂m := by
        rw [← integral_add hφi'.norm (hgi.sub hφi').norm]
        refine integral_mono hgi.norm (hφi'.norm.add (hgi.sub hφi').norm) fun x => ?_
        have := norm_add_le (φ x) ((g - φ) x)
        simp only [Pi.sub_apply, add_sub_cancel] at this
        exact this
      have h2 : ∫ x, ‖φ x‖ ∂m = m.real A := by
        rw [integral_congr_ae (Eventually.of_forall hφn), integral_indicator_one hA]
      have h3 : ∫ x, ‖(g - φ) x‖ ∂m ≤ c * ε := by
        refine (integral_norm_le_mul_norm_toLp m (hg2.sub hφ2)).trans ?_
        rw [MemLp.toLp_sub hg2 hφ2, ← norm_neg, neg_sub]
        exact mul_le_mul_of_nonneg_left hd hc
      linarith
    have hi3 : ∫ x, A.indicator (fun x => ‖ρ x‖) x ∂m = ∫ x, inner ℝ (ρ x) (φ x) ∂m :=
      integral_congr_ae (Eventually.of_forall fun x => (hφi x).symm)
    rw [hi3, hi1]
    nlinarith
  have hle : ∫ x, A.indicator (fun x => ‖ρ x‖) x ∂m ≤ m.real A := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h := key (ε / (‖ρ‖ + c + 1)) (by positivity)
    have h2 : (‖ρ‖ + c) * (ε / (‖ρ‖ + c + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg ρ]
    linarith
  set F : X → ℝ := A.indicator fun x => ‖ρ x‖ - 1
  have hF0 : 0 ≤ F := fun x => by
    by_cases hx : x ∈ A
    · simp only [F, indicator_of_mem hx, Pi.zero_apply]
      exact sub_nonneg.2 (le_of_lt hx)
    · simp only [F, indicator_of_notMem hx, Pi.zero_apply, le_refl]
  have hFi : Integrable F m := (hρ1.sub (integrable_const 1)).indicator hA
  have hFint : ∫ x, F x ∂m = 0 := by
    refine le_antisymm ?_ (integral_nonneg hF0)
    have hone : Integrable (A.indicator (1 : X → ℝ)) m := (integrable_const (1 : ℝ)).indicator hA
    have e : ∫ x, F x ∂m = ∫ x, A.indicator (fun x => ‖ρ x‖) x ∂m - m.real A := by
      rw [← integral_indicator_one hA, ← integral_sub (hρ1.indicator hA) hone]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ A
      · simp only [F, indicator_of_mem hx, Pi.one_apply]
      · simp only [F, indicator_of_notMem hx, sub_zero]
    linarith
  have hF := (integral_eq_zero_iff_of_nonneg hF0 hFi).1 hFint
  filter_upwards [hF] with x hx
  by_contra hlt
  have hxA : x ∈ A := lt_of_not_ge hlt
  have : F x = ‖ρ x‖ - 1 := indicator_of_mem hxA _
  rw [hx, Pi.zero_apply] at this
  have h1 : (1 : ℝ) < ‖ρ x‖ := hxA
  linarith

omit [MeasurableSpace X] [BorelSpace X] in
theorem exists_compact_approximation [T2Space X] [LocallyCompactSpace X] (G : C₀(X, E))
    {ε : ℝ} (hε : 0 < ε) : ∃ H : C_c(X, E), ∀ x, ‖G x - H x‖ ≤ ε := by
  have h1 : {y : E | ‖y‖ < ε} ∈ 𝓝 (0 : E) := by
    have := Metric.ball_mem_nhds (0 : E) hε
    simpa [Metric.ball, dist_zero_right] using this
  have h2 := ZeroAtInftyContinuousMapClass.zero_at_infty G h1
  obtain ⟨t, ht, hts⟩ := mem_cocompact.1 h2
  set K := {x | ε ≤ ‖G x‖}
  have hKc : IsClosed K := isClosed_le continuous_const (map_continuous G).norm
  have hKt : K ⊆ t := fun x hx => by
    by_contra hxt
    have := hts hxt
    simp only [mem_preimage, mem_ofPred_eq] at this
    exact absurd hx (not_le.2 this)
  have hK : IsCompact K := ht.of_isClosed_subset hKc hKt
  obtain ⟨χ, hχ1, -, hχc, hχ01⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (disjoint_empty K)
  refine ⟨⟨⟨fun x => χ x • G x, (map_continuous χ).smul (map_continuous G)⟩,
    hχc.smul_right⟩, fun x => ?_⟩
  show ‖G x - χ x • G x‖ ≤ ε
  have e : G x - χ x • G x = (1 - χ x) • G x := by rw [sub_smul, one_smul]
  rw [e, norm_smul, Real.norm_eq_abs]
  by_cases hx : x ∈ K
  · rw [hχ1 hx, Pi.one_apply, sub_self, abs_zero, zero_mul]
    exact hε.le
  · have hlt : ‖G x‖ < ε := lt_of_not_ge hx
    have h01 := hχ01 x
    have habs : |1 - χ x| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [h01.1, h01.2]
    calc |1 - χ x| * ‖G x‖ ≤ 1 * ‖G x‖ := mul_le_mul_of_nonneg_right habs (norm_nonneg _)
      _ ≤ ε := by linarith

theorem eq_integral_of_compact [T2Space X] [LocallyCompactSpace X] [FiniteDimensional ℝ E]
    (Λ : StrongDual ℝ C₀(X, E)) (m : Measure X) [IsFiniteMeasure m] {σ : X → E}
    (hσs : StronglyMeasurable σ) (hσ1 : ∀ x, ‖σ x‖ ≤ 1)
    (hcomp : ∀ H : C_c(X, E), Λ (zeroAtInftyOfCompact H) = ∫ x, inner ℝ (σ x) (H x) ∂m)
    (G : C₀(X, E)) : Λ G = ∫ x, inner ℝ (σ x) (G x) ∂m := by
  have hint : ∀ G : C₀(X, E), Integrable (fun x => inner ℝ (σ x) (G x)) m := fun G => by
    have hm : StronglyMeasurable fun x => inner ℝ (σ x) (G x) :=
      hσs.inner (map_continuous G).stronglyMeasurable
    refine (memLp_one_iff_integrable.1 (MemLp.of_bound hm.aestronglyMeasurable ‖G‖
      (Eventually.of_forall fun x => ?_)))
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖σ x‖ * ‖G x‖ ≤ 1 * ‖G‖ :=
          mul_le_mul (hσ1 x) (norm_apply_le_zeroAtInfty G x) (norm_nonneg _)
            zero_le_one
      _ = ‖G‖ := one_mul _
  refine eq_of_forall_dist_le fun ε hε => ?_
  set δ := ε / (‖Λ‖ + m.real univ + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨H, hH⟩ := exists_compact_approximation G hδ
  have hGH : ‖G - zeroAtInftyOfCompact H‖ ≤ δ := norm_zeroAtInfty_le hδ.le fun x => hH x
  have e1 : |Λ G - Λ (zeroAtInftyOfCompact H)| ≤ ‖Λ‖ * δ := by
    rw [← map_sub, ← Real.norm_eq_abs]
    exact (Λ.le_opNorm _).trans (mul_le_mul_of_nonneg_left hGH (norm_nonneg Λ))
  have e2 : |∫ x, inner ℝ (σ x) (G x) ∂m - ∫ x, inner ℝ (σ x) (H x) ∂m| ≤
      δ * m.real univ := by
    have hintH : Integrable (fun x => inner ℝ (σ x) (H x)) m := hint (zeroAtInftyOfCompact H)
    rw [← integral_sub (hint G) hintH, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun x => ?_)
    rw [← inner_sub_right, Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖σ x‖ * ‖G x - H x‖ ≤ 1 * δ := mul_le_mul (hσ1 x) (hH x) (norm_nonneg _) zero_le_one
      _ = δ := one_mul _
  rw [hcomp H] at e1
  rw [Real.dist_eq]
  have e3 : |Λ G - ∫ x, inner ℝ (σ x) (G x) ∂m| ≤ ‖Λ‖ * δ + δ * m.real univ := by
    have := abs_sub_le (Λ G) (∫ x, inner ℝ (σ x) (H x) ∂m) (∫ x, inner ℝ (σ x) (G x) ∂m)
    rw [abs_sub_comm (∫ x, inner ℝ (σ x) (H x) ∂m)] at this
    linarith
  have e4 : ‖Λ‖ * δ + δ * m.real univ ≤ ε := by
    have h0 : 0 ≤ m.real univ := measureReal_nonneg
    have : ‖Λ‖ * δ + δ * m.real univ = (‖Λ‖ + m.real univ) * δ := by ring
    rw [this, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg Λ]
  linarith

theorem exists_representation [T2Space X] [LocallyCompactSpace X] [NormalSpace X]
    [FiniteDimensional ℝ E] [CompleteSpace E] (Λ : StrongDual ℝ C₀(X, E)) :
    ∃ ρ : X → E, StronglyMeasurable ρ ∧ (∀ x, ‖ρ x‖ ≤ 1) ∧
      ∀ G : C₀(X, E), Λ G = ∫ x, inner ℝ (ρ x) (G x) ∂(variationMeasure Λ) := by
  obtain ⟨ρ, hρ⟩ := exists_lp_representation Λ
  have hae := ae_norm_le_one_of_abs_integral_le (variationMeasure Λ) ρ fun G => by
    rw [← hρ G]
    exact abs_apply_le_integral_norm Λ G.hasCompactSupport
  have hρs : StronglyMeasurable fun x => ρ x := Lp.stronglyMeasurable ρ
  set B := {x | ‖ρ x‖ ≤ 1}
  have hB : MeasurableSet B := measurableSet_le hρs.norm.measurable measurable_const
  set σ : X → E := B.indicator fun x => ρ x
  have hσs : StronglyMeasurable σ := hρs.indicator hB
  have hσ1 : ∀ x, ‖σ x‖ ≤ 1 := fun x => by
    by_cases hx : x ∈ B
    · simp only [σ, indicator_of_mem hx]
      exact hx
    · simp only [σ, indicator_of_notMem hx, norm_zero, zero_le_one]
  have hσρ : σ =ᵐ[variationMeasure Λ] fun x => ρ x := by
    filter_upwards [hae] with x hx
    exact indicator_of_mem hx _
  refine ⟨σ, hσs, hσ1, eq_integral_of_compact Λ (variationMeasure Λ) hσs hσ1 fun H => ?_⟩
  rw [hρ H]
  refine integral_congr_ae ?_
  filter_upwards [hσρ] with x hx
  rw [hx]

end

end B0197
