module

public import B0197.Measure.Representation
public import B0197.Measure.Separable
public import B0197.Heis.Haar
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Set
open scoped ZeroAtInfty

noncomputable section

section Tensor

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def tensorProduct (φ : C₀(X, ℝ)) (ψ : C₀(Y, ℝ)) : C₀(X × Y, ℝ) where
  toFun z := φ z.1 * ψ z.2
  continuous_toFun := (φ.continuous.comp continuous_fst).mul (ψ.continuous.comp continuous_snd)
  zero_at_infty' := by
    rw [← Filter.coprod_cocompact]
    show Tendsto _ (comap Prod.fst (cocompact X) ⊔ comap Prod.snd (cocompact Y)) _
    refine Tendsto.sup ?_ ?_
    · have h1 : Tendsto (fun z : X × Y => φ z.1) (comap Prod.fst (cocompact X)) (𝓝 0) :=
        φ.zero_at_infty'.comp tendsto_comap
      exact h1.zero_mul_isBoundedUnder_le
        (isBoundedUnder_of ⟨‖ψ‖, fun z => norm_apply_le_zeroAtInfty ψ z.2⟩)
    · have h1 : Tendsto (fun z : X × Y => ψ z.2) (comap Prod.snd (cocompact Y)) (𝓝 0) :=
        ψ.zero_at_infty'.comp tendsto_comap
      exact isBoundedUnder_le_mul_tendsto_zero
        (isBoundedUnder_of ⟨‖φ‖, fun z => norm_apply_le_zeroAtInfty φ z.1⟩) h1

theorem tensorProduct_apply (φ : C₀(X, ℝ)) (ψ : C₀(Y, ℝ)) (z : X × Y) :
    tensorProduct φ ψ z = φ z.1 * ψ z.2 := rfl

end Tensor

variable {l : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

def weightedIntegral (B : Set (Heis l)) (h : Heis l → E) (φ : Heis l → ℝ) : E :=
  ∫ g in B, φ g • h g

def gramValue (B : Set (Heis l)) (h : Heis l → E) (Φ : Heis l × Heis l → ℝ) : ℝ :=
  ∫ z, Φ z * inner ℝ (h z.1) (h z.2) ∂((volume.restrict B).prod (volume.restrict B))

omit [CompleteSpace E] in
theorem integrable_smul_of_bound {B : Set (Heis l)} (hB : volume B ≠ ⊤) {h : Heis l → E}
    (hh : StronglyMeasurable h) {M : ℝ} (hM : ∀ g, ‖h g‖ ≤ M) {φ : Heis l → ℝ}
    (hφ : StronglyMeasurable φ) {A : ℝ} (hA : ∀ g, |φ g| ≤ A) :
    Integrable (fun g => φ g • h g) (volume.restrict B) := by
  have := isFiniteMeasure_restrict.2 hB
  refine memLp_one_iff_integrable.1 (MemLp.of_bound (hφ.smul hh).aestronglyMeasurable (A * M)
    (Eventually.of_forall fun g => ?_))
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (hA g) (hM g) (norm_nonneg _) ((abs_nonneg _).trans (hA g))

omit [CompleteSpace E] in
theorem integrable_gram {B : Set (Heis l)} (hB : volume B ≠ ⊤) {h : Heis l → E}
    (hh : StronglyMeasurable h) {M : ℝ} (hM : ∀ g, ‖h g‖ ≤ M) {Φ : Heis l × Heis l → ℝ}
    (hΦ : StronglyMeasurable Φ) {A : ℝ} (hA : ∀ z, |Φ z| ≤ A) :
    Integrable (fun z => Φ z * inner ℝ (h z.1) (h z.2))
      ((volume.restrict B).prod (volume.restrict B)) := by
  have := isFiniteMeasure_restrict.2 hB
  have hm : StronglyMeasurable fun z : Heis l × Heis l => inner ℝ (h z.1) (h z.2) :=
    (hh.comp_measurable measurable_fst).inner (hh.comp_measurable measurable_snd)
  refine memLp_one_iff_integrable.1 (MemLp.of_bound (hΦ.mul hm).aestronglyMeasurable (A * M ^ 2)
    (Eventually.of_forall fun z => ?_))
  rw [Real.norm_eq_abs, abs_mul]
  have h1 : |inner ℝ (h z.1) (h z.2)| ≤ M ^ 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [sq]
    exact mul_le_mul (hM _) (hM _) (norm_nonneg _) ((norm_nonneg _).trans (hM z.1))
  exact mul_le_mul (hA z) h1 (abs_nonneg _) ((abs_nonneg _).trans (hA z))

omit [CompleteSpace E] in
theorem norm_weightedIntegral_le {B : Set (Heis l)} {h : Heis l → E} {M : ℝ}
    (hM : ∀ g, ‖h g‖ ≤ M) {φ : Heis l → ℝ} (hφ : Integrable φ (volume.restrict B)) :
    ‖weightedIntegral B h φ‖ ≤ M * ∫ g in B, |φ g| := by
  unfold weightedIntegral
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun g => norm_nonneg _)
    (hφ.abs.const_mul M) (Eventually.of_forall fun g => ?_)
  show ‖φ g • h g‖ ≤ M * |φ g|
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM g) (abs_nonneg _)

theorem abs_apply_le_norm_zeroAtInfty {X : Type*} [TopologicalSpace X] (φ : C₀(X, ℝ)) (x : X) :
    |φ x| ≤ ‖φ‖ :=
  (Real.norm_eq_abs _).symm.trans_le (norm_apply_le_zeroAtInfty φ x)

theorem gramValue_tensorProduct [Fact (0 < l)] {B : Set (Heis l)} (hB : volume B ≠ ⊤)
    {h : Heis l → E}
    (hh : StronglyMeasurable h) {M : ℝ} (hM : ∀ g, ‖h g‖ ≤ M) (φ ψ : C₀(Heis l, ℝ)) :
    gramValue B h (tensorProduct φ ψ) =
      inner ℝ (weightedIntegral B h φ) (weightedIntegral B h ψ) := by
  have := isFiniteMeasure_restrict.2 hB
  have hφi : Integrable (fun g => φ g • h g) (volume.restrict B) :=
    integrable_smul_of_bound hB hh hM φ.continuous.stronglyMeasurable
    (abs_apply_le_norm_zeroAtInfty φ)
  have hψi : Integrable (fun g => ψ g • h g) (volume.restrict B) :=
    integrable_smul_of_bound hB hh hM ψ.continuous.stronglyMeasurable
    (abs_apply_le_norm_zeroAtInfty ψ)
  have hint : Integrable (fun z => tensorProduct φ ψ z * inner ℝ (h z.1) (h z.2))
      ((volume.restrict B).prod (volume.restrict B)) :=
    integrable_gram hB hh hM (tensorProduct φ ψ).continuous.stronglyMeasurable
    (A := ‖φ‖ * ‖ψ‖) (fun z => by
      show |φ z.1 * ψ z.2| ≤ _
      rw [abs_mul]
      exact mul_le_mul (abs_apply_le_norm_zeroAtInfty φ z.1)
        (abs_apply_le_norm_zeroAtInfty ψ z.2) (abs_nonneg _) (norm_nonneg _))
  unfold gramValue weightedIntegral
  rw [integral_prod _ hint, real_inner_comm, ← integral_inner hφi]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  show ∫ g', tensorProduct φ ψ (g, g') * inner ℝ (h g) (h g') ∂(volume.restrict B) =
    inner ℝ (∫ g in B, ψ g • h g) (φ g • h g)
  rw [real_inner_comm, ← integral_inner hψi]
  refine integral_congr_ae (Eventually.of_forall fun g' => ?_)
  show φ g * ψ g' * inner ℝ (h g) (h g') = inner ℝ (φ g • h g) (ψ g' • h g')
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

theorem exists_gram_limit [Fact (0 < l)] {B : Set (Heis l)} (hB : volume B ≠ ⊤)
    (h : ℕ → Heis l → E) (hh : ∀ n, StronglyMeasurable (h n)) {M : ℝ}
    (hM : ∀ n g, ‖h n g‖ ≤ M) :
    ∃ (ν : ℕ → ℕ) (Γ : StrongDual ℝ C₀(Heis l × Heis l, ℝ)), StrictMono ν ∧
      (∀ φ ψ : C₀(Heis l, ℝ), Γ (tensorProduct φ ψ) = Γ (tensorProduct ψ φ)) ∧
      (∀ φ : C₀(Heis l, ℝ), 0 ≤ Γ (tensorProduct φ φ)) ∧
      (∀ φ ψ : C₀(Heis l, ℝ), |Γ (tensorProduct φ ψ)| ≤
        M ^ 2 * ((∫ g in B, |φ g|) * ∫ g in B, |ψ g|)) ∧
      ∀ φ : C₀(Heis l, ℝ), Tendsto (fun n => ‖weightedIntegral B (h (ν n)) φ‖ ^ 2) atTop
        (𝓝 (Γ (tensorProduct φ φ))) := by
  have := isFiniteMeasure_restrict.2 hB
  set μ := (volume.restrict B).prod (volume.restrict B)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 1)
  have hint : ∀ n (Φ : C₀(Heis l × Heis l, ℝ)),
      Integrable (fun z => Φ z * inner ℝ (h n z.1) (h n z.2)) μ := fun n Φ =>
    integrable_gram hB (hh n) (hM n) Φ.continuous.stronglyMeasurable
      (abs_apply_le_norm_zeroAtInfty Φ)
  have hbound : ∀ n (Φ : C₀(Heis l × Heis l, ℝ)),
      |gramValue B (h n) Φ| ≤ M ^ 2 * μ.real univ * ‖Φ‖ := fun n Φ => by
    unfold gramValue
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := ‖Φ‖ * M ^ 2)
      (Eventually.of_forall fun z => ?_)).trans (le_of_eq (by ring))
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |inner ℝ (h n z.1) (h n z.2)| ≤ M ^ 2 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [sq]
      exact mul_le_mul (hM _ _) (hM _ _) (norm_nonneg _) hM0
    exact mul_le_mul (abs_apply_le_norm_zeroAtInfty Φ z) h1 (abs_nonneg _) (norm_nonneg _)
  have hlin : ∀ n, ∃ Γ : StrongDual ℝ C₀(Heis l × Heis l, ℝ),
      ‖Γ‖ ≤ M ^ 2 * μ.real univ ∧ ∀ Φ, Γ Φ = gramValue B (h n) Φ := by
    intro n
    refine ⟨LinearMap.mkContinuous
      { toFun := fun Φ => gramValue B (h n) Φ
        map_add' := fun Φ Ψ => ?_
        map_smul' := fun c Φ => ?_ } (M ^ 2 * μ.real univ) (fun Φ => ?_),
      LinearMap.mkContinuous_norm_le _ (by positivity) _, fun Φ => rfl⟩
    · unfold gramValue
      rw [← integral_add (hint n Φ) (hint n Ψ)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [add_apply, add_mul]
    · unfold gramValue
      rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [smul_apply, smul_eq_mul, mul_assoc]
    · rw [Real.norm_eq_abs]
      exact hbound n Φ
  choose Γn hΓn using hlin
  have : SecondCountableTopology C₀(Heis l × Heis l, ℝ) := secondCountableTopology_zeroAtInfty
  obtain ⟨ν, Γ, hν, -, hlim⟩ := exists_weakStar_subseq (V := C₀(Heis l × Heis l, ℝ))
    (fun n => (hΓn n).1)
  have hval : ∀ n (φ ψ : C₀(Heis l, ℝ)), Γn n (tensorProduct φ ψ) =
      inner ℝ (weightedIntegral B (h n) φ) (weightedIntegral B (h n) ψ) := fun n φ ψ => by
    rw [(hΓn n).2, gramValue_tensorProduct hB (hh n) (hM n)]
  have hL1 : ∀ φ : C₀(Heis l, ℝ), Integrable (fun g => φ g) (volume.restrict B) := fun φ =>
    memLp_one_iff_integrable.1 (MemLp.of_bound φ.continuous.aestronglyMeasurable ‖φ‖
      (Eventually.of_forall fun g => norm_apply_le_zeroAtInfty φ g))
  refine ⟨ν, Γ, hν, fun φ ψ => ?_, fun φ => ?_, fun φ ψ => ?_, fun φ => ?_⟩
  · refine tendsto_nhds_unique (hlim (tensorProduct φ ψ)) ?_
    refine (hlim (tensorProduct ψ φ)).congr fun n => ?_
    rw [hval, hval, real_inner_comm]
  · refine ge_of_tendsto' (hlim (tensorProduct φ φ)) fun n => ?_
    rw [hval]
    exact real_inner_self_nonneg
  · refine le_of_tendsto ((continuous_abs.tendsto _).comp (hlim (tensorProduct φ ψ)))
      (Eventually.of_forall fun n => ?_)
    show |Γn (ν n) (tensorProduct φ ψ)| ≤ _
    rw [hval]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h1 := norm_weightedIntegral_le (B := B) (hM (ν n)) (hL1 φ)
    have h2 := norm_weightedIntegral_le (B := B) (hM (ν n)) (hL1 ψ)
    calc ‖weightedIntegral B (h (ν n)) φ‖ * ‖weightedIntegral B (h (ν n)) ψ‖ ≤
          (M * ∫ g in B, |φ g|) * (M * ∫ g in B, |ψ g|) :=
          mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hM0 (integral_nonneg fun _ => abs_nonneg _))
      _ = M ^ 2 * ((∫ g in B, |φ g|) * ∫ g in B, |ψ g|) := by ring
  · refine (hlim (tensorProduct φ φ)).congr fun n => ?_
    show Γn (ν n) (tensorProduct φ φ) = _
    rw [hval, real_inner_self_eq_norm_sq]

end

end B0197
