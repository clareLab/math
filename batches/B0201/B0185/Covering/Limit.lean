module

public import B0185.Covering.Atomic

@[expose] public section

noncomputable section

namespace B0185

open B0184

open Finset Real Classical Filter Topology

open MeasureTheory
open scoped ENNReal NNReal

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

theorem marginalProduct_error {L : Type} [Fintype L] {α : L → ℝ} (hα : IsLaw α)
    (Q : L → LawSpace A B) (z : A × B) {φ : LawSpace A B → ℝ} {M ε : ℝ}
    (hM : 0 ≤ M) (hφ : ∀ u, |φ u| ≤ M)
    (hε : ∑ i, α i * productDistance (Q i).val ≤ ε) :
    |(∑ i, α i * ((Q i).val z * φ (Q i))) -
      ∑ i, α i * (marginalProduct (Q i) z * φ (Q i))| ≤ 2 * M * ε := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((le_trans ?_)
    (mul_le_mul_of_nonneg_left hε (by positivity : 0 ≤ 2 * M)))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sub, ← sub_mul, abs_mul, abs_of_nonneg (hα.1 i), abs_mul]
  have hi : |(Q i).val z - marginalProduct (Q i) z| ≤ 2 * productDistance (Q i).val :=
    abs_sub_le_two_tv _ _ _
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hi (hφ _) (abs_nonneg _)
    (mul_nonneg two_pos.le (productDistance_nonneg _))) (hα.1 i)).trans_eq ?_
  ring

theorem limit_equal {l : Filter ℕ} [l.NeBot] {a b ε : ℕ → ℝ} {x y : ℝ}
    (ha : Tendsto a l (𝓝 x)) (hb : Tendsto b l (𝓝 y)) (he : Tendsto ε l (𝓝 0))
    {C : ℝ} (h : ∀ n, |a n - b n| ≤ C * ε n) : x = y := by
  have ht := le_of_tendsto_of_tendsto (ha.sub hb).abs (he.const_mul C) (Eventually.of_forall h)
  simpa [sub_eq_zero] using ht

theorem atom_limits (m : ℕ → LabelModel A B) :
    ∃ (l : Filter ℕ), l.NeBot ∧ l ≤ atTop ∧ ∃ ν : A × B → Measure (LawPair A B),
      (∀ z, IsFiniteMeasure (ν z)) ∧ ∀ z (f : LawPair A B → ℝ), Continuous f →
        Tendsto (fun n => ∫ x, f x ∂((m n).atoms z)) l (𝓝 (∫ x, f x ∂(ν z))) := by
  obtain ⟨u, hu⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have hc := isCompact_setOfPred_finiteMeasure_le_of_compactSpace (LawPair A B) 1
  have ht : ∀ z, ∃ μ : FiniteMeasure (LawPair A B),
      Tendsto (fun n => (m n).atoms z) (u : Filter ℕ) (𝓝 μ) := by
    intro z
    obtain ⟨μ, -, hμ⟩ := hc.ultrafilter_le_nhds' (u.map fun n => (m n).atoms z)
      (show {n | ((m n).atoms z).mass ≤ 1} ∈ (u : Filter ℕ) from
        Eventually.of_forall fun n => (m n).atoms_mass_le z)
    exact ⟨μ, hμ⟩
  choose μ hμ using ht
  refine ⟨u, inferInstance, hu, fun z => ↑(μ z), fun z => inferInstance, fun z f hf => ?_⟩
  exact ((FiniteMeasure.continuous_integral_continuousMap (⟨f, hf⟩ :
    C(LawPair A B, ℝ))).tendsto (μ z)).comp (hμ z)

theorem simplex_cover_of_zero (hP : IsLaw P) (h : T P = 0) :
    IndependentCoveringOn P (LawSpace A B) (LawSpace A B) := by
  let ε := fun n : ℕ => 1 / ((n : ℝ) + 1)
  choose m hm using fun n => label_approximation hP h (show 0 < ε n by unfold ε; positivity)
  obtain ⟨l, hl, hle, ν, hν, hv⟩ := atom_limits m
  have he : Tendsto ε l (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hle
  let μ := ∑ z, ν z
  have hμ : IsFiniteMeasure μ := by unfold μ; infer_instance
  have ht : ∀ f : LawPair A B → ℝ, Continuous f →
      Tendsto (fun n => ∫ x, f x ∂(m n).total) l (𝓝 (∫ x, f x ∂μ)) := by
    intro f hf
    unfold μ LabelModel.total
    simp only [integral_finite_sum _ hf]
    exact tendsto_finsetSum _ fun z _ => hv z f hf
  have hm1 : ∀ z, ν z Set.univ = ENNReal.ofReal (P z) := by
    intro z
    have hu := hv z (fun _ => 1) continuous_const
    have hmass : (ν z Set.univ).toReal = P z := by
      have hh := limit_equal hu (tendsto_const_nhds (x := P z)) he (C := 1) (fun n => by
        simpa [FiniteMeasure.mass, ← (m n).atoms_mass z] using (hm n).1 z)
      simpa [Measure.real] using hh
    rw [← hmass, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hi : IsProbabilityMeasure μ := by
    constructor
    unfold μ
    rw [sum_apply]
    simp only [hm1, ← ENNReal.ofReal_sum_of_nonneg (fun z _ => hP.1 z), hP.2, ENNReal.ofReal_one]
  refine ⟨ν, marginalProduct, marginalProduct, hi, hm1, ?_, ?_, ?_, ?_, ?_⟩
  · apply independence_of_tests
    intro φ ψ hφ hψ
    have ht1 := ht (fun x => φ x.1) (hφ.comp continuous_fst)
    have ht2 := ht (fun x => ψ x.2) (hψ.comp continuous_snd)
    exact tendsto_nhds_unique (ht (fun x => φ x.1 * ψ x.2) (by fun_prop))
      ((ht1.mul ht2).congr fun n => ((m n).integral_independent hφ hψ).symm)
  · exact fun z => ⟨(continuous_marginalProduct z).measurable,
      (continuous_marginalProduct z).measurable⟩
  · exact Eventually.of_forall fun x => ⟨marginalProduct_isProduct _, marginalProduct_isProduct _⟩
  · intro z
    have hc : Continuous (fun x : LawPair A B => marginalProduct x.1 z) :=
      (continuous_marginalProduct z).comp continuous_fst
    apply calibration_of_tests μ (ν z) measurable_fst
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun x => (marginalProduct_isProduct x.1).1.1 z)
    intro φ hφ
    obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image hφ.abs.continuousOn
    apply limit_equal (hv z (fun x => φ x.1) (by fun_prop))
      (ht (fun x => marginalProduct x.1 z * φ x.1) (hc.mul (hφ.comp continuous_fst))) he
      (C := 2 * |M|)
    intro n
    rw [(m n).atoms_left z hφ, (m n).integral_left
      (φ := fun u => marginalProduct u z * φ u) ((continuous_marginalProduct z).mul hφ)]
    exact marginalProduct_error (m n).left (m n).U z (abs_nonneg _)
      (fun u => le_trans (hM ⟨u, Set.mem_univ _, rfl⟩) (le_abs_self M)) (hm n).2.1
  · intro z
    have hc : Continuous (fun x : LawPair A B => marginalProduct x.2 z) :=
      (continuous_marginalProduct z).comp continuous_snd
    apply calibration_of_tests μ (ν z) measurable_snd
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun x => (marginalProduct_isProduct x.2).1.1 z)
    intro φ hφ
    obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image hφ.abs.continuousOn
    apply limit_equal (hv z (fun x => φ x.2) (by fun_prop))
      (ht (fun x => marginalProduct x.2 z * φ x.2) (hc.mul (hφ.comp continuous_snd))) he
      (C := 2 * |M|)
    intro n
    rw [(m n).atoms_right z hφ, (m n).integral_right
      (ψ := fun u => marginalProduct u z * φ u) ((continuous_marginalProduct z).mul hφ)]
    exact marginalProduct_error (m n).right (m n).V z (abs_nonneg _)
      (fun u => le_trans (hM ⟨u, Set.mem_univ _, rfl⟩) (le_abs_self M)) (hm n).2.2

theorem compact_cover_of_zero (hP : IsLaw P) (h : T P = 0) : CompactIndependentCovering P :=
  ⟨LawSpace A B, LawSpace A B, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, simplex_cover_of_zero hP h⟩

end B0185
