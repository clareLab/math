module

public import B0182.Range.Circle
public import B0182.ShiftSystem.Space
public import B0182.Range.Criteria
public import B0057.Construction
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section

namespace B0182

open MeasureTheory Finset B0057 Filter Topology
open scoped BigOperators ENNReal ComplexConjugate

section Density

variable {Z : Type*} [TopologicalSpace Z]

noncomputable def phaseMap (P : C(Z, UnitAddCircle)) : C(Z, ℂ) :=
  ⟨fun x => (AddCircle.toCircle (P x) : ℂ),
    (continuous_subtype_val.comp AddCircle.continuous_toCircle).comp P.continuous⟩

theorem phaseMap_apply (P : C(Z, UnitAddCircle)) (x : Z) :
    phaseMap P x = (AddCircle.toCircle (P x) : ℂ) := rfl

theorem phaseMap_add (P Q : C(Z, UnitAddCircle)) :
    phaseMap (P + Q) = phaseMap P * phaseMap Q := by
  ext x
  simp only [phaseMap_apply, ContinuousMap.add_apply, ContinuousMap.mul_apply, coe_toCircle_add]

theorem phaseMap_zero : phaseMap (0 : C(Z, UnitAddCircle)) = 1 := by
  ext x
  simp only [phaseMap_apply, ContinuousMap.zero_apply, ContinuousMap.one_apply, coe_toCircle_zero]

theorem star_phaseMap (P : C(Z, UnitAddCircle)) : star (phaseMap P) = phaseMap (-P) := by
  ext x
  simp only [phaseMap_apply, ContinuousMap.star_apply, ContinuousMap.neg_apply,
    coe_toCircle_neg, RCLike.star_def]

theorem phaseMap_injective_apply (P : C(Z, UnitAddCircle)) {x y : Z} (h : P x ≠ P y) :
    phaseMap P x ≠ phaseMap P y := by
  intro hxy
  apply h
  exact AddCircle.injective_toCircle one_ne_zero (Subtype.val_injective hxy)

variable (L : AddSubgroup C(Z, UnitAddCircle))

noncomputable def phaseAlgebra : StarSubalgebra ℂ C(Z, ℂ) where
  carrier := Submodule.span ℂ (Set.range fun P : L => phaseMap (P : C(Z, UnitAddCircle)))
  mul_mem' := fun {a b} ha hb => by
    induction ha using Submodule.span_induction with
    | mem x hx =>
      induction hb using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨P, rfl⟩ := hx
        obtain ⟨Q, rfl⟩ := hy
        exact Submodule.subset_span ⟨P + Q, by simp only [AddSubgroup.coe_add, phaseMap_add]⟩
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
      | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
  one_mem' := Submodule.subset_span ⟨0, by simp only [AddSubgroup.coe_zero, phaseMap_zero]⟩
  add_mem' := fun ha hb => Submodule.add_mem _ ha hb
  zero_mem' := Submodule.zero_mem _
  algebraMap_mem' := fun c => by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, by
      simp only [AddSubgroup.coe_zero, phaseMap_zero]⟩)
  star_mem' := fun {a} ha => by
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨P, rfl⟩ := hx
      exact Submodule.subset_span ⟨-P, by simp only [AddSubgroup.coe_neg, star_phaseMap]⟩
    | zero => rw [star_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [star_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [star_smul]; exact Submodule.smul_mem _ _ hx

theorem phaseAlgebra_separatesPoints (hsep : ∀ x y : Z, x ≠ y → ∃ P ∈ L, P x ≠ P y) :
    (phaseAlgebra L).SeparatesPoints := by
  intro x y hxy
  obtain ⟨P, hP, hne⟩ := hsep x y hxy
  exact ⟨phaseMap P, ⟨phaseMap P, Submodule.subset_span ⟨⟨P, hP⟩, rfl⟩, rfl⟩,
    phaseMap_injective_apply P hne⟩

theorem exists_sum_of_mem_phaseAlgebra {b : C(Z, ℂ)} (hb : b ∈ phaseAlgebra L) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (P : Fin n → C(Z, UnitAddCircle)), (∀ i, P i ∈ L) ∧
      ∀ x, b x = ∑ i, c i * (AddCircle.toCircle (P i x) : ℂ) := by
  classical
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hb
  set s := c.support
  refine ⟨s.card, fun i => c (s.equivFin.symm i), fun i => (s.equivFin.symm i : L),
    fun i => (s.equivFin.symm i : L).2, fun x => ?_⟩
  rw [← hc, Finsupp.sum, ContinuousMap.coe_sum, Finset.sum_apply]
  rw [← Finset.sum_coe_sort s]
  refine Fintype.sum_equiv s.equivFin _ _ fun a => ?_
  simp [phaseMap_apply]

variable [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z] [NormalSpace Z]

theorem exists_eLpNorm_sub_sum_lt (μ : Measure Z) [IsProbabilityMeasure μ] [μ.WeaklyRegular]
    (hsep : ∀ x y : Z, x ≠ y → ∃ P ∈ L, P x ≠ P y) {f : Z → ℂ} (hf : MemLp f 2 μ) {ε : ℝ}
    (hε : 0 < ε) : ∃ (n : ℕ) (c : Fin n → ℂ) (P : Fin n → C(Z, UnitAddCircle)),
      (∀ i, P i ∈ L) ∧
        eLpNorm (fun x => f x - ∑ i, c i * (AddCircle.toCircle (P i x) : ℂ)) 2 μ <
          ENNReal.ofReal ε := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hdense := ContinuousMap.toLp_denseRange ℂ μ (p := 2) ℂ (by norm_num)
  obtain ⟨g, hg⟩ := (Metric.denseRange_iff.1 hdense) (hf.toLp f) (ε / 2) (by positivity)
  have hclos := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    (phaseAlgebra L) (phaseAlgebra_separatesPoints L hsep)
  have hg' : g ∈ (phaseAlgebra L).topologicalClosure := by rw [hclos]; trivial
  obtain ⟨b, hb, hgb⟩ := Metric.mem_closure_iff.1 hg' (ε / 2) (by positivity)
  obtain ⟨n, c, P, hP, hbsum⟩ := exists_sum_of_mem_phaseAlgebra L hb
  refine ⟨n, c, P, hP, ?_⟩
  have e1 : eLpNorm (fun x => f x - g x) 2 μ < ENNReal.ofReal (ε / 2) := by
    have hd : dist (hf.toLp f) (ContinuousMap.toLp 2 μ ℂ g) < ε / 2 := by
      exact hg
    rw [Lp.dist_def] at hd
    have hae : (fun x => f x - g x) =ᵐ[μ]
        ⇑(hf.toLp f) - ⇑(ContinuousMap.toLp 2 μ ℂ g) := by
      filter_upwards [hf.coeFn_toLp, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ g]
        with x h1 h2
      simp only [Pi.sub_apply, h1, h2]
    rw [eLpNorm_congr_ae hae]
    exact (ENNReal.lt_ofReal_iff_toReal_lt ((Lp.memLp _).sub (Lp.memLp _)).eLpNorm_ne_top).2 hd
  have e2 : eLpNorm (fun x => g x - b x) 2 μ ≤ ENNReal.ofReal (ε / 2) := by
    refine (eLpNorm_le_of_ae_bound (C := dist g b)
      (g.continuous.aestronglyMeasurable.sub b.continuous.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)).trans ?_
    · rw [Pi.sub_apply, ← dist_eq_norm]
      exact ContinuousMap.dist_apply_le_dist x
    · rw [measure_univ, ENNReal.one_rpow, one_mul]
      exact ENNReal.ofReal_le_ofReal hgb.le
  have e3 : (fun x => f x - ∑ i, c i * (AddCircle.toCircle (P i x) : ℂ)) =
      (fun x => f x - g x) + fun x => g x - b x := by
    funext x
    simp only [Pi.add_apply, ← hbsum x]
    ring
  rw [e3]
  calc eLpNorm ((fun x => f x - g x) + fun x => g x - b x) 2 μ
      ≤ eLpNorm (fun x => f x - g x) 2 μ + eLpNorm (fun x => g x - b x) 2 μ :=
        eLpNorm_add_le (by norm_num)
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add_of_lt_of_le
        (lt_of_le_of_lt e2 ENNReal.ofReal_lt_top).ne e1 e2
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end Density

section Shift

attribute [local instance] shiftAction

variable {p q a b k : ℕ} [hp : Fact p.Prime] [NeZero q] [TopologicalSpace (ResidueTriple p)]
  [DiscreteTopology (ResidueTriple p)] [MeasurableSpace (ResidueTriple p)]
  [BorelSpace (ResidueTriple p)] [SecondCountableTopology (ResidueTriple p)]
  (A : AdmissibleFamily p q a b k)

def polynomialMaps (k : ℕ) :
    AddSubgroup C((ℕ →₀ ZMod q) → ResidueTriple p, UnitAddCircle) where
  carrier := {P | ∀ V ∈ subshift A.family, ∀ γ : Fin (k + 1) → (ℕ →₀ ZMod q),
    ∑ S : Finset (Fin (k + 1)), ((-1 : ℤ) ^ (k + 1 - S.card)) • P ((∑ i ∈ S, γ i) +ᵥ V) = 0}
  add_mem' := fun {P Q} hP hQ V hV γ => by
    simp only [Set.mem_ofPred_eq, ContinuousMap.add_apply, smul_add, sum_add_distrib] at *
    rw [hP V hV γ, hQ V hV γ, add_zero]
  zero_mem' := fun V hV γ => by simp
  neg_mem' := fun {P} hP V hV γ => by
    simp only [Set.mem_ofPred_eq, ContinuousMap.neg_apply, smul_neg, sum_neg_distrib] at *
    rw [hP V hV γ, neg_zero]

omit [NeZero q] [MeasurableSpace (ResidueTriple p)] [BorelSpace (ResidueTriple p)]
  [SecondCountableTopology (ResidueTriple p)] in
theorem mem_polynomialMaps_of (g : ResidueTriple p → UnitAddCircle)
    (hg : ∀ n (W : (Fin n → ZMod q) → ResidueTriple p), W ∈ A.family.carrier n →
      Statements.IsNonclassicalPoly k fun x => g (W x)) (δ : ℕ →₀ ZMod q) :
    (⟨fun V => g (V δ), continuous_of_discreteTopology.comp (continuous_apply δ)⟩ :
      C((ℕ →₀ ZMod q) → ResidueTriple p, UnitAddCircle)) ∈ polynomialMaps A k := by
  intro V hV γ
  obtain ⟨N₁, h₁⟩ := exists_mem_supportedBelow_finset univ γ
  obtain ⟨N₂, h₂⟩ := exists_mem_supportedBelow δ
  set N := max N₁ N₂
  have hγ : ∀ i, γ i ∈ supportedBelow q N := fun i =>
    supportedBelow_mono (le_max_left _ _) (h₁ i (mem_univ _))
  have hδ : δ ∈ supportedBelow q N := supportedBelow_mono (le_max_right _ _) h₂
  have h := hg N _ (hV N) (fun i => coordinateProjection q N (γ i)) (coordinateProjection q N δ)
  unfold Statements.cubeDiff at h
  refine Eq.trans (Finset.sum_congr rfl fun S _ => ?_) h
  have hmem : δ + ∑ i ∈ S, γ i ∈ supportedBelow q N :=
    AddSubgroup.add_mem _ hδ (AddSubgroup.sum_mem _ fun i _ => hγ i)
  show _ • g (V (δ + ∑ i ∈ S, γ i)) = _ • g (V (coordinateEmbedding q N
    (coordinateProjection q N δ + ∑ i ∈ S, coordinateProjection q N (γ i))))
  rw [← map_sum, ← map_add, coordinateEmbedding_projection hmem]

omit [NeZero q] [MeasurableSpace (ResidueTriple p)] [BorelSpace (ResidueTriple p)]
  [SecondCountableTopology (ResidueTriple p)] in
theorem polynomialMaps_separates (x y : (ℕ →₀ ZMod q) → ResidueTriple p) (hxy : x ≠ y) :
    ∃ P ∈ polynomialMaps A k, P x ≠ P y := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨δ, hδ⟩ := Function.ne_iff.1 hxy
  by_cases e1 : (x δ).1 = (y δ).1
  · by_cases e2 : (x δ).2.1 = (y δ).2.1
    · have e3 : (x δ).2.2 ≠ (y δ).2.2 := fun e3 => hδ (Prod.ext e1 (Prod.ext e2 e3))
      exact ⟨_, mem_polynomialMaps_of A (fun v => toCircle (p ^ 2) v.2.2)
        (fun n W hW => (A.isNonclassicalPoly n W hW).2.2) δ,
        fun h => e3 (toCircle_injective h)⟩
    · exact ⟨_, mem_polynomialMaps_of A (fun v => toCircle p v.2.1)
        (fun n W hW => (A.isNonclassicalPoly n W hW).2.1) δ,
        fun h => e2 (toCircle_injective h)⟩
  · exact ⟨_, mem_polynomialMaps_of A (fun v => toCircle (p ^ 2) v.1)
      (fun n W hW => (A.isNonclassicalPoly n W hW).1) δ, fun h => e1 (toCircle_injective h)⟩

theorem isAbramov_of_ae_mem_subshift (μ : Measure ((ℕ →₀ ZMod q) → ResidueTriple p))
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ V ∂μ, V ∈ subshift A.family) :
    Statements.IsAbramov (ℕ →₀ ZMod q) μ k := by
  intro f hf ε hε
  obtain ⟨n, c, P, hP, h⟩ := exists_eLpNorm_sub_sum_lt (polynomialMaps A k) μ
    (polynomialMaps_separates A) hf hε
  refine ⟨n, c, fun i => P i, fun i => ⟨(P i).continuous.measurable, fun γ => ?_⟩, h⟩
  filter_upwards [hμ] with V hV
  exact hP i V hV γ

end Shift

end B0182
