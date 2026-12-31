module

public import B0197.Limits.GramForm
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Set TopologicalSpace
open scoped ZeroAtInfty

noncomputable section

section Tensor

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem tensorProduct_add_left (φ ψ : C₀(X, ℝ)) (χ : C₀(Y, ℝ)) :
    tensorProduct (φ + ψ) χ = tensorProduct φ χ + tensorProduct ψ χ :=
  ZeroAtInftyContinuousMap.ext fun _ => add_mul _ _ _

theorem tensorProduct_smul_left (r : ℝ) (φ : C₀(X, ℝ)) (χ : C₀(Y, ℝ)) :
    tensorProduct (r • φ) χ = r • tensorProduct φ χ :=
  ZeroAtInftyContinuousMap.ext fun _ => mul_assoc _ _ _

theorem norm_tensorProduct_le (φ : C₀(X, ℝ)) (ψ : C₀(Y, ℝ)) :
    ‖tensorProduct φ ψ‖ ≤ ‖φ‖ * ‖ψ‖ := by
  refine norm_zeroAtInfty_le (by positivity) fun z => ?_
  rw [tensorProduct_apply, norm_mul]
  exact mul_le_mul (norm_apply_le_zeroAtInfty φ z.1) (norm_apply_le_zeroAtInfty ψ z.2)
    (norm_nonneg _) (norm_nonneg _)

end Tensor

variable {l : ℕ}

structure GramData (l : ℕ) where
  form : StrongDual ℝ C₀(Heis l × Heis l, ℝ)
  symm : ∀ φ ψ : C₀(Heis l, ℝ), form (tensorProduct φ ψ) = form (tensorProduct ψ φ)
  nonneg : ∀ φ : C₀(Heis l, ℝ), 0 ≤ form (tensorProduct φ φ)

def GramSpace (_ : GramData l) : Type := C₀(Heis l, ℝ)

instance (Γ : GramData l) : AddCommGroup (GramSpace Γ) :=
  inferInstanceAs (AddCommGroup C₀(Heis l, ℝ))

instance (Γ : GramData l) : Module ℝ (GramSpace Γ) :=
  inferInstanceAs (Module ℝ C₀(Heis l, ℝ))

def GramSpace.equiv (Γ : GramData l) : GramSpace Γ ≃ₗ[ℝ] C₀(Heis l, ℝ) := LinearEquiv.refl ℝ _

abbrev gramCore (Γ : GramData l) : PreInnerProductSpace.Core ℝ (GramSpace Γ) where
  inner φ ψ := Γ.form (tensorProduct (GramSpace.equiv Γ φ) (GramSpace.equiv Γ ψ))
  conj_inner_symm φ ψ := by
    rw [conj_trivial]
    exact Γ.symm _ _
  re_inner_nonneg φ := by
    rw [RCLike.re_to_real]
    exact Γ.nonneg _
  add_left φ ψ χ := by
    rw [map_add, tensorProduct_add_left, map_add]
  smul_left φ ψ r := by
    rw [map_smul, tensorProduct_smul_left, map_smul, smul_eq_mul, conj_trivial]

instance (Γ : GramData l) : SeminormedAddCommGroup (GramSpace Γ) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := gramCore Γ)

instance (Γ : GramData l) : InnerProductSpace ℝ (GramSpace Γ) :=
  InnerProductSpace.ofCore (gramCore Γ)

theorem inner_gramSpace (Γ : GramData l) (φ ψ : GramSpace Γ) :
    inner ℝ φ ψ = Γ.form (tensorProduct (GramSpace.equiv Γ φ) (GramSpace.equiv Γ ψ)) := rfl

abbrev GramCompletion (Γ : GramData l) : Type := UniformSpace.Completion (GramSpace Γ)

def gramEmbedding (Γ : GramData l) : C₀(Heis l, ℝ) →ₗ[ℝ] GramCompletion Γ :=
  (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ) (E := GramSpace Γ)).toLinearMap.comp
    (GramSpace.equiv Γ).symm.toLinearMap

theorem inner_gramEmbedding (Γ : GramData l) (φ ψ : C₀(Heis l, ℝ)) :
    inner ℝ (gramEmbedding Γ φ) (gramEmbedding Γ ψ) = Γ.form (tensorProduct φ ψ) := by
  show inner ℝ (((GramSpace.equiv Γ).symm φ : GramSpace Γ) : GramCompletion Γ)
    (((GramSpace.equiv Γ).symm ψ : GramSpace Γ) : GramCompletion Γ) = _
  rw [UniformSpace.Completion.inner_coe]
  rfl

theorem norm_gramEmbedding_sq (Γ : GramData l) (φ : C₀(Heis l, ℝ)) :
    ‖gramEmbedding Γ φ‖ ^ 2 = Γ.form (tensorProduct φ φ) := by
  rw [← real_inner_self_eq_norm_sq, inner_gramEmbedding]

theorem norm_gramSpace_le (Γ : GramData l) (φ : C₀(Heis l, ℝ)) :
    ‖(GramSpace.equiv Γ).symm φ‖ ≤ √‖Γ.form‖ * ‖φ‖ := by
  have h1 : ‖(GramSpace.equiv Γ).symm φ‖ ^ 2 ≤ (√‖Γ.form‖ * ‖φ‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_gramSpace, mul_pow,
      Real.sq_sqrt (norm_nonneg Γ.form)]
    simp only [LinearEquiv.apply_symm_apply]
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (Γ.form.le_opNorm _).trans ?_
    rw [sq]
    refine (mul_le_mul_of_nonneg_left (norm_tensorProduct_le _ _) (norm_nonneg _)).trans ?_
    rfl
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1

theorem continuous_gramSpace (Γ : GramData l) :
    Continuous fun φ : C₀(Heis l, ℝ) => (GramSpace.equiv Γ).symm φ :=
  AddMonoidHomClass.continuous_of_bound (GramSpace.equiv Γ).symm (√‖Γ.form‖)
    (norm_gramSpace_le Γ)

instance (Γ : GramData l) [Fact (0 < l)] : SeparableSpace (GramSpace Γ) := by
  have : SecondCountableTopology C₀(Heis l, ℝ) := secondCountableTopology_zeroAtInfty
  exact (GramSpace.equiv Γ).symm.surjective.denseRange.separableSpace (continuous_gramSpace Γ)

theorem exists_countable_hilbertBasis (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] [SeparableSpace F] :
    ∃ (w : Set F) (b : HilbertBasis w ℝ F), w.Countable ∧ ⇑b = ((↑) : w → F) := by
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis ℝ F
  refine ⟨w, b, ?_, hb⟩
  have horth := b.orthonormal
  rw [hb] at horth
  refine Set.PairwiseDisjoint.countable_of_isOpen (s := fun x => Metric.ball x (1 / 2))
    (fun x hx y hy hxy => Metric.ball_disjoint_ball ?_) (fun x _ => Metric.isOpen_ball)
    (fun x _ => ⟨x, Metric.mem_ball_self (by norm_num)⟩)
  have h0 : inner ℝ x y = 0 :=
    horth.2 (i := ⟨x, hx⟩) (j := ⟨y, hy⟩) fun h => hxy (congrArg Subtype.val h)
  have hx1 : ‖x‖ = 1 := horth.1 ⟨x, hx⟩
  have hy1 : ‖y‖ = 1 := horth.1 ⟨y, hy⟩
  have h2 : ‖x - y‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, h0, hx1, hy1]
    norm_num
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (x - y)]

end

end B0197
