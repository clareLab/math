module

public import B0206.Dual.Transfer
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

namespace B0206.Dual

open B0206 NormedForest Module

noncomputable section

section General

variable {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']

theorem kFun_comp_of_surjective (L : E' →ₗ[ℝ] E) (hL : Function.Surjective L) (A B : E → ℝ)
    (t : ℝ) (x : E') : kFun (A ∘ L) (B ∘ L) t x = kFun A B t (L x) := by
  unfold kFun
  simp only [Function.comp_apply, map_sub]
  exact hL.iInf_comp fun y => A y + t * B (L x - y)

theorem kNorm_comp_of_surjective (L : E' →ₗ[ℝ] E) (hL : Function.Surjective L) (A B : E → ℝ)
    (p : ℝ) (x : E') : kNorm (A ∘ L) (B ∘ L) p x = kNorm A B p (L x) := by
  unfold kNorm
  simp_rw [kFun_comp_of_surjective L hL]

theorem dualOf_comp_of_surjective (L : E' →ₗ[ℝ] E) (hL : Function.Surjective L) (N : E → ℝ)
    (φ : Module.Dual ℝ E) : dualOf (N ∘ L) (φ ∘ₗ L) = dualOf N φ := by
  unfold dualOf
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply, LinearMap.comp_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨L x, hx, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, rfl⟩ := hL z
    exact ⟨x, hz, rfl⟩

end General

theorem finrank_strongDual (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] : finrank ℝ (StrongDual ℝ X) = finrank ℝ X := by
  rw [← LinearEquiv.finrank_eq (LinearMap.toContinuousLinearMap : (X →ₗ[ℝ] ℝ) ≃ₗ[ℝ] X →L[ℝ] ℝ)]
  exact Subspace.dual_finrank_eq

variable (T : NormedForest)

theorem finrank_dualFamily : finrank ℝ T.DualFamily = finrank ℝ T.Family := by
  simp only [Module.finrank_pi_fintype, finrank_strongDual]

theorem finrank_fin_dualFamily (n : ℕ) :
    finrank ℝ (Fin n → T.DualFamily) = finrank ℝ (Fin n → T.Family) := by
  exact (LinearEquiv.piCongrRight fun _ : Fin n =>
    LinearEquiv.ofFinrankEq T.DualFamily T.Family (finrank_dualFamily T)).finrank_eq

theorem pair_add_left (μ ν : T.DualFamily) (f : T.Family) :
    T.pair (μ + ν) f = T.pair μ f + T.pair ν f := by
  simp [NormedForest.pair, Finset.sum_add_distrib]

theorem pair_smul_left (c : ℝ) (μ : T.DualFamily) (f : T.Family) :
    T.pair (c • μ) f = c * T.pair μ f := by
  simp [NormedForest.pair, Finset.mul_sum]

theorem pair_add_right (μ : T.DualFamily) (f g : T.Family) :
    T.pair μ (f + g) = T.pair μ f + T.pair μ g := by
  simp [NormedForest.pair, Finset.sum_add_distrib]

theorem pair_smul_right (c : ℝ) (μ : T.DualFamily) (f : T.Family) :
    T.pair μ (c • f) = c * T.pair μ f := by
  simp [NormedForest.pair, Finset.mul_sum]

def pairForm : T.DualFamily →ₗ[ℝ] T.Family →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ T.pair (pair_add_left T) (pair_smul_left T) (pair_add_right T)
    (pair_smul_right T)

theorem pairForm_apply (μ : T.DualFamily) (f : T.Family) : pairForm T μ f = T.pair μ f := rfl

def tensorForm (n : ℕ) : (Fin n → T.DualFamily) →ₗ[ℝ] (Fin n → T.Family) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun M F => ∑ i, T.pair (M i) (F i))
    (fun M N F => by simp [pair_add_left, Finset.sum_add_distrib])
    (fun c M F => by simp [pair_smul_left, Finset.mul_sum])
    (fun M F G => by simp [pair_add_right, Finset.sum_add_distrib])
    (fun c M F => by simp [pair_smul_right, Finset.mul_sum])

theorem tensorForm_apply (n : ℕ) (M : Fin n → T.DualFamily) (F : Fin n → T.Family) :
    tensorForm T n M F = ∑ i, T.pair (M i) (F i) := rfl

theorem pairForm_injective : Function.Injective (pairForm T) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro μ hμ
  funext v
  ext x
  have := LinearMap.congr_fun hμ (Pi.single v x)
  rw [pairForm_apply, pair_apply_single] at this
  exact this

theorem pairForm_surjective : Function.Surjective (pairForm T) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Subspace.dual_finrank_eq, finrank_dualFamily])).1 (pairForm_injective T)

theorem pairForm_flip_injective : Function.Injective (pairForm T).flip := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  funext v
  obtain ⟨g, -, hg⟩ := exists_dual_vector'' ℝ (f v)
  have := LinearMap.congr_fun hf (Pi.single v g)
  rw [LinearMap.flip_apply, pairForm_apply] at this
  unfold NormedForest.pair at this
  rw [Finset.sum_eq_single v (fun w _ hw => by rw [Pi.single_eq_of_ne hw]; rfl) (by simp),
    Pi.single_eq_same, hg] at this
  exact norm_eq_zero.1 this

theorem pairForm_flip_surjective : Function.Surjective (pairForm T).flip :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Subspace.dual_finrank_eq, finrank_dualFamily])).1 (pairForm_flip_injective T)

theorem tensorForm_injective (n : ℕ) : Function.Injective (tensorForm T n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro M hM
  funext i v
  ext x
  have := LinearMap.congr_fun hM (Pi.single i (Pi.single v x))
  rw [tensorForm_apply] at this
  rw [Finset.sum_eq_single i (fun j _ hj => by
      rw [Pi.single_eq_of_ne hj, ← pairForm_apply, map_zero]) (by simp),
    Pi.single_eq_same, pair_apply_single] at this
  exact this

theorem tensorForm_surjective (n : ℕ) : Function.Surjective (tensorForm T n) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Subspace.dual_finrank_eq, finrank_fin_dualFamily])).1 (tensorForm_injective T n)

theorem tensorForm_flip_injective (n : ℕ) : Function.Injective (tensorForm T n).flip := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro F hF
  funext i v
  obtain ⟨g, -, hg⟩ := exists_dual_vector'' ℝ (F i v)
  have := LinearMap.congr_fun hF (Pi.single i (Pi.single v g))
  rw [LinearMap.flip_apply, tensorForm_apply] at this
  rw [Finset.sum_eq_single i (fun j _ hj => by
      rw [Pi.single_eq_of_ne hj, ← pairForm_apply, map_zero]; rfl) (by simp),
    Pi.single_eq_same] at this
  unfold NormedForest.pair at this
  rw [Finset.sum_eq_single v (fun w _ hw => by rw [Pi.single_eq_of_ne hw]; rfl) (by simp),
    Pi.single_eq_same, hg] at this
  exact norm_eq_zero.1 this

theorem tensorForm_flip_surjective (n : ℕ) : Function.Surjective (tensorForm T n).flip :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Subspace.dual_finrank_eq, finrank_fin_dualFamily])).1 (tensorForm_flip_injective T n)

end

end B0206.Dual
