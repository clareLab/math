module

public import B0188.LinearAlgebra.TensorDifferential

@[expose] public section

noncomputable section

namespace B0188

open Function LinearMap
open scoped TensorProduct

universe u v w z

variable {k : Type u} [Field k] {ι : Type v} [Fintype ι] [DecidableEq ι]
  {V : Type w} [AddCommGroup V] [Module k V]
  {W : Type z} [AddCommGroup W] [Module k W]

local notation "TV" => PiTensorProduct k (fun _ : ι => V)
local notation "TW" => PiTensorProduct k (fun _ : ι => W)

omit [DecidableEq ι] in
theorem sum_comp_tensorMap (f : ι → Module.End k TW) (g : TV →ₗ[k] TW) :
    (∑ i, f i) ∘ₗ g = ∑ i, f i ∘ₗ g := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearMap.sum_apply]

omit [DecidableEq ι] in
theorem tensorMap_comp_sum (f : TV →ₗ[k] TW) (g : ι → Module.End k TV) :
    f ∘ₗ (∑ i, g i) = ∑ i, f ∘ₗ g i := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]

omit [Fintype ι] in
theorem tensorComponent_comp (e : Module.End k W) (f : ι → V →ₗ[k] W) (i : ι) :
    tensorComponent e i ∘ₗ PiTensorProduct.map f =
      PiTensorProduct.map (update f i (e ∘ₗ f i)) := by
  unfold tensorComponent
  rw [← PiTensorProduct.map_comp]
  congr 1
  funext j
  by_cases h : j = i
  · subst j; simp
  rw [update_of_ne h, update_of_ne h]
  rfl

omit [Fintype ι] in
theorem comp_tensorComponent (d : Module.End k V) (f : ι → V →ₗ[k] W) (i : ι) :
    PiTensorProduct.map f ∘ₗ tensorComponent d i =
      PiTensorProduct.map (update f i (f i ∘ₗ d)) := by
  unfold tensorComponent
  rw [← PiTensorProduct.map_comp]
  congr 1
  funext j
  by_cases h : j = i
  · subst j; simp
  rw [update_of_ne h, update_of_ne h]
  rfl

theorem tensorDifferential_comp (d : Module.End k V) (e : Module.End k W)
    (f : ι → V →ₗ[k] W) (hf : ∀ i, e ∘ₗ f i = f i ∘ₗ d) :
    tensorDifferential ι e ∘ₗ PiTensorProduct.map f =
      PiTensorProduct.map f ∘ₗ tensorDifferential ι d := by
  rw [tensorDifferential, tensorDifferential, sum_comp_tensorMap, tensorMap_comp_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [tensorComponent_comp, comp_tensorComponent, hf]

theorem commutatorMap_tensor_update (d : Module.End k V) (e : Module.End k W)
    (f : ι → V →ₗ[k] W) (hf : ∀ i, e ∘ₗ f i = f i ∘ₗ d) (i : ι) (h : V →ₗ[k] W) :
    commutatorMap (tensorDifferential ι d) (tensorDifferential ι e)
      (PiTensorProduct.map (update f i h)) =
        PiTensorProduct.map (update f i (commutatorMap d e h)) := by
  rw [commutatorMap_apply, tensorDifferential, tensorDifferential, sum_comp_tensorMap,
    tensorMap_comp_sum,
    ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [tensorComponent_comp, comp_tensorComponent, update_self, update_idem, update_idem,
      commutatorMap_apply]
    apply sub_eq_iff_eq_add.mpr
    rw [← PiTensorProduct.map_update_add, sub_add_cancel]
  · intro j _ hj
    rw [tensorComponent_comp, comp_tensorComponent, update_of_ne hj, hf, sub_self]
  · simp

theorem commutatorMap_pow_tensor_update (d : Module.End k V) (e : Module.End k W)
    (f : ι → V →ₗ[k] W) (hf : ∀ i, e ∘ₗ f i = f i ∘ₗ d) (i : ι) (h : V →ₗ[k] W) (n : ℕ) :
    (commutatorMap (tensorDifferential ι d) (tensorDifferential ι e) ^ n)
      (PiTensorProduct.map (update f i h)) =
        PiTensorProduct.map (update f i ((commutatorMap d e ^ n) h)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, commutatorMap_tensor_update d e f hf,
      pow_succ', mul_apply_eq_comp]

theorem tensor_homotopy (d : Module.End k V) (e : Module.End k W)
    (f g : ι → V →ₗ[k] W) (hf : ∀ i, e ∘ₗ f i = f i ∘ₗ d)
    (hg : ∀ i, e ∘ₗ g i = g i ∘ₗ d) (n : ℕ)
    (h : ∀ i, f i - g i ∈ range (commutatorMap d e ^ n)) :
    PiTensorProduct.map f - PiTensorProduct.map g ∈
      range (commutatorMap (tensorDifferential ι d) (tensorDifferential ι e) ^ n) := by
  let F (s : Finset ι) (i : ι) := if i ∈ s then f i else g i
  suffices ∀ s, PiTensorProduct.map (F s) - PiTensorProduct.map g ∈
      range (commutatorMap (tensorDifferential ι d) (tensorDifferential ι e) ^ n) by
    simpa only [F, Finset.mem_univ, ite_true] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [F]
  | @insert i s hi ih =>
    have hF (j : ι) : e ∘ₗ F s j = F s j ∘ₗ d := by
      unfold F
      split
      · exact hf j
      · exact hg j
    have hu : F (insert i s) = update (F s) i (f i) := by
      funext j
      by_cases hj : j = i
      · subst j; simp [F]
      simp [F, hj]
    rw [hu, ← sub_add_sub_cancel _ (PiTensorProduct.map (F s)) _]
    refine Submodule.add_mem _ ?_ ih
    obtain ⟨l, hl⟩ := h i
    refine ⟨PiTensorProduct.map (update (F s) i l), ?_⟩
    rw [commutatorMap_pow_tensor_update d e _ hF, hl]
    have heq : update (F s) i (g i) = F s := by
      exact update_eq_self_iff.mpr (by simp [F, hi])
    apply eq_sub_iff_add_eq.mpr
    calc
      _ = PiTensorProduct.map (update (F s) i (f i - g i)) +
          PiTensorProduct.map (update (F s) i (g i)) := by rw [heq]
      _ = _ := by rw [← PiTensorProduct.map_update_add, sub_add_cancel]

end B0188
