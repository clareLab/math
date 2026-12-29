module

public import B0188.LinearAlgebra.TensorGrading

@[expose] public section

noncomputable section

namespace B0188

open LinearMap

universe u v w z

variable {k : Type u} [Field k] {ι : Type v} [Fintype ι] [DecidableEq ι]
  {V : Type w} [AddCommGroup V] [Module k V]
  {W : Type z} [AddCommGroup W] [Module k W] {n : ℕ}

local notation "TV" => PiTensorProduct k (fun _ : ι => V)
local notation "TW" => PiTensorProduct k (fun _ : ι => W)

namespace Grading

variable (P : Grading k V n) (Q : Grading k W n)

omit [Fintype ι] [DecidableEq ι] in
theorem component_map_zero (f : ι → V →ₗ[k] W) (s t : ι → Fin n)
    (j : ι) (h : ∀ x, Q.proj (s j) (f j (P.proj (t j) x)) = 0) (x : TV) :
    Q.component s (PiTensorProduct.map f (P.component t x)) = 0 := by
  have hz : Q.component s ∘ₗ PiTensorProduct.map f ∘ₗ P.component t = 0 := by
    unfold component
    rw [← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp]
    exact (PiTensorProduct.mapMultilinear k (fun _ : ι => V) (fun _ : ι => W)).map_coord_zero
      (m := fun i => Q.proj (s i) ∘ₗ f i ∘ₗ P.proj (t i)) j (LinearMap.ext h)
  exact LinearMap.congr_fun hz x

theorem projection_map (f : ι → V →ₗ[k] W)
    (hf : ∀ i j x, Q.proj j (f i x) = f i (P.proj j x)) (m : ℕ) (x : TV) :
    Q.projection ι m (PiTensorProduct.map f x) =
      PiTensorProduct.map f (P.projection ι m x) := by
  refine P.projection_comm Q _ 0 m ?_ x
  intro s t h
  have hn : s ≠ t := by rintro rfl; exact h rfl
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  refine P.component_map_zero Q f s t i (fun y => ?_)
  rw [hf, P.orthogonal _ _ hi, map_zero]

theorem projection_reindex (e : Equiv.Perm ι) (m : ℕ) (x : TV) :
    P.projection ι m (PiTensorProduct.reindex k (fun _ : ι => V) e x) =
      PiTensorProduct.reindex k (fun _ : ι => V) e (P.projection ι m x) := by
  let L := (PiTensorProduct.reindex k (fun _ : ι => V) e).toLinearMap
  refine P.projection_comm P L 0 m ?_ x
  intro s t h y
  let r := fun j => t (e.symm j)
  have he : L (P.component t y) = P.component r (L y) :=
    (PiTensorProduct.map_reindex (fun i => P.proj (t i)) e y).symm
  have hn : s ≠ r := by
    rintro rfl
    apply h
    exact Fintype.sum_equiv e _ _ fun i => by simp [r]
  rw [he, P.component_ne s r hn]

theorem projection_differential (d : Module.End k V)
    (hd : ∀ i j : Fin n, j.val ≠ i.val + 1 → ∀ x, P.proj i (d (P.proj j x)) = 0)
    (m : ℕ) (x : TV) :
    P.projection ι m (tensorDifferential ι d x) =
      tensorDifferential ι d (P.projection ι (m + 1) x) := by
  refine P.projection_comm P _ 1 m ?_ x
  intro s t h y
  rw [tensorDifferential, LinearMap.sum_apply, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  let f := Function.update (fun _ : ι => (1 : Module.End k V)) j d
  by_cases hj : (t j).val = (s j).val + 1
  · have hh : ∃ i, i ≠ j ∧ s i ≠ t i := by
      by_contra! hne
      apply h
      have he : ∀ i, (t i).val = (s i).val + if i = j then 1 else 0 := by
        intro i
        by_cases hi : i = j
        · subst i; simp [hj]
        · simp [hi, hne i hi]
      simp only [he, Finset.sum_add_distrib]
      simp
    obtain ⟨i, hi, hst⟩ := hh
    exact P.component_map_zero P f s t i (fun z => by
      rw [show f i = 1 from Function.update_of_ne hi _ _, one_apply_eq_self,
        P.orthogonal _ _ hst]) y
  exact P.component_map_zero P f s t j (fun z => by
    rw [show f j = d from Function.update_self ..]
    exact hd _ _ hj z) y

theorem projection_pow (d : Module.End k V)
    (hd : ∀ i j : Fin n, j.val ≠ i.val + 1 → ∀ x, P.proj i (d (P.proj j x)) = 0)
    (a m : ℕ) (x : TV) :
    P.projection ι m ((tensorDifferential ι d ^ a) x) =
      (tensorDifferential ι d ^ a) (P.projection ι (m + a) x) := by
  induction a generalizing m with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', mul_apply_eq_comp, P.projection_differential d hd, ih, mul_apply_eq_comp,
      show m + 1 + a = m + (a + 1) by omega]

end Grading

end B0188
