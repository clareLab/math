module

public import B0188.LinearAlgebra.TensorHomotopy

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

structure Grading (k : Type u) [Field k] (V : Type w) [AddCommGroup V] [Module k V]
    (n : ℕ) where
  proj : Fin n → Module.End k V
  sum : ∀ x, ∑ i, proj i x = x
  orthogonal : ∀ i j, i ≠ j → ∀ x, proj i (proj j x) = 0

namespace Grading

variable (P : Grading k V n) (Q : Grading k W n)

def component (s : ι → Fin n) : Module.End k TV :=
  PiTensorProduct.map fun i => P.proj (s i)

def projection (ι : Type v) [Fintype ι] [DecidableEq ι] (m : ℕ) : Module.End k
    (PiTensorProduct k (fun _ : ι => V)) :=
  ∑ s : ι → Fin n, if ∑ i, (s i).val = m then P.component s else 0

theorem sum_component (x : TV) : ∑ s : ι → Fin n, P.component s x = x := by
  let f := PiTensorProduct.mapMultilinear k (fun _ : ι => V) (fun _ : ι => V)
  have he : (fun _ : ι => ∑ j, P.proj j) = fun _ => (LinearMap.id : V →ₗ[k] V) := by
    funext i
    apply LinearMap.ext
    intro y
    rw [LinearMap.sum_apply, P.sum]
    rfl
  have hh := f.map_sum (α := fun _ => Fin n) (fun _ => P.proj)
  rw [he] at hh
  change PiTensorProduct.map (fun _ : ι => (LinearMap.id : V →ₗ[k] V)) =
    ∑ s : ι → Fin n, P.component s at hh
  rw [PiTensorProduct.map_id] at hh
  rw [← LinearMap.sum_apply, ← hh, id_apply]

omit [Fintype ι] [DecidableEq ι] in
theorem component_ne (s t : ι → Fin n) (h : s ≠ t) (x : TV) :
    P.component s (P.component t x) = 0 := by
  have hz : P.component s ∘ₗ P.component t = 0 := by
    unfold component
    rw [← PiTensorProduct.map_comp]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact (PiTensorProduct.mapMultilinear k (fun _ : ι => V) (fun _ : ι => V)).map_coord_zero
      (m := fun j => P.proj (s j) ∘ₗ P.proj (t j)) i
      (LinearMap.ext fun y => P.orthogonal _ _ hi y)
  exact LinearMap.congr_fun hz x

theorem component_projection (m : ℕ) (s : ι → Fin n) (x : TV) :
    P.component s (P.projection ι m x) =
      if ∑ i, (s i).val = m then P.component s x else 0 := by
  have he : P.component s (P.component s x) = P.component s x := by
    have hh := congrArg (P.component s) (P.sum_component x)
    rw [map_sum, Finset.sum_eq_single s] at hh
    · exact hh
    · exact fun t _ h => P.component_ne s t (Ne.symm h) x
    · simp
  rw [projection, LinearMap.sum_apply, map_sum, Finset.sum_eq_single s]
  · split <;> simp [he]
  · intro t _ ht
    split <;> simp [P.component_ne s t (Ne.symm ht) x]
  · simp

theorem components_ext {x y : TV} (h : ∀ s, P.component s x = P.component s y) : x = y := by
  simpa only [P.sum_component] using Finset.sum_congr (s₁ := Finset.univ) rfl (fun s _ => h s)

theorem projection_idem (m : ℕ) (x : TV) :
    P.projection ι m (P.projection ι m x) = P.projection ι m x := by
  apply P.components_ext
  intro s
  rw [P.component_projection, P.component_projection]
  split <;> rfl

theorem projection_zero (m : ℕ) (hm : Fintype.card ι * (n - 1) < m) (x : TV) :
    P.projection ι m x = 0 := by
  apply P.components_ext
  intro s
  have h : ∑ i, (s i).val ≤ Fintype.card ι * (n - 1) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (f := fun i => (s i).val)
      (g := fun _ => n - 1) (fun i _ => by have := (s i).isLt; omega)
  rw [P.component_projection, ite_eq_right (h.trans_lt hm).ne, map_zero]

theorem projection_comm (F : TV →ₗ[k] TW) (a m : ℕ)
    (hf : ∀ (s t : ι → Fin n), (∑ i, (t i).val) ≠ (∑ i, (s i).val) + a →
      ∀ x, Q.component s (F (P.component t x)) = 0) (x : TV) :
    Q.projection ι m (F x) = F (P.projection ι (m + a) x) := by
  apply Q.components_ext
  intro s
  rw [Q.component_projection, projection, LinearMap.sum_apply, map_sum, map_sum]
  conv_lhs => arg 2; rw [← P.sum_component x, map_sum, map_sum]
  split
  · next he =>
    refine Finset.sum_congr rfl fun t _ => ?_
    split
    · rfl
    · next hn =>
      rw [hf s t (by rwa [he]), LinearMap.zero_apply, map_zero, map_zero]
  · next he =>
    symm
    refine Finset.sum_eq_zero fun t _ => ?_
    split
    · next ht =>
      exact hf s t (by rw [ht]; exact fun h => he (Nat.add_right_cancel h).symm) x
    · simp

end Grading

end B0188
