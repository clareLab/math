module

public import B0194.Rank.MatrixFraction
public import B0194.Rank.MatrixInversion

@[expose] public noncomputable section

namespace B0194

open Matrix

universe u v w

variable {R : Type u} {D : Type v} {L : Type w} [Ring R] [Ring D] [Ring L]
  {i : R →+* L} {φ : R →+* D} {α β : Type}

namespace HasMatrixFraction

abbrev scalar (x : L) : Mat L 1 1 := Matrix.of fun _ _ => x

theorem entry [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {M : Matrix α β L} (h : HasMatrixFraction i M) (a : α) (b : β) :
    HasMatrixFraction i (scalar (M a b)) := by
  have hh := ((of_map i (single (0 : Fin 1) a 1)).mul h).mul
    (of_map i (single b (0 : Fin 1) 1))
  rw [map_single, map_single, map_one, single_mul_mul_single, one_mul, mul_one] at hh
  have he : single (0 : Fin 1) (0 : Fin 1) (M a b) = scalar (M a b) := by
    ext x y
    simp [Subsingleton.elim x 0, Subsingleton.elim y 0, scalar]
  exact he ▸ hh

theorem sum [Fintype β] [DecidableEq β] {τ : Type*} (s : Finset τ) (f : τ → Matrix α β L)
    (h : ∀ a, HasMatrixFraction i (f a)) : HasMatrixFraction i (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, ← Matrix.map_zero _ (map_zero i)]
    exact of_map i _
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a).add ih

theorem of_entries [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (M : Matrix α β L) (h : ∀ a b, HasMatrixFraction i (scalar (M a b))) :
    HasMatrixFraction i M := by
  rw [matrix_eq_sum_single M]
  refine sum _ _ fun a => sum _ _ fun b => ?_
  have hh := ((of_map i (single a (0 : Fin 1) 1)).mul (h a b)).mul
    (of_map i (single (0 : Fin 1) b 1))
  rw [map_single, map_single, map_one, single_mul_mul_single, one_mul, mul_one] at hh
  exact hh

def subring (i : R →+* L) : Subring L where
  carrier := {x | HasMatrixFraction i (scalar x)}
  zero_mem' := by
    rw [Set.mem_ofPred, ← map_zero i]
    exact of_map i (scalar 0)
  one_mem' := by
    rw [Set.mem_ofPred, ← map_one i]
    exact of_map i (scalar 1)
  add_mem' := fun hx hy => add hx hy
  neg_mem' := fun hx => neg hx
  mul_mem' := by
    intro x y hx hy
    have hh := mul (X := scalar x) (Z := scalar y) (i := i) hx hy
    have he : scalar x * scalar y = scalar (x * y) := by
      ext a b
      simp [scalar, Matrix.mul_apply]
    rw [he] at hh
    exact hh

end HasMatrixFraction

namespace IsMatrixLocalization

open HasMatrixFraction

theorem fraction (h : IsMatrixLocalization.{u,v,w,w} φ i)
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (M : Matrix α β L) :
    HasMatrixFraction i M := by
  let S := subring i
  let j := i.codRestrict S fun x => of_map i (scalar x)
  have hj (n : ℕ) (A : Mat R n n) (ha : IsUnit (A.map φ)) : IsUnit (A.map j) := by
    obtain ⟨V, hv, hv'⟩ := isUnit_iff_exists.mp (h.1 n A ha)
    let W : Mat S n n := fun a b => ⟨V a b, (of_inverse A V hv hv').entry a b⟩
    have hi : Function.Injective (fun X : Mat S n n => X.map S.subtype) :=
      fun _ _ he => Matrix.ext fun a b => Subtype.ext (congrArg (fun X => X a b) he)
    refine isUnit_iff_exists.mpr ⟨W, hi ?_, hi ?_⟩
    · dsimp only
      rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
      exact hv
    · dsimp only
      rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
      exact hv'
  obtain ⟨g, hg, -⟩ := h.2 S j hj
  have he : S.subtype.comp g = RingHom.id L :=
    (h.2 L i h.1).unique (by rw [RingHom.comp_assoc, hg]; rfl) rfl
  apply of_entries
  intro a b
  have hm : (S.subtype.comp g) (M a b) ∈ S := (g (M a b)).property
  rw [he] at hm
  exact hm

end IsMatrixLocalization

end B0194
