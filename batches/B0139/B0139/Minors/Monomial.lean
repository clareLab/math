module

public import B0034.Basic.Monomial
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

namespace B0139

open Finset Matrix

@[ext]
structure MonomialMatrix (n : ℕ) (K : Type*) [Field K] where
  perm : Equiv.Perm (Fin n)
  weight : Fin n → Kˣ

namespace MonomialMatrix

variable {n : ℕ} {K : Type*} [Field K]

theorem perm_inv_apply_self (f : Equiv.Perm (Fin n)) (x : Fin n) : f⁻¹ (f x) = x :=
  f.symm_apply_apply x

theorem perm_apply_inv_self (f : Equiv.Perm (Fin n)) (x : Fin n) : f (f⁻¹ x) = x :=
  f.apply_symm_apply x

instance : Group (MonomialMatrix n K) where
  mul d d' := ⟨d.perm * d'.perm, fun j => d.weight (d'.perm j) * d'.weight j⟩
  mul_assoc a b c := MonomialMatrix.ext (mul_assoc a.perm b.perm c.perm) (funext fun j => by
    show a.weight (b.perm (c.perm j)) * b.weight (c.perm j) * c.weight j =
      a.weight (b.perm (c.perm j)) * (b.weight (c.perm j) * c.weight j)
    exact mul_assoc _ _ _)
  one := ⟨1, 1⟩
  one_mul a := MonomialMatrix.ext (one_mul a.perm) (funext fun j => by
    show 1 * a.weight j = a.weight j
    exact one_mul _)
  mul_one a := MonomialMatrix.ext (mul_one a.perm) (funext fun j => by
    show a.weight j * 1 = a.weight j
    exact mul_one _)
  inv d := ⟨d.perm⁻¹, fun j => (d.weight (d.perm⁻¹ j))⁻¹⟩
  inv_mul_cancel a := MonomialMatrix.ext (inv_mul_cancel a.perm) (funext fun j => by
    show (a.weight (a.perm⁻¹ (a.perm j)))⁻¹ * a.weight j = 1
    rw [perm_inv_apply_self, inv_mul_cancel])

theorem mul_perm (d d' : MonomialMatrix n K) : (d * d').perm = d.perm * d'.perm := rfl

theorem mul_weight (d d' : MonomialMatrix n K) (j : Fin n) :
    (d * d').weight j = d.weight (d'.perm j) * d'.weight j := rfl

theorem one_perm : (1 : MonomialMatrix n K).perm = 1 := rfl

theorem one_weight (j : Fin n) : (1 : MonomialMatrix n K).weight j = 1 := rfl

theorem inv_perm (d : MonomialMatrix n K) : d⁻¹.perm = d.perm⁻¹ := rfl

theorem inv_weight (d : MonomialMatrix n K) (j : Fin n) :
    d⁻¹.weight j = (d.weight (d.perm⁻¹ j))⁻¹ := rfl

def toMatrix (d : MonomialMatrix n K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if i = d.perm j then (d.weight j : K) else 0

theorem toMatrix_apply (d : MonomialMatrix n K) (i j : Fin n) :
    d.toMatrix i j = if i = d.perm j then (d.weight j : K) else 0 := rfl

theorem toMatrix_mul (d d' : MonomialMatrix n K) :
    (d * d').toMatrix = d.toMatrix * d'.toMatrix := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (d'.perm j)]
  · rw [toMatrix_apply, toMatrix_apply, toMatrix_apply, ite_eq_left rfl, mul_perm, mul_weight,
      Equiv.Perm.mul_apply, Units.val_mul]
    by_cases h : i = d.perm (d'.perm j)
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, zero_mul]
  · intro l _ hl
    rw [toMatrix_apply d' l j, ite_eq_right hl, mul_zero]
  · intro h
    exact absurd (mem_univ _) h

theorem toMatrix_one : (1 : MonomialMatrix n K).toMatrix = 1 := by
  ext i j
  rw [toMatrix_apply, one_perm, one_weight, Equiv.Perm.one_apply, Units.val_one, Matrix.one_apply]

def toMatrixHom : MonomialMatrix n K →* Matrix (Fin n) (Fin n) K where
  toFun := toMatrix
  map_one' := toMatrix_one
  map_mul' := toMatrix_mul

theorem toMatrixHom_apply (d : MonomialMatrix n K) : toMatrixHom d = d.toMatrix := rfl

theorem exists_eq_toMatrix {P : Matrix (Fin n) (Fin n) K} (hP : B0034.Statements.IsMonomial P) :
    ∃ d : MonomialMatrix n K, P = d.toMatrix := by
  obtain ⟨σ, w, hw, hPw⟩ := B0034.exists_perm_of_isMonomial hP
  refine ⟨⟨σ.symm, fun j => Units.mk0 (w (σ.symm j)) (hw _)⟩, ?_⟩
  ext i j
  rw [hPw]
  show (if j = σ i then w i else 0) =
    if i = σ.symm j then ((Units.mk0 (w (σ.symm j)) (hw _) : Kˣ) : K) else 0
  by_cases h : i = σ.symm j
  · subst h
    rw [ite_eq_left (σ.apply_symm_apply j).symm, ite_eq_left rfl, Units.val_mk0]
  · rw [ite_eq_right h, ite_eq_right]
    intro h'
    exact h (by rw [h', Equiv.symm_apply_apply])

def weightSubgroup (Λ : Subgroup Kˣ) : Subgroup (MonomialMatrix n K) where
  carrier := {d | ∀ j, d.weight j ∈ Λ}
  mul_mem' := fun {d d'} hd hd' j => by
    show d.weight (d'.perm j) * d'.weight j ∈ Λ
    exact Λ.mul_mem (hd _) (hd' j)
  one_mem' := fun _ => by
    show (1 : Kˣ) ∈ Λ
    exact Λ.one_mem
  inv_mem' := fun {d} hd j => by
    show (d.weight (d.perm⁻¹ j))⁻¹ ∈ Λ
    exact Λ.inv_mem (hd _)

theorem mem_weightSubgroup (Λ : Subgroup Kˣ) (d : MonomialMatrix n K) :
    d ∈ weightSubgroup Λ ↔ ∀ j, d.weight j ∈ Λ := Iff.rfl

theorem card_le_rank_of_isLowerTriangular {N : Matrix (Fin n) (Fin n) K} (S : Finset (Fin n))
    (hdiag : ∀ a ∈ S, N a a ≠ 0) (hlow : ∀ a ∈ S, ∀ b ∈ S, a < b → N a b = 0) :
    S.card ≤ N.rank := by
  classical
  set e := S.orderEmbOfFin rfl
  have hM : (N.submatrix e e).IsLowerTriangular := by
    intro a b hab
    exact hlow _ (S.orderEmbOfFin_mem rfl a) _ (S.orderEmbOfFin_mem rfl b)
      (e.strictMono (OrderDual.toDual_lt_toDual.mp hab))
  have hdet : (N.submatrix e e).det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular _ hM, Finset.prod_ne_zero_iff]
    exact fun a _ => hdiag _ (S.orderEmbOfFin_mem rfl a)
  have h1 := Matrix.rank_of_det_ne_zero hdet
  rw [Fintype.card_fin] at h1
  rw [← h1]
  exact Matrix.rank_submatrix_le N e e

theorem card_moved_le [DecidableEq K] (e : MonomialMatrix n K) :
    (univ.filter fun j => e.perm j ≠ j ∨ e.weight j ≠ 1).card ≤ 2 * (e.toMatrix - 1).rank := by
  classical
  set N := e.toMatrix - 1 with hN
  have hNapp : ∀ a b, N a b =
      (if a = e.perm b then (e.weight b : K) else 0) - if a = b then 1 else 0 := by
    intro a b
    rw [hN, Matrix.sub_apply, toMatrix_apply, Matrix.one_apply]
  have hdiag : ∀ a, (e.perm a ≠ a ∨ e.weight a ≠ 1) → N a a ≠ 0 := by
    intro a ha
    rw [hNapp, ite_eq_left rfl]
    by_cases hp : a = e.perm a
    · rw [ite_eq_left hp, sub_ne_zero]
      rcases ha with ha | ha
      · exact absurd hp.symm ha
      · exact fun h => ha (Units.val_eq_one.mp h)
    · rw [ite_eq_right hp, zero_sub, neg_ne_zero]
      exact one_ne_zero
  set S1 := univ.filter fun j => j < e.perm j ∨ (e.perm j = j ∧ e.weight j ≠ 1)
  set S2 := univ.filter fun j => e.perm j < j ∨ (e.perm j = j ∧ e.weight j ≠ 1)
  have h1 : S1.card ≤ N.rank := by
    refine card_le_rank_of_isLowerTriangular S1 (fun a ha => hdiag a ?_) (fun a _ b hb hab => ?_)
    · rcases (mem_filter.mp ha).2 with h | h
      · exact Or.inl h.ne'
      · exact Or.inr h.2
    · rw [hNapp, ite_eq_right hab.ne, sub_zero, ite_eq_right]
      intro h'
      rcases (mem_filter.mp hb).2 with h | h
      · rw [h'] at hab
        exact lt_asymm h hab
      · rw [h', h.1] at hab
        exact lt_irrefl _ hab
  have h2 : S2.card ≤ N.rank := by
    rw [← Matrix.rank_transpose]
    refine card_le_rank_of_isLowerTriangular S2 (fun a ha => ?_) (fun a ha b _ hab => ?_)
    · rw [Matrix.transpose_apply]
      refine hdiag a ?_
      rcases (mem_filter.mp ha).2 with h | h
      · exact Or.inl h.ne
      · exact Or.inr h.2
    · rw [Matrix.transpose_apply, hNapp, ite_eq_right hab.ne', sub_zero, ite_eq_right]
      intro h'
      rcases (mem_filter.mp ha).2 with h | h
      · rw [← h'] at h
        exact lt_asymm h hab
      · rw [h.1] at h'
        rw [h'] at hab
        exact lt_irrefl _ hab
  have hsub : (univ.filter fun j => e.perm j ≠ j ∨ e.weight j ≠ 1) ⊆ S1 ∪ S2 := by
    intro j hj
    rw [mem_filter] at hj
    rw [mem_union, mem_filter, mem_filter]
    by_cases hp : e.perm j = j
    · rcases hj.2 with h | h
      · exact absurd hp h
      · exact Or.inl ⟨mem_univ _, Or.inr ⟨hp, h⟩⟩
    · rcases lt_or_gt_of_ne hp with h | h
      · exact Or.inr ⟨mem_univ _, Or.inl h⟩
      · exact Or.inl ⟨mem_univ _, Or.inl h⟩
  have h3 := (card_le_card hsub).trans (card_union_le S1 S2)
  omega

theorem card_ne_le [DecidableEq K] (d d' : MonomialMatrix n K) :
    (univ.filter fun j => d.perm j ≠ d'.perm j ∨ d.weight j ≠ d'.weight j).card ≤
      2 * (d.toMatrix - d'.toMatrix).rank := by
  classical
  have hsub : (univ.filter fun j => d.perm j ≠ d'.perm j ∨ d.weight j ≠ d'.weight j) ⊆
      univ.filter fun j => (d'⁻¹ * d).perm j ≠ j ∨ (d'⁻¹ * d).weight j ≠ 1 := by
    intro j hj
    rw [mem_filter] at hj ⊢
    refine ⟨mem_univ _, ?_⟩
    by_cases hp : d.perm j = d'.perm j
    · right
      rcases hj.2 with h | h
      · exact absurd hp h
      · rw [mul_weight, inv_weight, hp, perm_inv_apply_self]
        intro h'
        rw [inv_mul_eq_one] at h'
        exact h h'.symm
    · left
      rw [mul_perm, inv_perm, Equiv.Perm.mul_apply]
      intro h'
      have h2 := congrArg d'.perm h'
      rw [perm_apply_inv_self] at h2
      exact hp h2
  have hrk : ((d'⁻¹ * d).toMatrix - 1).rank ≤ (d.toMatrix - d'.toMatrix).rank := by
    have h : (d'⁻¹ * d).toMatrix - 1 = d'⁻¹.toMatrix * (d.toMatrix - d'.toMatrix) := by
      have h1 : d'⁻¹ * d' = 1 := inv_mul_cancel d'
      rw [Matrix.mul_sub, ← toMatrix_mul, ← toMatrix_mul, h1, toMatrix_one]
    rw [h]
    exact Matrix.rank_mul_le_right _ _
  have h1 := card_le_card hsub
  have h2 := card_moved_le (d'⁻¹ * d)
  omega

theorem card_fixed_add_rank_le [DecidableEq K] (d : MonomialMatrix n K) :
    (univ.filter fun j => d.perm j = j ∧ d.weight j = 1).card + (d.toMatrix - 1).rank ≤ n := by
  classical
  have h := B0034.rank_le_of_zero_cols (d.toMatrix - 1)
    (univ.filter fun j => ¬ (d.perm j = j ∧ d.weight j = 1)) (fun j hj i => by
      have hP : d.perm j = j ∧ d.weight j = 1 := by simpa using hj
      rw [Matrix.sub_apply, toMatrix_apply, Matrix.one_apply, hP.1, hP.2, Units.val_one,
        sub_self])
  have hc := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun j => d.perm j = j ∧ d.weight j = 1)
  rw [card_univ, Fintype.card_fin] at hc
  omega

end MonomialMatrix

end B0139
