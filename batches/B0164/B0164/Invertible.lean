module

public import B0164.Centralizer
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Reindex

@[expose] public section

namespace B0164

open B0099

variable {r q : ℕ} {F : Type*} [Field F]

abbrev JordanPosition (q : ℕ) : Type :=
  {p : Fin q × Fin (2 * q) // p.2.val < 2 * (p.1.val + 1)}

def copyPositionEquiv : JordanBasis r q ≃ Fin r × JordanPosition q where
  toFun x := (x.1.1, ⟨x.1.2, x.2⟩)
  invFun y := ⟨(y.1, y.2.1), y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem isUnit_of_vanishesBelow {X : Matrix (JordanBasis r q) (JordanBasis r q) F}
    (hX : VanishesBelow refinedWeight 0 X) (H : JordanPosition q → Matrix (Fin r) (Fin r) F)
    (hH : ∀ p, IsUnit (H p))
    (h : ∀ x y, refinedWeight x = refinedWeight y → X x y = H ⟨x.1.2, x.2⟩ x.1.1 y.1.1) :
    IsUnit X := by
  have h0 : homogeneousComponent refinedWeight 0 X =
      (Matrix.blockDiagonal H).submatrix copyPositionEquiv copyPositionEquiv := by
    ext x y
    rw [homogeneousComponent_apply, add_zero, Matrix.submatrix_apply, Matrix.blockDiagonal_apply]
    change _ = if (⟨x.1.2, x.2⟩ : JordanPosition q) = ⟨y.1.2, y.2⟩ then
      H ⟨x.1.2, x.2⟩ x.1.1 y.1.1 else 0
    by_cases hW : refinedWeight x = refinedWeight y
    · obtain ⟨-, h2, h3⟩ := weight_eq_of_refinedWeight_eq hW
      have hp : (⟨x.1.2, x.2⟩ : JordanPosition q) = ⟨y.1.2, y.2⟩ :=
        Subtype.ext (Prod.ext (Fin.ext h2) (Fin.ext h3))
      rw [ite_eq_left hW, ite_eq_left hp, h x y hW]
    · have hp : (⟨x.1.2, x.2⟩ : JordanPosition q) ≠ ⟨y.1.2, y.2⟩ := fun hp => by
        have h2 : x.1.2.1.val = y.1.2.1.val :=
          congrArg (fun p : JordanPosition q => p.1.1.val) hp
        have h3 : x.1.2.2.val = y.1.2.2.val :=
          congrArg (fun p : JordanPosition q => p.1.2.val) hp
        refine hW (refinedWeight_eq_of_eq ?_ h2)
        rw [weight_eq, weight_eq, h2, h3]
      rw [ite_eq_right hW, ite_eq_right hp]
  have hunit : IsUnit (Matrix.blockDiagonal H) :=
    (Pi.isUnit_iff.mpr hH).map (Matrix.blockDiagonalRingHom (Fin r) (JordanPosition q) F)
  have hrank := rank_homogeneousComponent_le hX
  rw [h0, Matrix.rank_submatrix, Matrix.rank_of_isUnit _ hunit,
    ← Fintype.card_congr copyPositionEquiv] at hrank
  exact Matrix.mulVec_surjective_iff_isUnit.mp (Matrix.mulVec_surjective_iff_rank_eq_card.mpr
    (le_antisymm (Matrix.rank_le_card_width X) hrank))

def kroneckerIdentity (G : Matrix (Fin r) (Fin r) F) :
    Matrix (JordanBasis r q) (JordanBasis r q) F :=
  Matrix.of fun x y => if x.1.2.1.val = y.1.2.1.val ∧ x.1.2.2.val = y.1.2.2.val then
    G x.1.1 y.1.1 else 0

theorem kroneckerIdentity_apply (G : Matrix (Fin r) (Fin r) F) (x y : JordanBasis r q) :
    kroneckerIdentity G x y = if x.1.2.1.val = y.1.2.1.val ∧ x.1.2.2.val = y.1.2.2.val then
      G x.1.1 y.1.1 else 0 := rfl

theorem kroneckerIdentity_commute (G : Matrix (Fin r) (Fin r) F) :
    jordanMatrix r q F * kroneckerIdentity G = kroneckerIdentity G * jordanMatrix r q F := by
  ext x y
  have hx := x.2
  have hy := y.2
  by_cases ht : 1 ≤ x.1.2.2.val
  · obtain ⟨x', h1, h2, h3⟩ := exists_pred ht
    rw [jordanMatrix_mul_apply_of_pred _ ⟨h1, h2, h3⟩, kroneckerIdentity_apply, h1, h2]
    by_cases hs : y.1.2.2.val + 1 < 2 * (y.1.2.1.val + 1)
    · obtain ⟨y', g1, g2, g3⟩ := exists_succ hs
      rw [mul_jordanMatrix_apply_of_succ _ x ⟨g1, g2, g3⟩, kroneckerIdentity_apply, g1, g2]
      split_ifs <;> first | rfl | omega
    · rw [mul_jordanMatrix_apply_of_last _ x (by omega)]
      exact ite_eq_right fun h => by
        obtain ⟨a, b⟩ := h
        omega
  · rw [jordanMatrix_mul_apply_of_zero _ (by omega)]
    by_cases hs : y.1.2.2.val + 1 < 2 * (y.1.2.1.val + 1)
    · obtain ⟨y', g1, g2, g3⟩ := exists_succ hs
      rw [mul_jordanMatrix_apply_of_succ _ x ⟨g1, g2, g3⟩, kroneckerIdentity_apply]
      exact (ite_eq_right fun h => by
        obtain ⟨-, b⟩ := h
        omega).symm
    · rw [mul_jordanMatrix_apply_of_last _ x (by omega)]

theorem weightPreservingMatrix_add_kroneckerIdentity_apply (G : Matrix (Fin r) (Fin r) F)
    {x y : JordanBasis r q} (h : refinedWeight x = refinedWeight y) :
    (weightPreservingMatrix r q F + kroneckerIdentity G :
      Matrix (JordanBasis r q) (JordanBasis r q) F) x y =
      (if x.1.2.2.val < x.1.2.1.val + 1 then G else G - 1) x.1.1 y.1.1 := by
  obtain ⟨h1, h2, h3⟩ := weight_eq_of_refinedWeight_eq h
  have hw := weight_eq x
  rw [Matrix.add_apply, weightPreservingMatrix_apply, kroneckerIdentity_apply,
    ite_eq_left (And.intro h2 h3)]
  by_cases ht : x.1.2.2.val < x.1.2.1.val + 1
  · rw [ite_eq_left ht]
    have e : (if x.1.1 = y.1.1 ∧ weight x = weight y then
        (if weight x < 0 then (if y.1.2.1.val < x.1.2.1.val then (1 : F) else 0)
          else if x.1.2.1.val ≤ y.1.2.1.val then -1 else 0) else 0) = 0 := by
      split_ifs <;> first | rfl | omega
    rw [e, zero_add]
  · rw [ite_eq_right ht, Matrix.sub_apply, Matrix.one_apply]
    by_cases hc : x.1.1 = y.1.1
    · rw [ite_eq_left (And.intro hc h1), ite_eq_right (show ¬weight x < 0 by omega),
        ite_eq_left (show x.1.2.1.val ≤ y.1.2.1.val by omega), ite_eq_left hc]
      ring
    · rw [ite_eq_right (show ¬(x.1.1 = y.1.1 ∧ weight x = weight y) from fun h => hc h.1),
        ite_eq_right hc]
      ring

theorem negOddBlockProjection_add_kroneckerIdentity_apply (G : Matrix (Fin r) (Fin r) F)
    {x y : JordanBasis r q} (h : refinedWeight x = refinedWeight y) :
    (negOddBlockProjection r q F + kroneckerIdentity G :
      Matrix (JordanBasis r q) (JordanBasis r q) F) x y =
      (if x.1.2.1.val % 2 = 1 then G - 1 else G) x.1.1 y.1.1 := by
  obtain ⟨-, h2, h3⟩ := weight_eq_of_refinedWeight_eq h
  rw [Matrix.add_apply, negOddBlockProjection_apply, kroneckerIdentity_apply,
    ite_eq_left (And.intro h2 h3)]
  by_cases hi : x.1.2.1.val % 2 = 1
  · rw [ite_eq_left hi, Matrix.sub_apply, Matrix.one_apply]
    by_cases hc : x.1.1 = y.1.1
    · rw [ite_eq_left (And.intro hc (And.intro h2 (And.intro h3 hi))), ite_eq_left hc]
      ring
    · rw [ite_eq_right (show ¬(x.1.1 = y.1.1 ∧ x.1.2.1.val = y.1.2.1.val ∧
        x.1.2.2.val = y.1.2.2.val ∧ x.1.2.1.val % 2 = 1) from fun h => hc h.1), ite_eq_right hc]
      ring
  · rw [ite_eq_right hi, ite_eq_right (show ¬(x.1.1 = y.1.1 ∧ x.1.2.1.val = y.1.2.1.val ∧
      x.1.2.2.val = y.1.2.2.val ∧ x.1.2.1.val % 2 = 1) from fun h => hi h.2.2.2), zero_add]

theorem vanishesBelow_weightPreservingMatrix_add (G : Matrix (Fin r) (Fin r) F) :
    VanishesBelow refinedWeight 0 (weightPreservingMatrix r q F + kroneckerIdentity G) := by
  have h := vanishesBelow_weightPreservingMatrix_sub
    (C := -(kroneckerIdentity G : Matrix (JordanBasis r q) (JordanBasis r q) F))
    (by rw [mul_neg, neg_mul, kroneckerIdentity_commute])
  rwa [sub_neg_eq_add] at h

theorem vanishesBelow_negOddBlockProjection_add (G : Matrix (Fin r) (Fin r) F) :
    VanishesBelow refinedWeight 0 (negOddBlockProjection r q F + kroneckerIdentity G) := by
  intro x y hlt
  have hne : ¬(x.1.2.1.val = y.1.2.1.val ∧ x.1.2.2.val = y.1.2.2.val) := fun h => by
    have := refinedWeight_eq_of_eq (by rw [weight_eq, weight_eq, h.1, h.2]) h.1
    omega
  rw [Matrix.add_apply, negOddBlockProjection_apply, kroneckerIdentity_apply,
    ite_eq_right (show ¬(x.1.1 = y.1.1 ∧ x.1.2.1.val = y.1.2.1.val ∧ x.1.2.2.val = y.1.2.2.val ∧
      x.1.2.1.val % 2 = 1) from fun h => hne ⟨h.2.1, h.2.2.1⟩), ite_eq_right hne, add_zero]

theorem isUnit_weightPreservingMatrix_add {G : Matrix (Fin r) (Fin r) F} (hG : IsUnit G)
    (hG1 : IsUnit (G - 1)) : IsUnit (weightPreservingMatrix r q F + kroneckerIdentity G) :=
  isUnit_of_vanishesBelow (vanishesBelow_weightPreservingMatrix_add G)
    (fun p => if p.1.2.val < p.1.1.val + 1 then G else G - 1)
    (fun p => by
      split_ifs
      exacts [hG, hG1])
    fun _ _ h => weightPreservingMatrix_add_kroneckerIdentity_apply G h

theorem isUnit_negOddBlockProjection_add {G : Matrix (Fin r) (Fin r) F} (hG : IsUnit G)
    (hG1 : IsUnit (G - 1)) : IsUnit (negOddBlockProjection r q F + kroneckerIdentity G) :=
  isUnit_of_vanishesBelow (vanishesBelow_negOddBlockProjection_add G)
    (fun p => if p.1.1.val % 2 = 1 then G - 1 else G)
    (fun p => by
      split_ifs
      exacts [hG1, hG])
    fun _ _ h => negOddBlockProjection_add_kroneckerIdentity_apply G h

theorem isUnit_submatrix_equiv {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (e : m ≃ n) {M : Matrix n n F} (hM : IsUnit M) :
    IsUnit (M.submatrix e e) := by
  have h := hM.map (Matrix.reindexAlgEquiv F F e.symm)
  have he : Matrix.reindexAlgEquiv F F e.symm M = M.submatrix e e := by
    rw [Matrix.coe_reindexAlgEquiv]
    rfl
  rwa [he] at h

theorem invertible_centralizer_distance (F : Type*) [Field F] (q r : ℕ) (hq : 1 ≤ q)
    (hr : 1 ≤ r) {G : Matrix (Fin r) (Fin r) F} (hG : IsUnit G) (hG1 : IsUnit (G - 1)) :
    ∃ A B : Matrix (Fin (r * q * (q + 1))) (Fin (r * q * (q + 1))) F,
      minpoly F A = Polynomial.X ^ (2 * q) ∧ IsUnit B ∧ (A * B - B * A).rank = r ∧
      IsLeast {k : ℕ | ∃ B' : Matrix (Fin (r * q * (q + 1))) (Fin (r * q * (q + 1))) F,
        A * B' = B' * A ∧ (B - B').rank = k} (r * q * (q + 1) / 2) ∧
      ∃ B' : Matrix (Fin (r * q * (q + 1))) (Fin (r * q * (q + 1))) F,
        IsUnit B' ∧ A * B' = B' * A ∧ (B - B').rank = r * q * (q + 1) / 2 := by
  let e : JordanBasis r q ≃ Fin (r * q * (q + 1)) := Fintype.equivFinOfCardEq card_jordanBasis
  have key : ∀ (M : Matrix (JordanBasis r q) (JordanBasis r q) F)
      (X : Matrix (Fin (r * q * (q + 1))) (Fin (r * q * (q + 1))) F),
      (M.submatrix e.symm e.symm - X).rank = (M - X.submatrix e e).rank := fun M X => by
    rw [← Matrix.rank_submatrix (_ - X) e e]
    congr 1
    ext i j
    simp
  have hsub : ∀ M : Matrix (JordanBasis r q) (JordanBasis r q) F,
      (M.submatrix e.symm e.symm).submatrix e e = M := fun M => by
    rw [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id]
  have hcomm : ∀ (M : Matrix (JordanBasis r q) (JordanBasis r q) F)
      (X : Matrix (Fin (r * q * (q + 1))) (Fin (r * q * (q + 1))) F),
      M.submatrix e.symm e.symm * X = X * M.submatrix e.symm e.symm →
        M * X.submatrix e e = X.submatrix e e * M := fun M X h => by
    have h2 := congrArg (fun Y => Y.submatrix e e) h
    rw [← Matrix.submatrix_mul_equiv _ _ e e e, ← Matrix.submatrix_mul_equiv _ _ e e e,
      hsub] at h2
    exact h2
  have hs : ∀ X Y : Matrix (JordanBasis r q) (JordanBasis r q) F,
      X.submatrix e.symm e.symm - Y.submatrix e.symm e.symm = (X - Y).submatrix e.symm e.symm :=
    fun X Y => by
      ext i j
      rfl
  have hcard : r * q * (q + 1) / 2 = Fintype.card {x : JordanBasis r q // weight x < 0} := by
    have h := two_mul_card_negativeWeight (r := r) (q := q)
    rw [card_jordanBasis] at h
    omega
  have hΛ := kroneckerIdentity_commute (q := q) G
  have hcomm' : jordanMatrix r q F * (negOddBlockProjection r q F + kroneckerIdentity G) =
      (negOddBlockProjection r q F + kroneckerIdentity G) * jordanMatrix r q F := by
    rw [mul_add, add_mul, negOddBlockProjection_commute, hΛ]
  have hdiff : (weightPreservingMatrix r q F + kroneckerIdentity G) -
      (negOddBlockProjection r q F + kroneckerIdentity G) =
        weightPreservingMatrix r q F - negOddBlockProjection r q F := by abel
  have hrank : ((weightPreservingMatrix r q F + kroneckerIdentity G).submatrix e.symm e.symm -
      (negOddBlockProjection r q F + kroneckerIdentity G).submatrix e.symm e.symm).rank =
        r * q * (q + 1) / 2 := by
    rw [hcard, hs, Matrix.rank_submatrix, hdiff]
    exact rank_weightPreservingMatrix_sub_negOddBlockProjection
  refine ⟨(jordanMatrix r q F).submatrix e.symm e.symm,
    (weightPreservingMatrix r q F + kroneckerIdentity G).submatrix e.symm e.symm, ?_,
    isUnit_submatrix_equiv e.symm (isUnit_weightPreservingMatrix_add hG hG1), ?_,
    ⟨⟨(negOddBlockProjection r q F + kroneckerIdentity G).submatrix e.symm e.symm, ?_, ?_⟩,
      ?_⟩,
    ⟨(negOddBlockProjection r q F + kroneckerIdentity G).submatrix e.symm e.symm,
      isUnit_submatrix_equiv e.symm (isUnit_negOddBlockProjection_add hG hG1), ?_, ?_⟩⟩
  · have h := minpoly.algEquiv_eq (Matrix.reindexAlgEquiv F F e) (jordanMatrix r q F)
    have he : Matrix.reindexAlgEquiv F F e (jordanMatrix r q F) =
        (jordanMatrix r q F).submatrix e.symm e.symm := by
      rw [Matrix.coe_reindexAlgEquiv]
      rfl
    rw [he, minpoly_jordanMatrix hr hq] at h
    exact h
  · have h : jordanMatrix r q F * (weightPreservingMatrix r q F + kroneckerIdentity G) -
        (weightPreservingMatrix r q F + kroneckerIdentity G) * jordanMatrix r q F =
          jordanMatrix r q F * weightPreservingMatrix r q F -
            weightPreservingMatrix r q F * jordanMatrix r q F := by
      rw [mul_add, add_mul, hΛ]
      abel
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hs, Matrix.rank_submatrix, h]
    exact rank_jordanMatrix_commutator hq
  · rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hcomm']
  · exact hrank
  · rintro k ⟨B', hB', rfl⟩
    rw [hcard, key]
    have hC := hcomm _ _ hB'
    rw [show weightPreservingMatrix r q F + kroneckerIdentity G - B'.submatrix e e =
      weightPreservingMatrix r q F - (B'.submatrix e e - kroneckerIdentity G) by abel]
    exact card_negativeWeight_le_rank_sub (by rw [mul_sub, sub_mul, hC, hΛ])
  · rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hcomm']
  · exact hrank

end B0164
