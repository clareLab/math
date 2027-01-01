module

public import B0177.Rank.Minimal
public import B0177.Rank.Field
public import B0177.Realization.TriangularBlock
public import Mathlib.RingTheory.Congruence.Basic

@[expose] public noncomputable section

namespace B0177

open Matrix

universe u v

variable {R : Type u} [Ring R]

namespace SylvesterRank

variable (r : SylvesterRank R)

theorem rankOn_add_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (P Q : Matrix ι κ R) : r.rankOn (P + Q) ≤ r.rankOn P + r.rankOn Q := by
  have e : P + Q = fromCols (1 : Matrix ι ι R) 1 * fromBlocks P 0 0 Q *
      fromRows (1 : Matrix κ κ R) 1 := by
    rw [← fromRows_fromCols_eq_fromBlocks, fromCols_mul_fromRows, Matrix.one_mul,
      Matrix.one_mul, Matrix.add_mul, fromCols_mul_fromRows, fromCols_mul_fromRows]
    simp
  rw [e, ← r.rankOn_fromBlocks_zero]
  exact (r.rankOn_mul_le_left _ _).trans (r.rankOn_mul_le_right _ _)

theorem rank_add_le {m n : ℕ} (P Q : RM R m n) : r.rank (P + Q) ≤ r.rank P + r.rank Q := by
  rw [← r.rankOn_fin, ← r.rankOn_fin, ← r.rankOn_fin]
  exact r.rankOn_add_le P Q

theorem rank_neg {m n : ℕ} (P : RM R m n) : r.rank (-P) = r.rank P := by
  have h₁ : -P = (-1 : RM R m m) * P := by rw [Matrix.neg_mul, Matrix.one_mul]
  have h₂ : P = (-1 : RM R m m) * -P := by rw [Matrix.neg_mul, Matrix.one_mul, neg_neg]
  refine le_antisymm ?_ ?_
  · rw [h₁]
    exact r.rank_mul_le_right _ _
  · conv_lhs => rw [h₂]
    exact r.rank_mul_le_right _ _

theorem rank_le_rank_add_rank_sub {m n : ℕ} (P Q : RM R m n) :
    r.rank P ≤ r.rank Q + r.rank (P - Q) := by
  have h := r.rank_add_le Q (P - Q)
  rwa [add_sub_cancel] at h

theorem rank_eq_of_rank_sub_eq_zero {m n : ℕ} {P Q : RM R m n} (h : r.rank (P - Q) = 0) :
    r.rank P = r.rank Q := by
  have h₁ := r.rank_le_rank_add_rank_sub P Q
  have h₂ := r.rank_le_rank_add_rank_sub Q P
  rw [← neg_sub, r.rank_neg, h] at h₂
  rw [h] at h₁
  linarith

theorem rank_single_le {m n : ℕ} (i : Fin m) (j : Fin n) (d : R) :
    r.rank (single i j d) ≤ r.rankOf d := by
  have h : single i j d = single i (0 : Fin 1) (1 : R) * (Matrix.of fun _ _ => d : RM R 1 1) *
      single (0 : Fin 1) j (1 : R) := by
    rw [single_mul_mul_single]
    simp
  rw [h]
  exact (r.rank_mul_le_left _ _).trans (r.rank_mul_le_right _ _)

theorem rankOf_le_rank {m n : ℕ} (P : RM R m n) (i : Fin m) (j : Fin n) :
    r.rankOf (P i j) ≤ r.rank P := by
  have h : (Matrix.of fun _ _ => P i j : RM R 1 1) = single (0 : Fin 1) i (1 : R) * P *
      single j (0 : Fin 1) (1 : R) := by
    rw [single_mul_mul_single]
    ext a b
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
    simp
  rw [SylvesterRank.rankOf, h]
  exact (r.rank_mul_le_left _ _).trans (r.rank_mul_le_right _ _)

theorem rank_eq_zero_of_rankOf {m n : ℕ} (P : RM R m n) (h : ∀ i j, r.rankOf (P i j) = 0) :
    r.rank P = 0 := by
  refine le_antisymm ?_ (r.rank_nonneg _)
  have hsum : ∀ (s : Finset (Fin m × Fin n)),
      r.rank (∑ p ∈ s, single p.1 p.2 (P p.1 p.2)) ≤ 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, r.rank_zero]
    | insert p s hp ih =>
      rw [Finset.sum_insert hp]
      refine (r.rank_add_le _ _).trans ?_
      have := (r.rank_single_le p.1 p.2 (P p.1 p.2)).trans_eq (h p.1 p.2)
      linarith
  have e : P = ∑ p : Fin m × Fin n, single p.1 p.2 (P p.1 p.2) := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
    exact matrix_eq_sum_single P
  rw [e]
  exact hsum _

theorem rankOf_add_le (a b : R) : r.rankOf (a + b) ≤ r.rankOf a + r.rankOf b := by
  have h : (Matrix.of fun _ _ => a + b : RM R 1 1) =
      (Matrix.of fun _ _ => a) + (Matrix.of fun _ _ => b) := by
    ext
    simp
  rw [SylvesterRank.rankOf, h]
  exact r.rank_add_le _ _

theorem rankOf_neg (a : R) : r.rankOf (-a) = r.rankOf a := by
  have h : (Matrix.of fun _ _ => -a : RM R 1 1) = -(Matrix.of fun _ _ => a) := by
    ext
    simp
  rw [SylvesterRank.rankOf, h, r.rank_neg]
  rfl

theorem rankOf_zero : r.rankOf (0 : R) = 0 := by
  have h : (Matrix.of fun _ _ => (0 : R) : RM R 1 1) = 0 := by
    ext
    simp
  rw [SylvesterRank.rankOf, h, r.rank_zero]

theorem rankOf_mul_le_right (a b : R) : r.rankOf (a * b) ≤ r.rankOf b := by
  have h : (Matrix.of fun _ _ => a * b : RM R 1 1) =
      (Matrix.of fun _ _ => a) * (Matrix.of fun _ _ => b) := by
    ext
    simp [Matrix.mul_apply]
  rw [SylvesterRank.rankOf, h]
  exact r.rank_mul_le_right _ _

end SylvesterRank

def nullCon (r : SylvesterRank R) : RingCon R where
  r a b := r.rankOf (a - b) = 0
  iseqv := ⟨fun a => by rw [sub_self, r.rankOf_zero], fun {a b} h => by
    rw [← neg_sub, r.rankOf_neg]
    exact h, fun {a b c} h₁ h₂ => le_antisymm (by
      have e : a - c = (a - b) + (b - c) := by abel
      rw [e]
      exact (r.rankOf_add_le _ _).trans (by rw [h₁, h₂, add_zero])) (r.rank_nonneg _)⟩
  add' {a b c d} h₁ h₂ := le_antisymm (by
    have e : a + c - (b + d) = (a - b) + (c - d) := by abel
    rw [e]
    exact (r.rankOf_add_le _ _).trans (by rw [h₁, h₂, add_zero])) (r.rank_nonneg _)
  mul' {a b c d} h₁ h₂ := le_antisymm (by
    have e : a * c - b * d = (a - b) * c + b * (c - d) := by noncomm_ring
    rw [e]
    refine (r.rankOf_add_le _ _).trans ?_
    have := r.rankOf_mul_le (a - b) c
    have := r.rankOf_mul_le_right b (c - d)
    linarith) (r.rank_nonneg _)

variable (r : SylvesterRank R)

abbrev NullQuotient : Type u := (nullCon r).Quotient

def nullLift (x : NullQuotient r) : R := @Quotient.out R (nullCon r).toSetoid x

theorem mk_nullLift (x : NullQuotient r) : (nullCon r).mk' (nullLift r x) = x :=
  @Quotient.out_eq R (nullCon r).toSetoid x

theorem nullLift_mk (a : R) : r.rankOf (nullLift r ((nullCon r).mk' a) - a) = 0 :=
  @Quotient.mk_out R (nullCon r).toSetoid a

theorem rank_map_nullLift {m n : ℕ} (P : RM R m n) :
    r.rank ((P.map (nullCon r).mk').map (nullLift r)) = r.rank P :=
  r.rank_eq_of_rank_sub_eq_zero (r.rank_eq_zero_of_rankOf _ fun i j => nullLift_mk r (P i j))

theorem map_mk_nullLift {m n : ℕ} (X : RM (NullQuotient r) m n) :
    (X.map (nullLift r)).map (nullCon r).mk' = X := by
  ext i j
  exact mk_nullLift r (X i j)

def nullRank : SylvesterRank (NullQuotient r) where
  rank X := r.rank (X.map (nullLift r))
  rank_nonneg X := r.rank_nonneg _
  rank_zero m n := by
    rw [← Matrix.map_zero ((nullCon r).mk') (map_zero _), rank_map_nullLift, r.rank_zero]
  rank_one := by
    rw [← Matrix.map_one ((nullCon r).mk') (map_zero _) (map_one _), rank_map_nullLift,
      r.rank_one]
  rank_mul_le_left A B := by
    rw [← map_mk_nullLift r A, ← map_mk_nullLift r B, ← Matrix.map_mul, rank_map_nullLift,
      rank_map_nullLift]
    exact r.rank_mul_le_left _ _
  rank_mul_le_right A B := by
    rw [← map_mk_nullLift r A, ← map_mk_nullLift r B, ← Matrix.map_mul, rank_map_nullLift,
      rank_map_nullLift]
    exact r.rank_mul_le_right _ _
  rank_directSum A B := by
    rw [← map_mk_nullLift r A, ← map_mk_nullLift r B, ← map_directSum, rank_map_nullLift,
      rank_map_nullLift, rank_map_nullLift]
    exact r.rank_directSum _ _
  le_rank_upperTriangular A C B := by
    rw [← map_mk_nullLift r A, ← map_mk_nullLift r C, ← map_mk_nullLift r B,
      ← map_upperTriangular, rank_map_nullLift, rank_map_nullLift, rank_map_nullLift]
    exact r.le_rank_upperTriangular _ _ _

theorem nullRank_inducedBy : r.InducedBy (nullCon r).mk' (nullRank r) :=
  fun P => rank_map_nullLift r P

theorem nullRank_isFaithful : (nullRank r).IsFaithful := by
  intro m n X hX
  rw [← map_mk_nullLift r X]
  ext i j
  have h := (r.rankOf_le_rank (X.map (nullLift r)) i j).trans_eq hX
  have h' : r.rankOf (nullLift r (X i j) - 0) = 0 := by
    rw [sub_zero]
    exact le_antisymm h (r.rank_nonneg _)
  exact (RingCon.eq _).2 h'

theorem mk_inner_inverse {a b : R} (h : r.rankOf (a * b * a - a) = 0) :
    (nullCon r).mk' a * (nullCon r).mk' b * (nullCon r).mk' a = (nullCon r).mk' a := by
  rw [← map_mul, ← map_mul]
  exact (RingCon.eq _).2 h

end B0177
