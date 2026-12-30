module

public import B0190.Pictures.LevelCounts
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0190

noncomputable section

open scoped Classical

variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem card_filter_first (P : X → Prop) :
    (Finset.univ.filter fun p : X × Y => P p.1).card =
      (Finset.univ.filter P).card * Fintype.card Y := by
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.card_filter, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : P x <;> simp [h]

theorem card_product_fraction (P : X → Prop) (n : ℕ)
    (h : (Finset.univ.filter P).card * n = Fintype.card X) :
    (Finset.univ.filter fun p : X × Y => P p.1).card * n = Fintype.card (X × Y) := by
  rw [card_filter_first, mul_right_comm, h, Fintype.card_prod]

variable {I J V : Type*} [Fintype I] [Fintype J] [Fintype V] {N M D : ℕ}
  (A : (I → Fin (M + 1)) → Type*) [∀ l, Fintype (A l)]

abbrev IndexedWords (J V : Type*) (N : ℕ) := (J → Fin N) × V

abbrev IndexedStates (J V : Type*) [Fintype J] [Fintype V] (N D : ℕ) :=
  States (IndexedWords J V N) A D

variable (f g : IndexedWords J V N → I) (s t : IndexedWords J V N → Fin (M + 1))

def exceptionalSet (i j : J) (D : ℕ) : Finset (IndexedStates A J V N D) :=
  (Finset.univ.filter fun p => p.1.1 i = p.1.1 j) ∪
    (Finset.univ.filter fun p => p.2.1.1 (f p.1) = s p.1) ∪
    (Finset.univ.filter fun p => p.2.1.1 (g p.1) = t p.1)

theorem card_exceptionalSet [Nonempty V] [NeZero N]
    (hd : IsCommonMultiple (IndexedWords J V N) A D) {i j : J} (h : i ≠ j) :
    ((exceptionalSet A f g s t i j D).card : ℝ) ≤
      (1 / (N : ℝ) + 2 / (M + 1 : ℝ)) * D := by
  let U := IndexedStates A J V N D
  let R := Finset.univ.filter fun p : U => p.1.1 i = p.1.1 j
  let S := Finset.univ.filter fun p : U => p.2.1.1 (f p.1) = s p.1
  let T := Finset.univ.filter fun p : U => p.2.1.1 (g p.1) = t p.1
  have hr : R.card * N = D := by
    rw [← card_states _ A D hd]
    have hc := card_coordinate_collision (J := Fin N) h
    rw [Fintype.card_fin] at hc
    have hh := card_product_fraction (Y := V) (fun w : J → Fin N => w i = w j) N hc
    have he := card_product_fraction (Y := Copies D (stateDenominator (IndexedWords J V N) A))
      (fun w : IndexedWords J V N => w.1 i = w.1 j) N hh
    convert! he using 3
    ext p
    simp [R]
  have hs : S.card * (M + 1) = D := by
    have hh := card_forbidden_level _ D A hd f s
    rw [Fintype.card_fin] at hh
    convert! hh using 3
    ext p
    simp [S]
  have ht : T.card * (M + 1) = D := by
    have hh := card_forbidden_level _ D A hd g t
    rw [Fintype.card_fin] at hh
    convert! hh using 3
    ext p
    simp [T]
  have hn := NeZero.pos N
  have hr' : (R.card : ℝ) = D / (N : ℝ) := by
    apply (eq_div_iff (by positivity)).mpr
    exact_mod_cast hr
  have hs' : (S.card : ℝ) = D / (M + 1 : ℝ) := by
    apply (eq_div_iff (by positivity)).mpr
    exact_mod_cast hs
  have ht' : (T.card : ℝ) = D / (M + 1 : ℝ) := by
    apply (eq_div_iff (by positivity)).mpr
    exact_mod_cast ht
  calc
    _ ≤ (R.card : ℝ) + S.card + T.card := by
      exact_mod_cast (Finset.card_union_le (R ∪ S) T).trans
        (Nat.add_le_add_right (Finset.card_union_le R S) _)
    _ = _ := by rw [hr', hs', ht']; ring

theorem rank_sub_le_of_columns {k : Type*} [Field k] (B C : Matrix X Y k) (E : Finset Y)
    (he : ∀ y ∉ E, ∀ x, B x y = C x y) : (B - C).rank ≤ E.card := by
  rw [← Matrix.rank_transpose]
  apply Matrix.rank_le_card_of_support_subset
  intro y hy
  by_contra hn
  apply hy
  funext x
  exact sub_eq_zero.mpr (he y hn x)

end

end B0190
