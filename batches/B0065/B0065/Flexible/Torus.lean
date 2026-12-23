module

public import B0041.Basic.Count
public import B0065.Statements.Main
public import B0065.Flexible.Words
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0065

open Finset B0041 B0041.Statements B0065.Statements

universe u

section Residues

variable {N : ℕ} [NeZero N]

theorem val_add_natCast_eq (x : ZMod N) {j : ℕ} (hj : j < N) :
    (x + (j : ZMod N)).val = if x.val + j < N then x.val + j else x.val + j - N := by
  rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hj]
  have hx := ZMod.val_lt x
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem val_add_one_eq (hN : 2 ≤ N) (x : ZMod N) :
    (x + 1).val = if x.val + 1 < N then x.val + 1 else 0 := by
  have h := val_add_natCast_eq x (j := 1) (by omega)
  rw [Nat.cast_one] at h
  rw [h]
  have hx := ZMod.val_lt x
  split_ifs <;> omega

theorem eq_neg_one_iff_val (hN : 2 ≤ N) (z : ZMod N) : z = -1 ↔ z.val + 1 = N := by
  have hv := val_add_one_eq hN z
  have hx := ZMod.val_lt z
  constructor
  · intro h
    have h0 : (z + 1).val = 0 := by rw [h, neg_add_cancel, ZMod.val_zero]
    rw [hv] at h0
    split_ifs at h0
    omega
  · intro h
    have h0 : (z + 1).val = 0 := by rw [hv, ite_eq_right (show ¬ z.val + 1 < N by omega)]
    exact eq_neg_of_add_eq_zero_left ((ZMod.val_eq_zero _).1 h0)

theorem add_natCast_eq_neg_one_iff (hN : 2 ≤ N) (y : ZMod N) {j : ℕ} (hj : j < N) :
    y + (j : ZMod N) = -1 ↔ y.val + j + 1 = N := by
  rw [eq_neg_one_iff_val hN, val_add_natCast_eq y hj]
  have := ZMod.val_lt y
  split_ifs <;> omega

theorem card_filter_val (P : ℕ → Prop) [DecidablePred P] :
    (univ.filter fun x : ZMod N => P x.val).card = ((range N).filter P).card := by
  refine card_nbij (fun x => x.val) ?_ ?_ ?_
  · intro x hx
    rw [mem_coe, mem_filter] at hx ⊢
    exact ⟨mem_range.2 (ZMod.val_lt x), hx.2⟩
  · intro x _ y _ h
    exact ZMod.val_injective N h
  · intro j hj
    rw [mem_coe, mem_filter, mem_range] at hj
    refine (Set.mem_image _ _ _).2 ⟨(j : ZMod N), ?_, ZMod.val_cast_of_lt hj.1⟩
    rw [mem_coe, mem_filter, ZMod.val_cast_of_lt hj.1]
    exact ⟨mem_univ _, hj.2⟩

end Residues

theorem ite_eq_ite_zmod_two (P Q : Prop) [Decidable P] [Decidable Q] :
    ((if P then 1 else 0 : ZMod 2) = if Q then 1 else 0) ↔ (P ↔ Q) := by
  by_cases hP : P <;> by_cases hQ : Q <;>
    simp [hP, hQ, (by decide : (0 : ZMod 2) ≠ 1)]

variable (k : ℕ)

def twistCocycle (x y : ZMod (2 * k)) : ZMod 2 := if y = -1 ∧ x.val < k then 1 else 0

def torusShift : Equiv.Perm (ZMod (2 * k) × ZMod (2 * k) × ZMod 2) where
  toFun p := (p.1 + 1, p.2.1, p.2.2)
  invFun p := (p.1 - 1, p.2.1, p.2.2)
  left_inv p := by simp
  right_inv p := by simp

def torusTwist : Equiv.Perm (ZMod (2 * k) × ZMod (2 * k) × ZMod 2) where
  toFun p := (p.1, p.2.1 + 1, p.2.2 + twistCocycle k p.1 p.2.1)
  invFun p := (p.1, p.2.1 - 1, p.2.2 - twistCocycle k p.1 (p.2.1 - 1))
  left_inv p := by simp
  right_inv p := by simp

def torusTuple (d : ℕ) (i : Fin (d + 2)) : Equiv.Perm (ZMod (2 * k) × ZMod (2 * k) × ZMod 2) :=
  if i.val = 0 then torusShift k else if i.val = 1 then torusTwist k else 1

theorem torusShift_apply (p : ZMod (2 * k) × ZMod (2 * k) × ZMod 2) :
    torusShift k p = (p.1 + 1, p.2.1, p.2.2) := rfl

theorem torusTwist_apply (p : ZMod (2 * k) × ZMod (2 * k) × ZMod 2) :
    torusTwist k p = (p.1, p.2.1 + 1, p.2.2 + twistCocycle k p.1 p.2.1) := rfl

theorem torusTuple_zero (d : ℕ) : torusTuple k d 0 = torusShift k := by
  simp [torusTuple]

theorem torusTuple_one (d : ℕ) : torusTuple k d 1 = torusTwist k := by
  simp [torusTuple]

theorem torusTuple_eq_one {d : ℕ} {i : Fin (d + 2)} (h : 2 ≤ i.val) : torusTuple k d i = 1 := by
  rw [torusTuple, ite_eq_right (show i.val ≠ 0 by omega), ite_eq_right (show i.val ≠ 1 by omega)]

theorem torusShift_pow_apply (j : ℕ) (p : ZMod (2 * k) × ZMod (2 * k) × ZMod 2) :
    (torusShift k ^ j) p = (p.1 + j, p.2.1, p.2.2) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, torusShift_apply]
    simp [Nat.cast_succ, add_assoc]

theorem torusTwist_pow_apply (hk : 1 ≤ k) {j : ℕ} (hj : j ≤ 2 * k)
    (p : ZMod (2 * k) × ZMod (2 * k) × ZMod 2) :
    (torusTwist k ^ j) p = (p.1, p.2.1 + j,
      p.2.2 + if p.1.val < k ∧ 2 * k ≤ p.2.1.val + j then 1 else 0) := by
  have : NeZero (2 * k) := ⟨by omega⟩
  have hy := ZMod.val_lt p.2.1
  induction j with
  | zero => simp [show ¬ 2 * k ≤ p.2.1.val by omega]
  | succ j ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), torusTwist_apply]
    dsimp only
    unfold twistCocycle
    simp only [add_natCast_eq_neg_one_iff (by omega : 2 ≤ 2 * k) p.2.1 (by omega : j < 2 * k),
      Nat.cast_succ, add_assoc, Prod.mk.injEq, add_right_inj, true_and]
    split_ifs <;> first | omega | simp

theorem shift_pow_mul_twist_pow_apply (hk : 1 ≤ k) (p : ZMod (2 * k) × ZMod (2 * k) × ZMod 2) :
    (torusShift k ^ k * torusTwist k ^ k) p =
      (p.1 + k, p.2.1 + k, p.2.2 + if p.1.val < k ∧ k ≤ p.2.1.val then 1 else 0) := by
  rw [Equiv.Perm.mul_apply, torusTwist_pow_apply k hk (by omega), torusShift_pow_apply]
  dsimp only
  have e : 2 * k ≤ p.2.1.val + k ↔ k ≤ p.2.1.val := by omega
  simp only [e]

theorem twist_pow_mul_shift_pow_apply (hk : 1 ≤ k) (p : ZMod (2 * k) × ZMod (2 * k) × ZMod 2) :
    (torusTwist k ^ k * torusShift k ^ k) p =
      (p.1 + k, p.2.1 + k, p.2.2 + if k ≤ p.1.val ∧ k ≤ p.2.1.val then 1 else 0) := by
  have : NeZero (2 * k) := ⟨by omega⟩
  rw [Equiv.Perm.mul_apply, torusShift_pow_apply, torusTwist_pow_apply k hk (by omega)]
  dsimp only
  have e1 : (p.1 + (k : ZMod (2 * k))).val < k ↔ k ≤ p.1.val := by
    rw [val_add_natCast_eq p.1 (by omega : k < 2 * k)]
    have := ZMod.val_lt p.1
    split_ifs <;> omega
  have e2 : 2 * k ≤ p.2.1.val + k ↔ k ≤ p.2.1.val := by omega
  simp only [e1, e2]

theorem pow_mul_pow_ne_iff (hk : 1 ≤ k) (p : ZMod (2 * k) × ZMod (2 * k) × ZMod 2) :
    (torusShift k ^ k * torusTwist k ^ k) p ≠ (torusTwist k ^ k * torusShift k ^ k) p ↔
      k ≤ p.2.1.val := by
  rw [shift_pow_mul_twist_pow_apply k hk, twist_pow_mul_shift_pow_apply k hk]
  simp only [ne_eq, Prod.mk.injEq, add_right_inj, true_and, ite_eq_ite_zmod_two]
  omega

theorem card_pow_mul_pow_ne [NeZero (2 * k)] (hk : 1 ≤ k) :
    (univ.filter fun p => (torusShift k ^ k * torusTwist k ^ k) p ≠
      (torusTwist k ^ k * torusShift k ^ k) p).card = 4 * k ^ 2 := by
  have e : (univ.filter fun p => (torusShift k ^ k * torusTwist k ^ k) p ≠
      (torusTwist k ^ k * torusShift k ^ k) p) =
      (univ : Finset (ZMod (2 * k))) ×ˢ
        ((univ.filter fun y : ZMod (2 * k) => k ≤ y.val) ×ˢ univ) := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_product, pow_mul_pow_ne_iff k hk, and_true]
  have e2 : (range (2 * k)).filter (fun j => k ≤ j) = Ico k (2 * k) := by
    ext j
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [e, card_product, card_product, card_univ, card_univ, ZMod.card, ZMod.card,
    card_filter_val (fun j => k ≤ j), e2, Nat.card_Ico, show 2 * k - k = k by omega]
  ring

theorem commutator_ne_iff (hk : 1 ≤ k) (p : ZMod (2 * k) × ZMod (2 * k) × ZMod 2) :
    torusShift k (torusTwist k p) ≠ torusTwist k (torusShift k p) ↔
      p.2.1.val + 1 = 2 * k ∧ (p.1.val + 1 = k ∨ p.1.val + 1 = 2 * k) := by
  have : NeZero (2 * k) := ⟨by omega⟩
  have hx := ZMod.val_lt p.1
  have e1 : (p.1 + 1).val < k ↔ p.1.val + 1 < k ∨ p.1.val + 1 = 2 * k := by
    rw [val_add_one_eq (by omega : 2 ≤ 2 * k)]
    split_ifs <;> omega
  simp only [torusTwist_apply, torusShift_apply]
  unfold twistCocycle
  simp only [ne_eq, Prod.mk.injEq, add_right_inj, true_and, ite_eq_ite_zmod_two,
    eq_neg_one_iff_val (by omega : 2 ≤ 2 * k), e1]
  omega

theorem card_commutator_ne [NeZero (2 * k)] (hk : 1 ≤ k) :
    (univ.filter fun p => torusShift k (torusTwist k p) ≠ torusTwist k (torusShift k p)).card =
      4 := by
  have e : (univ.filter fun p => torusShift k (torusTwist k p) ≠ torusTwist k (torusShift k p)) =
      (univ.filter fun x : ZMod (2 * k) => x.val + 1 = k ∨ x.val + 1 = 2 * k) ×ˢ
        ((univ.filter fun y : ZMod (2 * k) => y.val + 1 = 2 * k) ×ˢ univ) := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_product, commutator_ne_iff k hk, and_true]
    exact and_comm
  have e2 : (range (2 * k)).filter (fun j => j + 1 = k ∨ j + 1 = 2 * k) = {k - 1, 2 * k - 1} := by
    ext j
    simp only [mem_filter, mem_range, mem_insert, mem_singleton]
    omega
  have e3 : (range (2 * k)).filter (fun j => j + 1 = 2 * k) = {2 * k - 1} := by
    ext j
    simp only [mem_filter, mem_range, mem_singleton]
    omega
  rw [e, card_product, card_product, card_univ, ZMod.card,
    card_filter_val (fun j => j + 1 = k ∨ j + 1 = 2 * k), card_filter_val (fun j => j + 1 = 2 * k),
    e2, e3, card_pair (by omega), card_singleton]

theorem defectCount_torusTuple (hk : 1 ≤ k) (d : ℕ) : defectCount (torusTuple k d) = 4 := by
  have : NeZero (2 * k) := ⟨by omega⟩
  have hzero : ∀ i j : Fin (d + 2), 2 ≤ j.val →
      (univ.filter fun x => torusTuple k d i (torusTuple k d j x) ≠
        torusTuple k d j (torusTuple k d i x)).card = 0 := by
    intro i j hj
    rw [torusTuple_eq_one k hj]
    simp
  rw [defectCount_eq_sum, Fintype.sum_eq_single (0 : Fin (d + 2))]
  · rw [Fintype.sum_eq_single (1 : Fin (d + 2)), ite_eq_left Fin.zero_lt_one, torusTuple_zero,
      torusTuple_one, card_commutator_ne k hk]
    intro j hj
    split_ifs with hij
    · refine hzero 0 j ?_
      have h0 := Fin.lt_def.1 hij
      have h1 : j.val ≠ 1 := fun h => hj (Fin.ext (by rw [h, Fin.val_one]))
      rw [Fin.val_zero] at h0
      omega
    · rfl
  · intro i hi
    refine sum_eq_zero fun j _ => ?_
    split_ifs with hij
    · refine hzero i j ?_
      have h0 := Fin.lt_def.1 hij
      have h1 : i.val ≠ 0 := fun h => hi (Fin.ext (by rw [h, Fin.val_zero]))
      omega
    · rfl

theorem prod_map_replicate_append {ι M : Type*} [Monoid M] (f : ι → M) (i j : ι) (a : ℕ) :
    ((List.replicate a i ++ List.replicate a j).map f).prod = f i ^ a * f j ^ a := by
  rw [List.map_append, List.prod_append, List.map_replicate, List.map_replicate,
    List.prod_replicate, List.prod_replicate]

theorem sum_map_replicate_append {ι : Type*} (f : ι → ℕ) (i j : ι) (a : ℕ) :
    ((List.replicate a i ++ List.replicate a j).map f).sum = a * f i + a * f j := by
  rw [List.map_append, List.sum_append, List.map_replicate, List.map_replicate,
    List.sum_replicate, List.sum_replicate, smul_eq_mul, smul_eq_mul]

theorem flexible_commuting_lower_bound : FlexibleCommutingLowerBound.{u} := by
  intro k d hk
  have : NeZero (2 * k) := ⟨by omega⟩
  refine ⟨torusTuple k d, fun p => by rw [torusTuple_zero, torusShift_apply],
    fun p => by simp only [torusTuple_one, torusTwist_apply, twistCocycle],
    fun i hi => torusTuple_eq_one k hi,
    defectCount_torusTuple k hk d, fun Y ι t ht => ?_⟩
  classical
  set D : Fin (d + 2) → ℕ := fun i =>
    (univ.filter fun p => ι (torusTuple k d i p) ≠ t i (ι p)).card with hD
  have hcount : Nat.card {p : Fin (d + 2) × (ZMod (2 * k) × ZMod (2 * k) × ZMod 2) //
      ι (torusTuple k d p.1 p.2) ≠ t p.1 (ι p.2)} = ∑ i, D i := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter_prod]
  rw [hcount]
  have h01 : D 0 + D 1 ≤ ∑ i, D i := by
    have := sum_le_sum_of_subset (f := D) (subset_univ ({0, 1} : Finset (Fin (d + 2))))
    rwa [sum_pair (by simp)] at this
  have hw₁ := card_list_prod_ne_le ι (torusTuple k d) t (List.replicate k 0 ++ List.replicate k 1)
  have hw₂ := card_list_prod_ne_le ι (torusTuple k d) t (List.replicate k 1 ++ List.replicate k 0)
  rw [prod_map_replicate_append, prod_map_replicate_append, ← hD, sum_map_replicate_append,
    torusTuple_zero, torusTuple_one] at hw₁ hw₂
  rw [((show Commute (t 1) (t 0) from ht 1 0).pow_pow k k).eq] at hw₂
  have hsub : (univ.filter fun p => (torusShift k ^ k * torusTwist k ^ k) p ≠
      (torusTwist k ^ k * torusShift k ^ k) p) ⊆
      (univ.filter fun p => ι ((torusShift k ^ k * torusTwist k ^ k) p) ≠
        (t 0 ^ k * t 1 ^ k) (ι p)) ∪
      (univ.filter fun p => ι ((torusTwist k ^ k * torusShift k ^ k) p) ≠
        (t 0 ^ k * t 1 ^ k) (ι p)) := by
    intro p hp
    rw [mem_filter] at hp
    rw [mem_union, mem_filter, mem_filter]
    by_contra h
    push Not at h
    exact hp.2 (ι.injective ((h.1 (mem_univ p)).trans (h.2 (mem_univ p)).symm))
  have key := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_pow_mul_pow_ne k hk] at key
  have h2 : 2 * k * (2 * k) ≤ 2 * k * (D 0 + D 1) := by nlinarith
  exact (Nat.le_of_mul_le_mul_left h2 (by omega)).trans h01

end B0065
