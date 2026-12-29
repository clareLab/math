module

public import B0188.LinearAlgebra.TensorDifferential
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

noncomputable section

namespace B0188

open LinearMap

universe u v w

variable {n : ℕ} [Fact (n + 1).Prime]

theorem neg_one_pow_mul_choose {R : Type u} [Ring R] [CharP R (n + 1)]
    (j : ℕ) (hj : j ≤ n) : (-1 : R) ^ j * (n.choose j : R) = 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hdiv := (Fact.out : (n + 1).Prime).dvd_choose_self j.succ_ne_zero (by omega)
    have hz : ((n + 1).choose (j + 1) : R) = 0 := (CharP.cast_eq_zero_iff R _ _).mpr hdiv
    rw [Nat.choose_succ_succ', Nat.cast_add] at hz
    rw [pow_succ, eq_neg_of_add_eq_zero_right hz, mul_assoc, neg_mul_neg, one_mul]
    exact ih (by omega)

theorem sub_pow_pred_of_commute {R : Type u} [Ring R] [CharP R (n + 1)] {x y : R}
    (h : Commute x y) :
    (x - y) ^ n = ∑ j ∈ Finset.range (n + 1), y ^ j * x ^ (n - j) := by
  rw [sub_eq_add_neg, add_comm, h.symm.neg_left.add_pow]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [neg_pow' y j]
  simp only [mul_assoc]
  have hc : Commute (n.choose j : R) (x ^ (n - j)) := Nat.cast_commute _ _
  rw [hc.eq.symm,
    ← mul_assoc ((-1 : R) ^ j),
    neg_one_pow_mul_choose j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)), one_mul]

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
  {W : Type w} [AddCommGroup W] [Module k W]

def postcomposition (V : Type v) [AddCommGroup V] [Module k V] (e : Module.End k W) :
    Module.End k (V →ₗ[k] W) where
  toFun f := e ∘ₗ f
  map_add' _ _ := comp_add _ _ _
  map_smul' _ _ := comp_smul _ _ _

def precomposition (W : Type w) [AddCommGroup W] [Module k W] (d : Module.End k V) :
    Module.End k (V →ₗ[k] W) where
  toFun f := f ∘ₗ d
  map_add' _ _ := add_comp _ _ _
  map_smul' _ _ := smul_comp _ _ _

theorem postcomposition_pow (e : Module.End k W) (f : V →ₗ[k] W) (m : ℕ) (x : V) :
    ((postcomposition V e ^ m) f) x = (e ^ m) (f x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', pow_succ' e, mul_apply_eq_comp, mul_apply_eq_comp, ← ih]
    rfl

theorem precomposition_pow (d : Module.End k V) (f : V →ₗ[k] W) (m : ℕ) (x : V) :
    ((precomposition W d ^ m) f) x = f ((d ^ m) x) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', pow_succ d, mul_apply_eq_comp, mul_apply_eq_comp]
    exact ih (d x)

theorem commutatorMap_pow_pred [CharP k (n + 1)] (d : Module.End k V) (e : Module.End k W)
    (f : V →ₗ[k] W) (x : V) :
    ((commutatorMap d e ^ n) f) x =
      ∑ j ∈ Finset.range (n + 1), (e ^ (n - j)) (f ((d ^ j) x)) := by
  let L := postcomposition V e
  let R := precomposition W d
  have hc : Commute L R := rfl
  change (((L - R) ^ n) f) x = _
  rcases subsingleton_or_nontrivial (Module.End k (V →ₗ[k] W)) with hs | hn
  · have hh : f = 0 := by
      have h := congrArg (fun a : Module.End k (V →ₗ[k] W) => a f) (hs.elim 1 0)
      exact h
    simp [hh]
  have : CharP (Module.End k (V →ₗ[k] W)) (n + 1) := charP_of_injective_algebraMap
    (algebraMap k (Module.End k (V →ₗ[k] W))).injective _
  rw [sub_pow_pred_of_commute hc, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold R L
  rw [mul_apply_eq_comp, precomposition_pow, postcomposition_pow]

end B0188
