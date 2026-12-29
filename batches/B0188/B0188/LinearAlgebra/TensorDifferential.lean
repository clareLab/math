module

public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.LinearAlgebra.Isomorphisms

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

def tensorComponent (d : Module.End k V) (i : ι) : Module.End k TV :=
  PiTensorProduct.map (update (fun _ : ι => (1 : Module.End k V)) i d)

def tensorDifferential (ι : Type v) [Fintype ι] [DecidableEq ι] (d : Module.End k V) :
    Module.End k (PiTensorProduct k (fun _ : ι => V)) :=
  ∑ i : ι, tensorComponent d i

omit [Fintype ι] in
theorem tensorComponent_commute (d : Module.End k V) (i j : ι) :
    Commute (tensorComponent d i) (tensorComponent d j) := by
  unfold tensorComponent
  rw [Commute, SemiconjBy, ← PiTensorProduct.map_mul, ← PiTensorProduct.map_mul]
  congr 1
  funext l
  by_cases h : l = i
  · subst l
    by_cases h : i = j
    · subst i; rfl
    simp [update_of_ne h]
  · simp [update_of_ne h]

omit [Fintype ι] in
theorem tensorComponent_pow (d : Module.End k V) (i : ι) (n : ℕ) :
    tensorComponent d i ^ n = tensorComponent (d ^ n) i := by
  unfold tensorComponent
  rw [← PiTensorProduct.map_pow]
  congr 1
  funext j
  rw [Pi.pow_apply]
  by_cases h : j = i
  · subst j; simp
  simp [update_of_ne h]

omit [Fintype ι] in
theorem tensorComponent_zero (i : ι) :
    tensorComponent (0 : Module.End k V) i = 0 := by
  have hh := PiTensorProduct.map_update_add (R := k) (s := fun _ : ι => V)
    (t := fun _ : ι => V) (fun _ => 1) i 0 0
  rw [add_zero] at hh
  exact (add_left_cancel (hh.symm.trans (add_zero _).symm))

theorem tensorDifferential_pow {p : ℕ} [Fact p.Prime] [CharP k p]
    (d : Module.End k V) (hd : d ^ p = 0) : tensorDifferential ι d ^ p = 0 := by
  rcases subsingleton_or_nontrivial (Module.End k TV) with hs | hn
  · exact Subsingleton.elim _ _
  have : CharP (Module.End k TV) p :=
    charP_of_injective_algebraMap (algebraMap k (Module.End k TV)).injective p
  unfold tensorDifferential
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, zero_pow (Fact.out : p.Prime).ne_zero]
  | @insert i s hi ih =>
    have hc : Commute (tensorComponent d i) (∑ j ∈ s, tensorComponent d j) :=
      Commute.sum_right _ _ _ fun j _ => tensorComponent_commute d i j
    rw [Finset.sum_insert hi, add_pow_char_of_commute p hc, ih, add_zero, tensorComponent_pow,
      hd, tensorComponent_zero]

def commutatorMap (d : Module.End k V) (e : Module.End k W) :
    Module.End k (V →ₗ[k] W) where
  toFun f := e ∘ₗ f - f ∘ₗ d
  map_add' f g := by rw [comp_add, add_comp]; abel
  map_smul' a f := by rw [comp_smul, smul_comp, RingHom.id_apply, smul_sub]

theorem commutatorMap_apply (d : Module.End k V) (e : Module.End k W) (f : V →ₗ[k] W) :
    commutatorMap d e f = e ∘ₗ f - f ∘ₗ d := rfl

theorem commutatorMap_pow_mem (d : Module.End k V) (e : Module.End k W)
    (f : V →ₗ[k] W) (x : V) (n r : ℕ) (hx : (d ^ (r + 1)) x = 0) :
    ((commutatorMap d e ^ n) f) x ∈ range (e ^ (n - r)) := by
  induction n generalizing r x with
  | zero =>
    exact ⟨f x, by simp⟩
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, commutatorMap_apply]
    change e (((commutatorMap d e ^ n) f) x) - ((commutatorMap d e ^ n) f) (d x) ∈ _
    apply Submodule.sub_mem
    · obtain ⟨y, hy⟩ := ih x r hx
      rw [← hy]
      by_cases h : r ≤ n
      · exact ⟨y, by rw [show n + 1 - r = n - r + 1 by omega, pow_succ', mul_apply_eq_comp]⟩
      · rw [show n + 1 - r = 0 by omega, pow_zero]
        exact ⟨_, rfl⟩
    · cases r with
      | zero =>
        rw [pow_one] at hx
        rw [hx, map_zero]
        exact Submodule.zero_mem _
      | succ r =>
        rw [pow_succ, mul_apply_eq_comp] at hx
        rw [Nat.succ_sub_succ_eq_sub]
        exact ih (d x) r hx

end B0188
