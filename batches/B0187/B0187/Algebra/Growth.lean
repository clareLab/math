module

public import B0187.Statements.Ranks
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Finiteness.Subalgebra

@[expose] public section

namespace B0187

noncomputable section

open Statements Module Submodule
open scoped Pointwise

variable {k A : Type*} [Field k] [Ring A] [Algebra k A] {U V : Submodule k A}

theorem exists_span_of_fg (h : U.FG) :
    ∃ b : Fin (finrank k U) → A, span k (Set.range b) = U := by
  let : Module.Finite k U := Module.Finite.iff_fg.mpr h
  let b := Module.finBasis k U
  refine ⟨U.subtype ∘ b, ?_⟩
  rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, range_subtype]

theorem finrank_mul_le (hU : U.FG) (hV : V.FG) :
    finrank k ↥(U * V) ≤ finrank k U * finrank k V := by
  obtain ⟨a, ha⟩ := exists_span_of_fg hU
  obtain ⟨b, hb⟩ := exists_span_of_fg hV
  let f : Fin (finrank k U) × Fin (finrank k V) → A := fun p => a p.1 * b p.2
  have he : Set.range f = Set.range a * Set.range b := by
    ext x
    constructor
    · rintro ⟨⟨i, j⟩, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      exact ⟨(i, j), rfl⟩
  have h : finrank k ↥(span k (Set.range f)) ≤ Fintype.card
      (Fin (finrank k U) × Fin (finrank k V)) := finrank_range_le_card f
  rwa [he, ← span_mul_span, ha, hb, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h

theorem finrank_pow_le (hU : U.FG) (n : ℕ) :
    finrank k ↥(U ^ n) ≤ finrank k U ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, one_eq_span]
    simpa using finrank_span_le_ncard (R := k) {(1 : A)} (Set.finite_singleton _)
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (finrank_mul_le (hU.pow n) hU).trans (Nat.mul_le_mul_right _ ih)

theorem finrank_pow_le_exp (hU : U.FG) (h1 : 1 ≤ U) {ε : ℝ} (hε : 0 < ε)
    {m : ℕ} (hm : 0 < m) (h : (finrank k ↥(U ^ m) : ℝ) ≤ Real.exp (ε * m)) (n : ℕ) :
    (finrank k ↥(U ^ n) : ℝ) ≤ Real.exp (ε * m) * Real.exp (ε * n) := by
  let q := n / m + 1
  have lo : n ≤ m * q := by
    unfold q
    rw [mul_add, mul_one]
    have := Nat.mod_add_div n m
    have := Nat.mod_lt n hm
    omega
  have hi : m * q ≤ m + n := by
    unfold q
    rw [mul_add, mul_one, add_comm]
    exact Nat.add_le_add_left (Nat.mul_div_le n m) m
  let : Module.Finite k ↥(U ^ (m * q)) := Module.Finite.iff_fg.mpr (hU.pow _)
  calc
    _ ≤ (finrank k ↥(U ^ (m * q)) : ℝ) := by
      exact_mod_cast Submodule.finrank_mono (pow_le_pow_right' h1 lo)
    _ ≤ (finrank k ↥(U ^ m) : ℝ) ^ q := by
      rw [pow_mul]
      exact_mod_cast finrank_pow_le (hU.pow m) q
    _ ≤ Real.exp (ε * m) ^ q := pow_le_pow_left₀ (by positivity) h q
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      have h' : (m : ℝ) * q ≤ m + (n : ℝ) := by exact_mod_cast hi
      nlinarith [mul_le_mul_of_nonneg_left h' hε.le]

theorem exists_pow_of_mem_adjoin (h1 : 1 ≤ U) {s : Set A} (hs : s ⊆ U) {x : A}
    (hx : x ∈ Algebra.adjoin k s) : ∃ n : ℕ, x ∈ U ^ n := by
  induction hx using Algebra.adjoin_induction with
  | mem y hy => exact ⟨1, by rw [pow_one]; exact hs hy⟩
  | algebraMap c =>
    refine ⟨0, ?_⟩
    rw [pow_zero, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.one_le.mp le_rfl)
  | add y z _ _ ih₁ ih₂ =>
    obtain ⟨m, hm⟩ := ih₁
    obtain ⟨n, hn⟩ := ih₂
    exact ⟨m + n, add_mem (pow_le_pow_right' h1 (Nat.le_add_right m n) hm)
      (pow_le_pow_right' h1 (Nat.le_add_left n m) hn)⟩
  | mul y z _ _ ih₁ ih₂ =>
    obtain ⟨m, hm⟩ := ih₁
    obtain ⟨n, hn⟩ := ih₂
    exact ⟨m + n, by rw [pow_add]; exact mul_mem_mul hm hn⟩

theorem growth_adjoin_of_pow (hU : U.FG) (h1 : 1 ≤ U) {s : Set A} (hs : s ⊆ U)
    (h : ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, 0 < m ∧ (finrank k ↥(U ^ m) : ℝ) ≤ Real.exp (ε * m)) :
    HasLocallySubexponentialGrowth k (Algebra.adjoin k s) := by
  classical
  intro W hW ε hε
  let f := (Algebra.adjoin k s).val
  obtain ⟨b, hb⟩ := exists_span_of_fg hW
  choose d hd using fun i => exists_pow_of_mem_adjoin h1 hs (b i).property
  let D := Finset.univ.sup d + 1
  have hD : 0 < D := Nat.succ_pos _
  have hle : (1 ⊔ W).map f.toLinearMap ≤ U ^ D := by
    rw [Submodule.map_sup, Submodule.map_one, ← hb, Submodule.map_span]
    refine sup_le ?_ (Submodule.span_le.mpr ?_)
    · simpa using pow_le_pow_right' h1 (Nat.zero_le D)
    · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact pow_le_pow_right' h1 ((Finset.le_sup (f := d) (Finset.mem_univ i)).trans
        (Nat.le_succ _)) (hd i)
  have he : 0 < ε / D := by positivity
  obtain ⟨m, hm, hdim⟩ := h _ he
  refine ⟨Real.exp (ε / D * m), fun n => ?_⟩
  have e := (Submodule.equivMapOfInjective f.toLinearMap Subtype.val_injective
    ((1 ⊔ W) ^ n)).finrank_eq
  rw [e, Submodule.map_pow]
  let : Module.Finite k ↥((U ^ D) ^ n) := Module.Finite.iff_fg.mpr ((hU.pow D).pow n)
  refine (Nat.cast_le.mpr (Submodule.finrank_mono (pow_le_pow_left' hle n))).trans ?_
  rw [← pow_mul]
  have hdim' := finrank_pow_le_exp hU h1 he hm hdim (D * n)
  rw [Nat.cast_mul, ← mul_assoc, div_mul_cancel₀ _ (by positivity)] at hdim'
  exact hdim'

end

end B0187
