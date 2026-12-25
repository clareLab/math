module

public import Mathlib.GroupTheory.Solvable
public import Mathlib.Algebra.Group.Units.Basic
public import Mathlib.Tactic.NoncommRing

@[expose] public section

namespace B0127.Groups

open scoped commutatorElement

structure RingFiltration (A : Type*) [Ring A] where
  part : ℕ → AddSubgroup A
  mul_mem : ∀ {i j : ℕ} {a b : A}, a ∈ part i → b ∈ part j → a * b ∈ part (i + j)
  succ_le : ∀ i, part (i + 1) ≤ part i
  one_mem : (1 : A) ∈ part 0
  length : ℕ
  part_length : part length = ⊥

namespace RingFiltration

variable {A : Type*} [Ring A] (F : RingFiltration A)

theorem part_antitone {i j : ℕ} (h : i ≤ j) : F.part j ≤ F.part i := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (F.succ_le _).trans ih

theorem mem_of_le {i j : ℕ} (h : i ≤ j) {a : A} (ha : a ∈ F.part j) : a ∈ F.part i :=
  F.part_antitone h ha

theorem eq_zero_of_mem {i : ℕ} (h : F.length ≤ i) {a : A} (ha : a ∈ F.part i) : a = 0 := by
  have h' := F.part_antitone h ha
  rw [F.part_length] at h'
  exact (AddSubgroup.mem_bot).mp h'

theorem mem_zero_of_sub_one {i : ℕ} {a : A} (ha : a - 1 ∈ F.part i) : a ∈ F.part 0 := by
  have h : a = (a - 1) + 1 := by abel
  rw [h]
  exact add_mem (F.mem_of_le (Nat.zero_le i) ha) F.one_mem

theorem mem_zero_of_sub {i : ℕ} {a b : A} (hb : b ∈ F.part 0) (ha : a - b ∈ F.part i) :
    a ∈ F.part 0 := by
  have h : a = (a - b) + b := by abel
  rw [h]
  exact add_mem (F.mem_of_le (Nat.zero_le i) ha) hb

theorem mul_mem_zero_right {i : ℕ} {a b : A} (ha : a ∈ F.part i) (hb : b ∈ F.part 0) :
    a * b ∈ F.part i := by
  simpa using F.mul_mem ha hb

theorem mul_mem_zero_left {i : ℕ} {a b : A} (ha : a ∈ F.part 0) (hb : b ∈ F.part i) :
    a * b ∈ F.part i := by
  simpa using F.mul_mem ha hb

def unipotent (i : ℕ) : Subgroup Aˣ where
  carrier := {u | (u : A) - 1 ∈ F.part i ∧ ((u⁻¹ : Aˣ) : A) - 1 ∈ F.part i}
  one_mem' := by simp
  mul_mem' {u v} hu hv := by
    have key : ∀ x y : A, x - 1 ∈ F.part i → y - 1 ∈ F.part i → x * y - 1 ∈ F.part i := by
      intro x y hx hy
      have e : x * y - 1 = (x - 1) * (y - 1) + (x - 1) + (y - 1) := by noncomm_ring
      rw [e]
      exact add_mem (add_mem (F.mem_of_le (Nat.le_add_right i i) (F.mul_mem hx hy)) hx) hy
    refine ⟨?_, ?_⟩
    · rw [Units.val_mul]
      exact key _ _ hu.1 hv.1
    · rw [mul_inv_rev, Units.val_mul]
      exact key _ _ hv.2 hu.2
  inv_mem' {u} hu := ⟨hu.2, by rw [inv_inv]; exact hu.1⟩

theorem commutator_sub_one_mem {i j : ℕ} {u v : Aˣ} (hu : (u : A) - 1 ∈ F.part i)
    (hv : (v : A) - 1 ∈ F.part j) (hu' : ((u⁻¹ : Aˣ) : A) ∈ F.part 0)
    (hv' : ((v⁻¹ : Aˣ) : A) ∈ F.part 0) : ((⁅u, v⁆ : Aˣ) : A) - 1 ∈ F.part (i + j) := by
  have e₁ : ((⁅u, v⁆ : Aˣ) : A) - 1 =
      ((u : A) * v - v * u) * ((u⁻¹ : Aˣ) : A) * ((v⁻¹ : Aˣ) : A) := by
    rw [commutatorElement_def, Units.val_mul, Units.val_mul, Units.val_mul, sub_mul, sub_mul,
      mul_assoc (v : A) u, Units.mul_inv, mul_one, Units.mul_inv]
  have e₂ : (u : A) * v - v * u =
      ((u : A) - 1) * ((v : A) - 1) - ((v : A) - 1) * ((u : A) - 1) := by
    noncomm_ring
  rw [e₁, e₂]
  refine F.mul_mem_zero_right (F.mul_mem_zero_right (sub_mem (F.mul_mem hu hv) ?_) hu') hv'
  rw [add_comm]
  exact F.mul_mem hv hu

theorem commutator_unipotent_le (i j : ℕ) :
    ⁅F.unipotent i, F.unipotent j⁆ ≤ F.unipotent (i + j) := by
  rw [Subgroup.commutator_le]
  intro u hu v hv
  refine ⟨F.commutator_sub_one_mem hu.1 hv.1 (F.mem_zero_of_sub_one hu.2)
    (F.mem_zero_of_sub_one hv.2), ?_⟩
  rw [commutatorElement_inv, add_comm]
  exact F.commutator_sub_one_mem hv.1 hu.1 (F.mem_zero_of_sub_one hv.2)
    (F.mem_zero_of_sub_one hu.2)

theorem unipotent_eq_bot {i : ℕ} (h : F.length ≤ i) : F.unipotent i = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun u hu => Units.ext ?_
  rw [Units.val_one]
  exact sub_eq_zero.mp (F.eq_zero_of_mem h hu.1)

variable (D : Subgroup Aˣ) (hD : ∀ d ∈ D, (d : A) ∈ F.part 0 ∧ ((d⁻¹ : Aˣ) : A) ∈ F.part 0)

def diagonalPart : Subgroup Aˣ where
  carrier := {u | ∃ d ∈ D, (u : A) - d ∈ F.part 1 ∧ ((u⁻¹ : Aˣ) : A) - ((d⁻¹ : Aˣ) : A) ∈ F.part 1}
  one_mem' := ⟨1, D.one_mem, by simp, by simp⟩
  mul_mem' {u v} hu hv := by
    obtain ⟨d, hd, hu₁, hu₂⟩ := hu
    obtain ⟨e, he, hv₁, hv₂⟩ := hv
    refine ⟨d * e, D.mul_mem hd he, ?_, ?_⟩
    · have k : ((u * v : Aˣ) : A) - ((d * e : Aˣ) : A) =
          ((u : A) - d) * v + (d : A) * ((v : A) - e) := by
        rw [Units.val_mul, Units.val_mul]
        noncomm_ring
      rw [k]
      exact add_mem (F.mul_mem_zero_right hu₁ (F.mem_zero_of_sub (hD e he).1 hv₁))
        (F.mul_mem_zero_left (hD d hd).1 hv₁)
    · have k : (((u * v)⁻¹ : Aˣ) : A) - (((d * e)⁻¹ : Aˣ) : A) =
          (((v⁻¹ : Aˣ) : A) - ((e⁻¹ : Aˣ) : A)) * ((u⁻¹ : Aˣ) : A) +
            ((e⁻¹ : Aˣ) : A) * (((u⁻¹ : Aˣ) : A) - ((d⁻¹ : Aˣ) : A)) := by
        rw [mul_inv_rev, mul_inv_rev, Units.val_mul, Units.val_mul]
        noncomm_ring
      rw [k]
      exact add_mem (F.mul_mem_zero_right hv₂ (F.mem_zero_of_sub (hD d hd).2 hu₂))
        (F.mul_mem_zero_left (hD e he).2 hu₂)
  inv_mem' {u} hu := by
    obtain ⟨d, hd, hu₁, hu₂⟩ := hu
    exact ⟨d⁻¹, D.inv_mem hd, hu₂, by rw [inv_inv, inv_inv]; exact hu₁⟩

theorem commutator_diagonalPart_le (hc : ∀ d ∈ D, ∀ e ∈ D, d * e = e * d) :
    ⁅F.diagonalPart D hD, F.diagonalPart D hD⁆ ≤ F.unipotent 1 := by
  have key : ∀ u ∈ F.diagonalPart D hD, ∀ v ∈ F.diagonalPart D hD,
      ((⁅u, v⁆ : Aˣ) : A) - 1 ∈ F.part 1 := by
    intro u hu v hv
    obtain ⟨d, hd, hu₁, hu₂⟩ := hu
    obtain ⟨e, he, hv₁, hv₂⟩ := hv
    have hde : (d : A) * e = e * d := by rw [← Units.val_mul, ← Units.val_mul, hc d hd e he]
    have hu0 : ((u⁻¹ : Aˣ) : A) ∈ F.part 0 := F.mem_zero_of_sub (hD d hd).2 hu₂
    have hv0 : ((v⁻¹ : Aˣ) : A) ∈ F.part 0 := F.mem_zero_of_sub (hD e he).2 hv₂
    have hu0' : (u : A) ∈ F.part 0 := F.mem_zero_of_sub (hD d hd).1 hu₁
    have hv0' : (v : A) ∈ F.part 0 := F.mem_zero_of_sub (hD e he).1 hv₁
    have e₁ : ((⁅u, v⁆ : Aˣ) : A) - 1 =
        ((u : A) * v - v * u) * ((u⁻¹ : Aˣ) : A) * ((v⁻¹ : Aˣ) : A) := by
      rw [commutatorElement_def, Units.val_mul, Units.val_mul, Units.val_mul, sub_mul, sub_mul,
        mul_assoc (v : A) u, Units.mul_inv, mul_one, Units.mul_inv]
    have e₂ : (u : A) * v - v * u = ((u : A) - d) * v + (d : A) * ((v : A) - e) -
        (((v : A) - e) * u + (e : A) * ((u : A) - d)) + ((d : A) * e - e * d) := by
      noncomm_ring
    rw [e₁, e₂, hde, sub_self, add_zero]
    refine F.mul_mem_zero_right (F.mul_mem_zero_right (sub_mem (add_mem ?_ ?_) (add_mem ?_ ?_))
      hu0) hv0
    · exact F.mul_mem_zero_right hu₁ hv0'
    · exact F.mul_mem_zero_left (hD d hd).1 hv₁
    · exact F.mul_mem_zero_right hv₁ hu0'
    · exact F.mul_mem_zero_left (hD e he).1 hu₁
  rw [Subgroup.commutator_le]
  intro u hu v hv
  refine ⟨key u hu v hv, ?_⟩
  rw [commutatorElement_inv]
  exact key v hv u hu

theorem isSolvable_diagonalPart (hc : ∀ d ∈ D, ∀ e ∈ D, d * e = e * d) :
    Group.IsSolvable (F.diagonalPart D hD) := by
  set B := F.diagonalPart D hD
  have step : ∀ k : ℕ,
      (Subgroup.derivedSeries B (k + 1)).map B.subtype ≤ F.unipotent (2 ^ k) := by
    intro k
    induction k with
    | zero =>
      rw [Subgroup.derivedSeries_succ, Subgroup.map_commutator, Subgroup.derivedSeries_zero,
        ← MonoidHom.range_eq_map, Subgroup.range_subtype]
      exact F.commutator_diagonalPart_le D hD hc
    | succ k ih =>
      rw [Subgroup.derivedSeries_succ, Subgroup.map_commutator, pow_succ, mul_two]
      exact (Subgroup.commutator_mono ih ih).trans (F.commutator_unipotent_le _ _)
  refine ⟨⟨F.length + 1, ?_⟩⟩
  have h := step F.length
  rw [F.unipotent_eq_bot (Nat.lt_two_pow_self).le, le_bot_iff,
    Subgroup.map_eq_bot_iff_of_injective _ B.subtype_injective] at h
  exact h

end RingFiltration

end B0127.Groups
