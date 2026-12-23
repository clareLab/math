module

public import B0079.Schedule.Basic
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Zify

@[expose] public section

namespace B0079

noncomputable section

inductive BiaffineVertex (n : ℕ) (K : Type) : Type
  | base (side : Bool) (i : Fin n) (c : K)
  | hub
  | path (side : Bool) (i : Fin n) (c : K) (j : Fin n) (pos : Bool)
  deriving DecidableEq

namespace BiaffineVertex

variable {n : ℕ} {K : Type}

def equivSum : BiaffineVertex n K ≃ (Bool × Fin n × K) ⊕ Unit ⊕ (Bool × Fin n × K × Fin n × Bool)
    where
  toFun
    | .base a i c => .inl (a, i, c)
    | .hub => .inr (.inl ())
    | .path a i c j p => .inr (.inr (a, i, c, j, p))
  invFun
    | .inl (a, i, c) => .base a i c
    | .inr (.inl _) => .hub
    | .inr (.inr (a, i, c, j, p)) => .path a i c j p
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨a, i, c⟩ | _ | ⟨a, i, c, j, p⟩ <;> rfl

instance [Fintype K] : Fintype (BiaffineVertex n K) := Fintype.ofEquiv _ equivSum.symm

end BiaffineVertex

def blockSize (s : ℕ) : ℕ := (s * s - 2 * (s - 1)) / 2

theorem blockSize_spec (s : ℕ) (hs : 1 ≤ s) :
    ∃ r, r ≤ 1 ∧ 2 * blockSize s + r + 2 * (s - 1) = s * s ∧
      2 * blockSize s + r = (s - 1) * (s - 1) + 1 := by
  refine ⟨(s * s - 2 * (s - 1)) % 2, by omega, ?_, ?_⟩
  · have h1 : 2 * (s - 1) ≤ s * s := by
      obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      nlinarith
    unfold blockSize
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    have h1 : (t + 1) * (t + 1) - 2 * (t + 1 - 1) = t * t + 1 := by
      simp only [Nat.add_sub_cancel]
      ring_nf
      omega
    unfold blockSize
    rw [h1]
    simp only [Nat.add_sub_cancel]
    omega

theorem blockSize_lt (s : ℕ) (hs : 2 ≤ s) : 2 * blockSize s + 2 * (s - 1) ≤ s * s := by
  obtain ⟨r, -, h, -⟩ := blockSize_spec s (by omega)
  omega

theorem blockSize_card_lt (s : ℕ) (hs : 128 ≤ s) :
    s * s * (s * s) + 12 * blockSize s * (s * s - 2 * blockSize s) <
      5 * (blockSize s * (blockSize s - 1)) := by
  obtain ⟨r, hr, h1, h2⟩ := blockSize_spec s (by omega)
  set A := blockSize s
  obtain ⟨D, rfl⟩ : ∃ D, s = D + 1 := ⟨s - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h1 h2
  have hD : 127 ≤ D := by omega
  have hM : D * D + 1 + 2 * D = (D + 1) * (D + 1) := by ring
  have hA1 : 1 ≤ A := by nlinarith
  have hMeq : (D + 1) * (D + 1) - 2 * A = 2 * D + r := by omega
  rw [hMeq]
  zify [hA1] at h2 ⊢
  have hDz : (127 : ℤ) ≤ D := by exact_mod_cast hD
  have hrz : (r : ℤ) ≤ 1 := by exact_mod_cast hr
  have hr0 : (0 : ℤ) ≤ r := by positivity
  have hAD : (127 : ℤ) * D ≤ 2 * A := by nlinarith
  nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ 2 * A - 127 * D) (by linarith : (0 : ℤ) ≤ A),
    mul_nonneg (by linarith : (0 : ℤ) ≤ 2 * A - 127 * D) (by linarith : (0 : ℤ) ≤ D),
    mul_nonneg (by linarith : (0 : ℤ) ≤ D - 127) (by linarith : (0 : ℤ) ≤ D)]

section Network

variable (K : Type) [Field K] [Fintype K] [DecidableEq K] (s : ℕ) (lab : Fin (s * s) ≃ K)

def incidenceLabel (side : Bool) (i : Fin (s * s)) : K := if side then lab i else lab i ^ s

def incidenceSum (side : Bool) (i j : Fin (s * s)) : K :=
  incidenceLabel K s lab side i * incidenceLabel K s lab (!side) j

def IsDemandCell (i j : Fin (s * s)) : Prop :=
  i.val + s * s + 1 ≤ blockSize s + j.val ∨ j.val + s * s + 1 ≤ blockSize s + i.val

instance (i j : Fin (s * s)) : Decidable (IsDemandCell s i j) := by
  unfold IsDemandCell
  infer_instance

def IsPathPair (i j : Fin (s * s)) : Prop :=
  (blockSize s ≤ i.val ∧ i.val + blockSize s < s * s) ∧
    (j.val < blockSize s ∨ s * s ≤ j.val + blockSize s)

instance (i j : Fin (s * s)) : Decidable (IsPathPair s i j) := by
  unfold IsPathPair
  infer_instance

def biaffineRel : BiaffineVertex (s * s) K → BiaffineVertex (s * s) K → Prop
  | .base a i c, .base a' j c' =>
      a' = !a ∧ c + c' = incidenceSum K s lab a i j ∧ ¬ IsDemandCell s i j
  | .base a i c, .path a' i' c' j p => p = false ∧ a' = a ∧ i' = i ∧ c' = c ∧ IsPathPair s i j
  | .path a i c j p, .path a' i' c' j' p' =>
      p = false ∧ p' = true ∧ a' = a ∧ i' = i ∧ c' = c ∧ j' = j ∧ IsPathPair s i j
  | .path _ i _ j p, .hub => p = true ∧ IsPathPair s i j
  | _, _ => False

abbrev Session := Bool × (Σ a : Fin (blockSize s), Fin (blockSize s - 1 - a)) × K

def lowIndex (hs : 2 ≤ s) (a : Fin (blockSize s)) : Fin (s * s) :=
  ⟨a, by have := blockSize_lt s hs; omega⟩

def highIndex (hs : 2 ≤ s) (l : ℕ) (hl : l < blockSize s) : Fin (s * s) :=
  ⟨s * s - 1 - l, by have := blockSize_lt s hs; omega⟩

def sessionSource (hs : 2 ≤ s) (σ : Session K s) : BiaffineVertex (s * s) K :=
  .base σ.1 (lowIndex s hs σ.2.1.1) σ.2.2

def sessionTerminal (hs : 2 ≤ s) (σ : Session K s) : BiaffineVertex (s * s) K :=
  .base (!σ.1) (highIndex s hs σ.2.1.2 (by have := σ.2.1.2.2; omega))
    (incidenceSum K s lab σ.1 (lowIndex s hs σ.2.1.1)
      (highIndex s hs σ.2.1.2 (by have := σ.2.1.2.2; omega)) - σ.2.2)

def biaffineNetwork (hs : 2 ≤ s) : GraphNetwork where
  V := BiaffineVertex (s * s) K
  graph := SimpleGraph.fromRel (biaffineRel K s lab)
  S := Session K s
  source := sessionSource K s hs
  terminal := sessionTerminal K s lab hs

omit [Fintype K] [DecidableEq K] in
theorem incidenceSum_comm (a : Bool) (i j : Fin (s * s)) :
    incidenceSum K s lab (!a) j i = incidenceSum K s lab a i j := by
  cases a <;> simp [incidenceSum, mul_comm]

theorem isDemandCell_comm (i j : Fin (s * s)) : IsDemandCell s i j ↔ IsDemandCell s j i := by
  unfold IsDemandCell
  omega

omit [Field K] [Fintype K] [DecidableEq K] in
theorem isDemandCell_session (hs : 2 ≤ s) (σ : Session K s) :
    IsDemandCell s (lowIndex s hs σ.2.1.1)
      (highIndex s hs σ.2.1.2 (by have := σ.2.1.2.2; omega)) := by
  have h1 := σ.2.1.2.2
  have h2 := blockSize_lt s hs
  left
  simp only [lowIndex, highIndex]
  omega

end Network

end

end B0079
