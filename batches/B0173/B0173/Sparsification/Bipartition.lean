module

public import B0173.Classification.HalvingStep
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace B0173

open Finset Matrix

noncomputable section

variable {n : ℕ}

open Classical in
def firstDifferentBit (i j : ℕ) : ℕ :=
  if h : ∃ t, i.testBit t ≠ j.testBit t then Nat.find h else 0

theorem testBit_firstDifferentBit {i j : ℕ} (hij : i ≠ j) :
    i.testBit (firstDifferentBit i j) ≠ j.testBit (firstDifferentBit i j) := by
  have h : ∃ t, i.testBit t ≠ j.testBit t := by
    by_contra h'
    push Not at h'
    exact hij (Nat.eq_of_testBit_eq h')
  rw [firstDifferentBit, dite_eq_left h]
  exact Nat.find_spec h

theorem firstDifferentBit_lt {i j ℓ : ℕ} (hij : i ≠ j) (hi : i < 2 ^ ℓ) (hj : j < 2 ^ ℓ) :
    firstDifferentBit i j < ℓ := by
  by_contra h
  push Not at h
  apply testBit_firstDifferentBit hij
  rw [Nat.testBit_eq_false_of_lt (hi.trans_le (Nat.pow_le_pow_right two_pos h)),
    Nat.testBit_eq_false_of_lt (hj.trans_le (Nat.pow_le_pow_right two_pos h))]

def cutSide (n : ℕ) (t : ℕ) (δ : Bool) : Finset (Fin n) :=
  univ.filter fun x => x.val.testBit t = δ

def cutWeight (w : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) (δ : Bool) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i ≠ j ∧ firstDifferentBit i.val j.val = t ∧ i.val.testBit t = δ then w i j else 0

theorem cutWeight_nonneg {w : Matrix (Fin n) (Fin n) ℝ} (hw : ∀ i j, 0 ≤ w i j) (t : ℕ)
    (δ : Bool) (i j : Fin n) : 0 ≤ cutWeight w t δ i j := by
  unfold cutWeight
  split_ifs
  · exact hw i j
  · exact le_rfl

theorem mem_cutSide_of_cutWeight_ne_zero {w : Matrix (Fin n) (Fin n) ℝ} {t : ℕ} {δ : Bool}
    {i j : Fin n} (h : cutWeight w t δ i j ≠ 0) :
    i ∈ cutSide n t δ ∧ j ∉ cutSide n t δ := by
  unfold cutWeight at h
  split_ifs at h with hc
  · obtain ⟨hij, ht, hδ⟩ := hc
    have hne : i.val ≠ j.val := fun e => hij (Fin.ext e)
    have hb := testBit_firstDifferentBit hne
    rw [ht] at hb
    refine ⟨mem_filter.2 ⟨mem_univ _, hδ⟩, fun hj => hb ?_⟩
    rw [hδ, (mem_filter.1 hj).2]
  · exact absurd rfl h

theorem cutWeight_eq_zero {w : Matrix (Fin n) (Fin n) ℝ} {i j : Fin n} (h : w i j = 0)
    (t : ℕ) (δ : Bool) : cutWeight w t δ i j = 0 := by
  unfold cutWeight
  split_ifs
  · exact h
  · rfl

theorem sum_cutWeight {w : Matrix (Fin n) (Fin n) ℝ} {ℓ : ℕ} (hℓ : n ≤ 2 ^ ℓ) {i j : Fin n}
    (hij : i ≠ j) : ∑ b : Fin ℓ × Bool, cutWeight w b.1 b.2 i j = w i j := by
  have hne : i.val ≠ j.val := fun e => hij (Fin.ext e)
  have hlt := firstDifferentBit_lt hne (i.isLt.trans_le hℓ) (j.isLt.trans_le hℓ)
  rw [Finset.sum_eq_single (⟨⟨firstDifferentBit i.val j.val, hlt⟩, i.val.testBit
    (firstDifferentBit i.val j.val)⟩ : Fin ℓ × Bool)]
  · simp [cutWeight, hij]
  · rintro ⟨t, δ⟩ _ hb
    unfold cutWeight
    rw [ite_eq_right]
    rintro ⟨-, ht, hδ⟩
    apply hb
    have ht' : t = ⟨firstDifferentBit i.val j.val, hlt⟩ := Fin.ext ht.symm
    subst ht'
    simp only at hδ
    rw [hδ]
  · simp

theorem hamiltonian_congr (M : TwoQubitMatrix) {v v' : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ i j, i ≠ j → v i j = v' i j) : hamiltonian M v = hamiltonian M v' := by
  unfold hamiltonian
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs with hij
  · rw [h i j hij]
  · rfl

theorem hamiltonian_sum {ι : Type} (s : Finset ι) (M : TwoQubitMatrix)
    (v : ι → Matrix (Fin n) (Fin n) ℝ) :
    hamiltonian M (∑ b ∈ s, v b) = ∑ b ∈ s, hamiltonian M (v b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hamiltonian_zero_weight M
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, hamiltonian_add, ih]

theorem hamiltonian_eq_sum_cut (M : TwoQubitMatrix) (w : Matrix (Fin n) (Fin n) ℝ) {ℓ : ℕ}
    (hℓ : n ≤ 2 ^ ℓ) :
    hamiltonian M w = ∑ b : Fin ℓ × Bool, hamiltonian M (cutWeight w b.1 b.2) := by
  rw [← hamiltonian_sum]
  refine hamiltonian_congr M fun i j hij => ?_
  rw [Matrix.sum_apply, sum_cutWeight hℓ hij]

theorem supportCount_sum_le {ι : Type} (s : Finset ι) {v : ι → Matrix (Fin n) (Fin n) ℝ}
    (_hv : ∀ b i j, 0 ≤ v b i j) : supportCount (∑ b ∈ s, v b) ≤ ∑ b ∈ s, supportCount (v b) := by
  classical
  unfold supportCount
  refine (card_le_card ?_).trans (card_biUnion_le (s := s)
    (t := fun b => univ.filter fun e : Fin n × Fin n => e.1 ≠ e.2 ∧ v b e.1 e.2 ≠ 0))
  intro e he
  rw [mem_filter] at he
  rw [mem_biUnion]
  by_contra hno
  push Not at hno
  apply he.2.2
  rw [Matrix.sum_apply]
  refine sum_eq_zero fun b hb => ?_
  have := hno b hb
  simp only [mem_filter, mem_univ, true_and, not_and, not_not] at this
  exact this he.2.1

theorem natLog_add_one_le (hn : 1 ≤ n) : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 2 * Real.log (2 * n) := by
  have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h2 : ((2 : ℝ) ^ (Nat.log 2 n + 1)) ≤ 2 * n := by
    have : (2 : ℝ) ^ Nat.log 2 n ≤ n := by exact_mod_cast h1
    rw [pow_succ]
    linarith
  have h3 : ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (2 * n) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h2
  have h4 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have h5 : (0 : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by positivity
  nlinarith

end

end B0173
