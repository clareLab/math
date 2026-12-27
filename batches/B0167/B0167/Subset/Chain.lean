module

public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace B0167

open Finset Matrix

noncomputable section

variable {n : ℕ}

def shiftKernels (T : ℕ → Matrix (Fin n) (Fin n) ℝ) : ℕ → Matrix (Fin n) (Fin n) ℝ :=
  fun i => T (i + 1)

def chainLaw : (J : ℕ) → (ℕ → Matrix (Fin n) (Fin n) ℝ) → (Fin (J + 1) → Fin n) → ℝ
  | 0, _, _ => (n : ℝ)⁻¹
  | J + 1, T, ω => T 1 (ω 0) (ω 1) * chainLaw J (shiftKernels T) (Fin.tail ω)

def kernelProd : (ℕ → Matrix (Fin n) (Fin n) ℝ) → ℕ → Matrix (Fin n) (Fin n) ℝ
  | _, 0 => 1
  | T, j + 1 => T 1 * kernelProd (shiftKernels T) j

def blockFactor : (J : ℕ) → (ℕ → Matrix (Fin n) (Fin n) ℝ) → ℕ → (Fin (J + 1) → Fin n) → ℝ
  | J, T, 0, ω => chainLaw J T ω
  | 0, T, _ + 1, ω => chainLaw 0 T ω
  | J + 1, T, j + 1, ω => blockFactor J (shiftKernels T) j (Fin.tail ω)

def BlockEq {J : ℕ} (j : ℕ) (ω ω' : Fin (J + 1) → Fin n) : Prop :=
  ∀ i : Fin (J + 1), j ≤ i.val → ω i = ω' i

instance {J : ℕ} (j : ℕ) (ω ω' : Fin (J + 1) → Fin n) : Decidable (BlockEq j ω ω') := by
  unfold BlockEq
  infer_instance

theorem sum_cons {J : ℕ} (F : (Fin (J + 2) → Fin n) → ℝ) :
    ∑ ω, F ω = ∑ x : Fin n, ∑ ω' : Fin (J + 1) → Fin n, F (Fin.cons x ω') := by
  rw [← (Fin.consEquiv fun _ : Fin (J + 2) => Fin n).sum_comp, Fintype.sum_prod_type]
  rfl

theorem blockEq_cons {J j : ℕ} (x x' : Fin n) (ω ω' : Fin (J + 1) → Fin n) :
    BlockEq (j + 1) (Fin.cons x ω : Fin (J + 2) → Fin n) (Fin.cons x' ω') ↔ BlockEq j ω ω' := by
  constructor
  · intro h i hi
    have := h i.succ (by simp only [Fin.val_succ]; omega)
    simpa using this
  · intro h i hi
    refine Fin.cases (fun h0 => ?_) (fun i' hi' => ?_) i hi
    · simp at h0
    · simp only [Fin.cons_succ]
      exact h i' (by simp only [Fin.val_succ] at hi'; omega)

theorem chainLaw_cons {J : ℕ} (T : ℕ → Matrix (Fin n) (Fin n) ℝ) (x : Fin n)
    (ω : Fin (J + 1) → Fin n) :
    chainLaw (J + 1) T (Fin.cons x ω) = T 1 x (ω 0) * chainLaw J (shiftKernels T) ω := by
  simp only [chainLaw, Fin.cons_zero, Fin.tail_cons]
  rfl

theorem sum_block_eq_single {J : ℕ} (T : ℕ → Matrix (Fin n) (Fin n) ℝ) (ω₀ : Fin (J + 1) → Fin n)
    (g : Fin n → ℝ) :
    ∑ ω, (if BlockEq 0 ω ω₀ then g (ω 0) * chainLaw J T ω else 0) =
      (∑ x, g x * kernelProd T 0 x (ω₀ ⟨0, by omega⟩)) * blockFactor J T 0 ω₀ := by
  rw [Finset.sum_eq_single ω₀]
  · simp only [kernelProd, blockFactor]
    rw [ite_eq_left (show BlockEq 0 ω₀ ω₀ from fun _ _ => rfl), Finset.sum_eq_single (ω₀ 0)]
    · simp [Matrix.one_apply]
    · intro b _ hb
      simp [Matrix.one_apply, hb]
    · simp
  · intro ω _ hω
    rw [ite_eq_right]
    intro h
    apply hω
    funext i
    exact h i (Nat.zero_le _)
  · simp

theorem sum_block_mul_chainLaw (T : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    ∀ (J j : ℕ) (hj : j ≤ J) (ω₀ : Fin (J + 1) → Fin n) (g : Fin n → ℝ),
      ∑ ω, (if BlockEq j ω ω₀ then g (ω 0) * chainLaw J T ω else 0) =
        (∑ x, g x * kernelProd T j x (ω₀ ⟨j, by omega⟩)) * blockFactor J T j ω₀ := by
  intro J
  induction J generalizing T with
  | zero =>
    intro j hj ω₀ g
    have hj0 : j = 0 := by omega
    subst hj0
    exact sum_block_eq_single T ω₀ g
  | succ J ih =>
    intro j hj ω₀ g
    rcases j with _ | j
    · exact sum_block_eq_single T ω₀ g
    · have hω₀ : ω₀ = Fin.cons (ω₀ 0) (Fin.tail ω₀) := (Fin.cons_self_tail ω₀).symm
      rw [sum_cons]
      have e : ∀ x : Fin n, ∑ ω' : Fin (J + 1) → Fin n,
          (if BlockEq (j + 1) (Fin.cons x ω' : Fin (J + 2) → Fin n) ω₀ then
            g ((Fin.cons x ω' : Fin (J + 2) → Fin n) 0) *
              chainLaw (J + 1) T (Fin.cons x ω') else 0) =
          ∑ ω' : Fin (J + 1) → Fin n,
            (if BlockEq j ω' (Fin.tail ω₀) then (g x * T 1 x (ω' 0)) *
              chainLaw J (shiftKernels T) ω' else 0) := fun x => by
        refine Finset.sum_congr rfl fun ω' _ => ?_
        have hiff : BlockEq (j + 1) (Fin.cons x ω' : Fin (J + 2) → Fin n) ω₀ ↔
            BlockEq j ω' (Fin.tail ω₀) := by
          conv_lhs => rw [hω₀]
          exact blockEq_cons _ _ _ _
        by_cases h : BlockEq j ω' (Fin.tail ω₀)
        · rw [ite_eq_left (hiff.2 h), ite_eq_left h, chainLaw_cons, Fin.cons_zero]
          ring
        · rw [ite_eq_right (fun h' => h (hiff.1 h')), ite_eq_right h]
      rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_comm]
      have e2 : ∀ ω' : Fin (J + 1) → Fin n, ∑ x : Fin n,
          (if BlockEq j ω' (Fin.tail ω₀) then (g x * T 1 x (ω' 0)) *
            chainLaw J (shiftKernels T) ω' else 0) =
          (if BlockEq j ω' (Fin.tail ω₀) then (∑ x, g x * T 1 x (ω' 0)) *
            chainLaw J (shiftKernels T) ω' else 0) := fun ω' => by
        by_cases h : BlockEq j ω' (Fin.tail ω₀)
        · simp only [ite_eq_left h]
          rw [Finset.sum_mul]
        · simp only [ite_eq_right h, Finset.sum_const_zero]
      rw [Finset.sum_congr rfl fun ω' _ => e2 ω']
      rw [ih (shiftKernels T) j (by omega) (Fin.tail ω₀) (fun y => ∑ x, g x * T 1 x y)]
      simp only [kernelProd, blockFactor]
      congr 1
      have e3 : (Fin.tail ω₀) ⟨j, by omega⟩ = ω₀ ⟨j + 1, by omega⟩ := rfl
      rw [e3]
      simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      ring

end

end B0167
