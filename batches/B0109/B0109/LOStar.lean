module

public import B0059.Statements.Main
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace B0109

open Matrix B0059.Statements
open scoped Kronecker

theorem hasSum_extend {M : Type} [AddCommMonoid M] [TopologicalSpace M] (n : ℕ)
    (f : Fin n → M) : HasSum (fun i : ℕ => if h : i < n then f ⟨i, h⟩ else 0) (∑ i, f i) := by
  have h : HasSum (fun i : ℕ => if h : i < n then f ⟨i, h⟩ else 0)
      (∑ i ∈ Finset.range n, if h : i < n then f ⟨i, h⟩ else 0) :=
    hasSum_sum_of_ne_finset_zero fun i hi => dite_eq_right fun h => hi (Finset.mem_range.mpr h)
  convert h using 1
  rw [Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => by simp

theorem hasSum_extend₂ {M : Type} [AddCommMonoid M] [TopologicalSpace M] (n n' : ℕ)
    (f : Fin n → Fin n' → M) :
    HasSum (fun p : ℕ × ℕ => if h : p.1 < n ∧ p.2 < n' then f ⟨p.1, h.1⟩ ⟨p.2, h.2⟩ else 0)
      (∑ i, ∑ j, f i j) := by
  have h : HasSum
      (fun p : ℕ × ℕ => if h : p.1 < n ∧ p.2 < n' then f ⟨p.1, h.1⟩ ⟨p.2, h.2⟩ else 0)
      (∑ p ∈ Finset.range n ×ˢ Finset.range n',
        if h : p.1 < n ∧ p.2 < n' then f ⟨p.1, h.1⟩ ⟨p.2, h.2⟩ else 0) :=
    hasSum_sum_of_ne_finset_zero fun p hp => dite_eq_right fun h => hp (Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr h.1, Finset.mem_range.mpr h.2⟩)
  convert h using 1
  rw [Finset.sum_product, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_range]
  exact Finset.sum_congr rfl fun j _ => by simp

theorem isLOStar_of_fin {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {n n' : ℕ} (K : Fin n → Matrix A A ℂ) (L : Fin n' → Matrix B B ℂ) (a : Fin n → Fin n' → ℝ)
    (hK : ∑ i, (K i)ᴴ * K i = 1) (hL : ∑ j, (L j)ᴴ * L j = 1) (ha : ∀ i j, |a i j| ≤ 1) :
    IsLOStar (fun X => ∑ i, ∑ j, (a i j : ℂ) • ((K i ⊗ₖ L j) * X * (K i ⊗ₖ L j)ᴴ)) := by
  refine ⟨1, 1, fun i _ => if h : i < n then K ⟨i, h⟩ else 0,
    fun j _ => if h : j < n' then L ⟨j, h⟩ else 0,
    fun i j => if h : i < n ∧ j < n' then a ⟨i, h.1⟩ ⟨j, h.2⟩ else 0, ?_, ?_, ?_, ?_⟩
  · rw [← hK]
    convert hasSum_extend n (fun i => (K i)ᴴ * K i) using 1
    funext i
    by_cases h : i < n <;> simp [h]
  · rw [← hL]
    convert hasSum_extend n' (fun j => (L j)ᴴ * L j) using 1
    funext j
    by_cases h : j < n' <;> simp [h]
  · intro i j
    by_cases h : i < n ∧ j < n'
    · dsimp only
      rw [dite_eq_left h]
      exact ha _ _
    · dsimp only
      rw [dite_eq_right h]
      simp
  · intro X
    convert hasSum_extend₂ n n'
      (fun i j => (a i j : ℂ) • ((K i ⊗ₖ L j) * X * (K i ⊗ₖ L j)ᴴ)) using 1
    funext p
    by_cases h : p.1 < n ∧ p.2 < n'
    · simp [h.1, h.2]
    · simp only [dite_eq_right h, Complex.ofReal_zero, zero_smul]

theorem isLOStar_conj {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (V : Matrix A A ℂ) (W : Matrix B B ℂ) (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1) :
    IsLOStar (fun X => (V ⊗ₖ W) * X * (V ⊗ₖ W)ᴴ) := by
  have h := isLOStar_of_fin (fun _ : Fin 1 => V) (fun _ : Fin 1 => W) (fun _ _ => 1)
    (by simpa using hV) (by simpa using hW) (fun _ _ => by simp)
  simpa using h

end B0109
