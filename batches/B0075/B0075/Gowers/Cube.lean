module

public import B0075.Gowers.Average
public import B0075.Cube.Basic
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace B0075

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

def conjPow (k : ℕ) (z : ℂ) : ℂ := (starRingEnd ℂ)^[k] z

theorem conjPow_zero (z : ℂ) : conjPow 0 z = z := rfl

theorem conjPow_succ (k : ℕ) (z : ℂ) : conjPow (k + 1) z = conj (conjPow k z) :=
  Function.iterate_succ_apply' _ _ _

theorem conjPow_conj (k : ℕ) (z : ℂ) : conjPow k (conj z) = conj (conjPow k z) := by
  rw [← conjPow_succ]
  exact Function.iterate_succ_apply _ _ _

theorem conjPow_one_add (k : ℕ) (z : ℂ) : conjPow (1 + k) z = conj (conjPow k z) := by
  rw [add_comm, conjPow_succ]

theorem conjPow_mul (k : ℕ) (a b : ℂ) : conjPow k (a * b) = conjPow k a * conjPow k b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [conjPow_succ, conjPow_succ, conjPow_succ, ih, map_mul]

theorem norm_conjPow (k : ℕ) (z : ℂ) : ‖conjPow k z‖ = ‖z‖ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [conjPow_succ, Complex.norm_conj, ih]

variable {G : Type*} [AddCommGroup G] [Fintype G]

def cubeSum {s : ℕ} (ω : Fin s → Fin 2) (h : Fin s → G) : G := ∑ i ∈ support ω, h i

def cubeProduct {s : ℕ} (F : (Fin s → Fin 2) → G → ℂ) (x : G) (h : Fin s → G) : ℂ :=
  ∏ ω, conjPow #(support ω) (F ω (x + cubeSum ω h))

def gowersInner (s : ℕ) (F : (Fin s → Fin 2) → G → ℂ) : ℂ := 𝔼 x, 𝔼 h, cubeProduct F x h

def gowersNormPow (s : ℕ) (f : G → ℂ) : ℂ := gowersInner s fun _ => f

def mulDeriv (a : G) (f : G → ℂ) (x : G) : ℂ := f x * conj (f (x + a))

theorem card_support_cons {s : ℕ} (e : Fin 2) (ω : Fin s → Fin 2) :
    #(support (Fin.cons e ω : Fin (s + 1) → Fin 2)) = (if e = 1 then 1 else 0) + #(support ω) := by
  rw [support, support, Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  simp

omit [Fintype G] in
theorem cubeSum_cons {s : ℕ} (e : Fin 2) (ω : Fin s → Fin 2) (a : G) (h : Fin s → G) :
    cubeSum (Fin.cons e ω : Fin (s + 1) → Fin 2) (Fin.cons a h) =
      (if e = 1 then a else 0) + cubeSum ω h := by
  simp [cubeSum, support, Finset.sum_filter, Fin.sum_univ_succ]

theorem prod_cube_succ {s : ℕ} (φ : (Fin (s + 1) → Fin 2) → ℂ) :
    ∏ ω, φ ω = (∏ ω, φ (Fin.cons 0 ω)) * ∏ ω, φ (Fin.cons 1 ω) := by
  rw [← Fintype.prod_equiv (Fin.consEquiv fun _ => Fin 2) (fun p => φ (Fin.cons p.1 p.2)) φ
    (fun _ => rfl), Fintype.prod_prod_type, Fin.prod_univ_two]

omit [Fintype G] in
theorem cubeProduct_cons {s : ℕ} (F : (Fin (s + 1) → Fin 2) → G → ℂ) (x a : G)
    (h : Fin s → G) :
    cubeProduct F x (Fin.cons a h) = cubeProduct (fun ω => F (Fin.cons 0 ω)) x h *
      conj (cubeProduct (fun ω => F (Fin.cons 1 ω)) (x + a) h) := by
  simp only [cubeProduct]
  rw [prod_cube_succ, map_prod]
  congr 1
  · refine Finset.prod_congr rfl fun ω _ => ?_
    rw [card_support_cons, cubeSum_cons]
    simp
  · refine Finset.prod_congr rfl fun ω _ => ?_
    rw [card_support_cons, cubeSum_cons]
    simp [conjPow_one_add, add_assoc]

omit [Fintype G] in
theorem cubeProduct_mul_conj {s : ℕ} (F F' : (Fin s → Fin 2) → G → ℂ) (a x : G)
    (h : Fin s → G) :
    cubeProduct (fun ω y => F ω y * conj (F' ω (y + a))) x h =
      cubeProduct F x h * conj (cubeProduct F' (x + a) h) := by
  simp only [cubeProduct, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ω _ => ?_
  rw [conjPow_mul, conjPow_conj, add_right_comm]

theorem gowersInner_succ (s : ℕ) (F : (Fin (s + 1) → Fin 2) → G → ℂ) :
    gowersInner (s + 1) F = 𝔼 a, gowersInner s
      (fun ω y => F (Fin.cons 0 ω) y * conj (F (Fin.cons 1 ω) (y + a))) := by
  simp only [gowersInner, cubeProduct_mul_conj]
  conv_rhs => rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [expect_fin_cons]
  simp only [cubeProduct_cons]

theorem gowersInner_succ_eq_expect (s : ℕ) (F : (Fin (s + 1) → Fin 2) → G → ℂ) :
    gowersInner (s + 1) F = 𝔼 h : Fin s → G,
      (𝔼 x, cubeProduct (fun ω => F (Fin.cons 0 ω)) x h) *
        conj (𝔼 y, cubeProduct (fun ω => F (Fin.cons 1 ω)) y h) := by
  have h1 : ∀ x : G, 𝔼 h : Fin (s + 1) → G, cubeProduct F x h =
      𝔼 h : Fin s → G, cubeProduct (fun ω => F (Fin.cons 0 ω)) x h *
        𝔼 a, conj (cubeProduct (fun ω => F (Fin.cons 1 ω)) (x + a) h) := by
    intro x
    rw [expect_fin_cons, Finset.expect_comm]
    refine Finset.expect_congr rfl fun h _ => ?_
    rw [Finset.mul_expect]
    exact Finset.expect_congr rfl fun a _ => cubeProduct_cons F x a h
  have h2 : ∀ (x : G) (h : Fin s → G),
      𝔼 a, conj (cubeProduct (fun ω => F (Fin.cons 1 ω)) (x + a) h) =
        conj (𝔼 y, cubeProduct (fun ω => F (Fin.cons 1 ω)) y h) := by
    intro x h
    rw [show conj (𝔼 y, cubeProduct (fun ω => F (Fin.cons 1 ω)) y h) =
        𝔼 y, conj (cubeProduct (fun ω => F (Fin.cons 1 ω)) y h) by
      simp only [Finset.expect_eq_sum_div_card, map_div₀, map_sum, map_natCast]]
    exact Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
  simp only [gowersInner, h1, h2]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun h _ => ?_
  rw [Finset.expect_mul]

theorem gowersNormPow_succ (s : ℕ) (f : G → ℂ) :
    gowersNormPow (s + 1) f = 𝔼 a, gowersNormPow s (mulDeriv a f) := by
  rw [gowersNormPow, gowersInner_succ]
  rfl

omit [Fintype G] in
theorem cubeProduct_fin_zero (F : (Fin 0 → Fin 2) → G → ℂ) (ω : Fin 0 → Fin 2) (x : G)
    (h : Fin 0 → G) : cubeProduct F x h = F ω x := by
  simp [cubeProduct, cubeSum, support, conjPow_zero, Subsingleton.elim _ ω]

theorem gowersNormPow_succ_eq (s : ℕ) (f : G → ℂ) :
    gowersNormPow (s + 1) f =
      ((𝔼 h : Fin s → G, ‖𝔼 x, cubeProduct (fun _ => f) x h‖ ^ 2 : ℝ) : ℂ) := by
  rw [gowersNormPow, gowersInner_succ_eq_expect, Complex.ofReal_expect]
  refine Finset.expect_congr rfl fun h _ => ?_
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

theorem gowersNormPow_eq_re {s : ℕ} (hs : 1 ≤ s) (f : G → ℂ) :
    gowersNormPow s f = ((gowersNormPow s f).re : ℂ) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hs
  rw [gowersNormPow_succ_eq, Complex.ofReal_re]

theorem re_gowersNormPow_nonneg {s : ℕ} (hs : 1 ≤ s) (f : G → ℂ) : 0 ≤ (gowersNormPow s f).re := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hs
  rw [gowersNormPow_succ_eq, Complex.ofReal_re]
  exact Finset.expect_nonneg fun _ _ => sq_nonneg _

theorem norm_gowersNormPow {s : ℕ} (hs : 1 ≤ s) (f : G → ℂ) :
    ‖gowersNormPow s f‖ = (gowersNormPow s f).re := by
  rw [gowersNormPow_eq_re hs, Complex.norm_real, Complex.ofReal_re, Real.norm_eq_abs,
    abs_of_nonneg (re_gowersNormPow_nonneg hs f)]

omit [Fintype G] in
theorem norm_cubeProduct_le_one {s : ℕ} (F : (Fin s → Fin 2) → G → ℂ)
    (hF : ∀ ω x, ‖F ω x‖ ≤ 1) (x : G) (h : Fin s → G) : ‖cubeProduct F x h‖ ≤ 1 :=
  norm_prod_le_one _ _ fun ω _ => by rw [norm_conjPow]; exact hF ω _

end

end B0075
