module

public import B0056.Average
public import B0056.Statements.Main
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace B0056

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

theorem conjPow_mul (k : ℕ) (a b : ℂ) : conjPow k (a * b) = conjPow k a * conjPow k b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [conjPow_succ, conjPow_succ, conjPow_succ, ih, map_mul]

theorem conjPow_prod {ι : Type*} (k : ℕ) (s : Finset ι) (f : ι → ℂ) :
    conjPow k (∏ i ∈ s, f i) = ∏ i ∈ s, conjPow k (f i) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [conjPow_succ, ih, map_prod]

theorem norm_conjPow (k : ℕ) (z : ℂ) : ‖conjPow k z‖ = ‖z‖ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [conjPow_succ, Complex.norm_conj, ih]

theorem conjPow_conjPow (k : ℕ) (z : ℂ) : conjPow k (conjPow k z) = z := by
  induction k with
  | zero => rfl
  | succ k ih => rw [conjPow_succ, conjPow_succ, conjPow_conj, ih, Complex.conj_conj]

variable {G : Type*} [AddCommGroup G] [Fintype G]

def cubeSum {s : ℕ} (ω : Fin s → Bool) (h : Fin s → G) : G := ∑ i, if ω i then h i else 0

def cubeProduct {s : ℕ} (F : (Fin s → Bool) → G → ℂ) (x : G) (h : Fin s → G) : ℂ :=
  ∏ ω, conjPow #{i | ω i} (F ω (x + cubeSum ω h))

def gowersInner (s : ℕ) (F : (Fin s → Bool) → G → ℂ) : ℂ := 𝔼 x, 𝔼 h, cubeProduct F x h

def gowersAvg (s : ℕ) (f : G → ℂ) : ℂ := gowersInner s fun _ => f

def mulDeriv (a : G) (f : G → ℂ) (x : G) : ℂ := f x * conj (f (x + a))

theorem gowersNorm_eq (s : ℕ) (f : G → ℂ) :
    gowersNorm s f = ‖gowersAvg s f‖ ^ ((2 : ℝ) ^ s)⁻¹ := rfl

theorem pow_le_norm_gowersAvg (s : ℕ) (f : G → ℂ) (δ : ℝ) (hδ : 0 < δ)
    (h : δ ≤ gowersNorm s f) : δ ^ 2 ^ s ≤ ‖gowersAvg s f‖ := by
  rw [gowersNorm_eq] at h
  have h2 : ((2 : ℝ) ^ s)⁻¹ = ((2 ^ s : ℕ) : ℝ)⁻¹ := by push_cast; rfl
  rw [h2] at h
  have h3 := pow_le_pow_left₀ hδ.le h (2 ^ s)
  rwa [Real.rpow_inv_natCast_pow (norm_nonneg _) (by positivity)] at h3

theorem card_cons_filter {s : ℕ} (e : Bool) (ω : Fin s → Bool) :
    #{i | (Fin.cons e ω : Fin (s + 1) → Bool) i} = (if e then 1 else 0) + #{i | ω i} := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  simp

omit [Fintype G] in
theorem cubeSum_cons {s : ℕ} (e : Bool) (ω : Fin s → Bool) (a : G) (h : Fin s → G) :
    cubeSum (Fin.cons e ω : Fin (s + 1) → Bool) (Fin.cons a h) =
      (if e then a else 0) + cubeSum ω h := by
  simp [cubeSum, Fin.sum_univ_succ]

theorem prod_cube_succ {s : ℕ} (φ : (Fin (s + 1) → Bool) → ℂ) :
    ∏ ω, φ ω = (∏ ω, φ (Fin.cons false ω)) * ∏ ω, φ (Fin.cons true ω) := by
  rw [← Fintype.prod_equiv (Fin.consEquiv fun _ => Bool) (fun p => φ (Fin.cons p.1 p.2)) φ
    (fun _ => rfl), Fintype.prod_prod_type, Fintype.prod_bool, mul_comm]

omit [Fintype G] in
theorem cubeProduct_cons {s : ℕ} (F : (Fin (s + 1) → Bool) → G → ℂ) (x a : G)
    (h : Fin s → G) :
    cubeProduct F x (Fin.cons a h) = cubeProduct (fun ω => F (Fin.cons false ω)) x h *
      conj (cubeProduct (fun ω => F (Fin.cons true ω)) (x + a) h) := by
  simp only [cubeProduct]
  rw [prod_cube_succ, map_prod]
  congr 1
  · refine Finset.prod_congr rfl fun ω _ => ?_
    rw [card_cons_filter, cubeSum_cons]
    simp
  · refine Finset.prod_congr rfl fun ω _ => ?_
    simp only [card_cons_filter, cubeSum_cons, ↓reduceIte]
    rw [add_comm 1, conjPow_succ, add_assoc]

omit [Fintype G] in
theorem cubeProduct_mul_conj {s : ℕ} (F F' : (Fin s → Bool) → G → ℂ) (a x : G)
    (h : Fin s → G) :
    cubeProduct (fun ω y => F ω y * conj (F' ω (y + a))) x h =
      cubeProduct F x h * conj (cubeProduct F' (x + a) h) := by
  simp only [cubeProduct, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ω _ => ?_
  rw [conjPow_mul, conjPow_conj, add_right_comm]

theorem gowersInner_succ (s : ℕ) (F : (Fin (s + 1) → Bool) → G → ℂ) :
    gowersInner (s + 1) F = 𝔼 a, gowersInner s
      (fun ω y => F (Fin.cons false ω) y * conj (F (Fin.cons true ω) (y + a))) := by
  simp only [gowersInner, cubeProduct_mul_conj]
  conv_rhs => rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [expect_fin_cons]
  simp only [cubeProduct_cons]

theorem gowersInner_succ_eq_expect (s : ℕ) (F : (Fin (s + 1) → Bool) → G → ℂ) :
    gowersInner (s + 1) F = 𝔼 h : Fin s → G,
      (𝔼 x, cubeProduct (fun ω => F (Fin.cons false ω)) x h) *
        conj (𝔼 y, cubeProduct (fun ω => F (Fin.cons true ω)) y h) := by
  have h1 : ∀ x : G, 𝔼 h : Fin (s + 1) → G, cubeProduct F x h =
      𝔼 h : Fin s → G, cubeProduct (fun ω => F (Fin.cons false ω)) x h *
        𝔼 a, conj (cubeProduct (fun ω => F (Fin.cons true ω)) (x + a) h) := by
    intro x
    rw [expect_fin_cons, Finset.expect_comm]
    refine Finset.expect_congr rfl fun h _ => ?_
    rw [Finset.mul_expect]
    exact Finset.expect_congr rfl fun a _ => cubeProduct_cons F x a h
  have h2 : ∀ (x : G) (h : Fin s → G),
      𝔼 a, conj (cubeProduct (fun ω => F (Fin.cons true ω)) (x + a) h) =
        conj (𝔼 y, cubeProduct (fun ω => F (Fin.cons true ω)) y h) := by
    intro x h
    rw [conj_expect]
    exact Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
  simp only [gowersInner, h1, h2]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun h _ => ?_
  rw [Finset.expect_mul]

theorem gowersAvg_succ (s : ℕ) (f : G → ℂ) :
    gowersAvg (s + 1) f = 𝔼 a, gowersAvg s (mulDeriv a f) := by
  rw [gowersAvg, gowersInner_succ]
  rfl

omit [Fintype G] in
theorem cubeProduct_fin_zero (F : (Fin 0 → Bool) → G → ℂ) (ω : Fin 0 → Bool) (x : G)
    (h : Fin 0 → G) : cubeProduct F x h = F ω x := by
  simp [cubeProduct, cubeSum, conjPow_zero, Subsingleton.elim _ ω]

theorem gowersAvg_zero (f : G → ℂ) : gowersAvg 0 f = 𝔼 x, f x := by
  simp only [gowersAvg, gowersInner, cubeProduct_fin_zero _ (fun i => i.elim0),
    Fintype.expect_const]

theorem gowersAvg_succ_eq (s : ℕ) (f : G → ℂ) :
    gowersAvg (s + 1) f =
      ((𝔼 h : Fin s → G, ‖𝔼 x, cubeProduct (fun _ => f) x h‖ ^ 2 : ℝ) : ℂ) := by
  rw [gowersAvg, gowersInner_succ_eq_expect, Complex.ofReal_expect]
  refine Finset.expect_congr rfl fun h _ => ?_
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

theorem gowersAvg_one (f : G → ℂ) : gowersAvg 1 f = ((‖𝔼 x, f x‖ ^ 2 : ℝ) : ℂ) := by
  rw [gowersAvg_succ_eq]
  simp only [cubeProduct_fin_zero _ (fun i => i.elim0), Fintype.expect_const]

theorem re_gowersAvg_nonneg {s : ℕ} (hs : 1 ≤ s) (f : G → ℂ) : 0 ≤ (gowersAvg s f).re := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hs
  rw [gowersAvg_succ_eq, Complex.ofReal_re]
  exact Finset.expect_nonneg fun _ _ => sq_nonneg _

theorem norm_gowersAvg {s : ℕ} (hs : 1 ≤ s) (f : G → ℂ) :
    ‖gowersAvg s f‖ = (gowersAvg s f).re := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hs
  rw [gowersAvg_succ_eq, Complex.norm_real, Complex.ofReal_re, Real.norm_eq_abs,
    abs_of_nonneg (Finset.expect_nonneg fun _ _ => sq_nonneg _)]

omit [Fintype G] in
theorem norm_cubeProduct_le_one {s : ℕ} (F : (Fin s → Bool) → G → ℂ)
    (hF : ∀ ω x, ‖F ω x‖ ≤ 1) (x : G) (h : Fin s → G) : ‖cubeProduct F x h‖ ≤ 1 :=
  norm_prod_le_one _ _ fun ω _ => by rw [norm_conjPow]; exact hF ω _

theorem norm_gowersInner_le_one {s : ℕ} (F : (Fin s → Bool) → G → ℂ)
    (hF : ∀ ω x, ‖F ω x‖ ≤ 1) : ‖gowersInner s F‖ ≤ 1 :=
  norm_expect_le_one _ fun x => norm_expect_le_one _ fun h => norm_cubeProduct_le_one F hF x h

theorem norm_gowersAvg_le_one {s : ℕ} (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖gowersAvg s f‖ ≤ 1 :=
  norm_gowersInner_le_one _ fun _ => hf

theorem gowersAvg_conj (s : ℕ) (f : G → ℂ) :
    gowersAvg s (fun x => conj (f x)) = conj (gowersAvg s f) := by
  simp only [gowersAvg, gowersInner, conj_expect, cubeProduct, map_prod, conjPow_conj]

theorem norm_gowersAvg_conjPow (s k : ℕ) (f : G → ℂ) :
    ‖gowersAvg s (fun x => conjPow k (f x))‖ = ‖gowersAvg s f‖ := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [conjPow_succ, gowersAvg_conj, Complex.norm_conj, ih]

omit [Fintype G] in
theorem mulDeriv_comm (a b : G) (f : G → ℂ) :
    mulDeriv a (mulDeriv b f) = mulDeriv b (mulDeriv a f) := by
  funext x
  simp only [mulDeriv, map_mul, Complex.conj_conj, add_right_comm x a b]
  ring

omit [Fintype G] in
theorem norm_mulDeriv_le_one (a : G) (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (x : G) :
    ‖mulDeriv a f x‖ ≤ 1 := by
  rw [mulDeriv]
  exact norm_mul_conj_le_one (hf _) (hf _)

theorem gowersAvg_mulDeriv (s : ℕ) (a : G) (f : G → ℂ) :
    gowersAvg s (mulDeriv a f) = 𝔼 h : Fin s → G, 𝔼 x,
      cubeProduct (fun _ => f) x h * conj (cubeProduct (fun _ => f) (x + a) h) := by
  rw [gowersAvg, gowersInner, Finset.expect_comm]
  refine Finset.expect_congr rfl fun h _ => Finset.expect_congr rfl fun x _ => ?_
  exact cubeProduct_mul_conj (fun _ => f) (fun _ => f) a x h

end

end B0056
