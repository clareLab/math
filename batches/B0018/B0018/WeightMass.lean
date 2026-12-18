module

public import B0018.MeanSquare
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0018
open Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.Moebius

def harmonic (D : ℕ) := ∑ d ∈ Icc 1 D, (1:ℚ)/d

theorem sum_inv_sq_le (D : ℕ) : ∑ d ∈ Icc 1 D, (1:ℚ)/(d:ℚ)^2 ≤ 2 := by
  suffices ∀ n : ℕ, (∑ d ∈ Icc 1 (n+1), (1:ℚ)/(d:ℚ)^2) + 1/((n:ℚ)+1) ≤ 2 by
    cases D with
    | zero => simp
    | succ n => exact (le_add_of_nonneg_right (by positivity)).trans (this n)
  intro n
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1+1)]
    push_cast
    have le : 1/((n:ℚ)+1+1)^2 + 1/((n:ℚ)+1+1) ≤ 1/((n:ℚ)+1) := by
      field_simp
      linarith
    linarith

private theorem remove_squares (D : ℕ) : harmonic D ≤ 2 * mass D := by
  let v (p : Pair) : ℚ := ((μ p.1 : ℚ)^2 / p.1) * (1/(p.2:ℚ)^2)
  have pick (n) (hn : n ∈ Icc 1 D) : ∃ p ∈ Icc 1 D ×ˢ Icc 1 D,
      p.2^2*p.1 = n ∧ (1:ℚ)/n ≤ v p := by
    obtain ⟨lo, hi⟩ := mem_Icc.mp hn
    obtain ⟨a, b, ha, hb, eq, free⟩ := Nat.sq_mul_squarefree_of_pos lo
    have pa := Nat.pow_pos (n := 2) hb
    have al := (Nat.le_mul_of_pos_left a pa).trans (eq.trans_le hi)
    have bl := (Nat.le_self_pow (by decide : 2 ≠ 0) b).trans
      ((Nat.le_mul_of_pos_right _ ha).trans (eq.trans_le hi))
    have unit : (μ a : ℚ)^2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree free
    refine ⟨(a, b), mem_product.mpr ⟨mem_Icc.mpr ⟨ha, al⟩, mem_Icc.mpr ⟨hb, bl⟩⟩, eq, ?_⟩
    rw [← eq]
    simp only [v, unit, Nat.cast_mul, Nat.cast_pow]
    exact le_of_eq (by ring)
  choose! f hf eq le using pick
  have inj : Set.InjOn f (↑(Icc 1 D)) :=
    fun m hm n hn same => (eq m hm).symm.trans ((congrArg (fun p : Pair => p.2^2*p.1) same).trans
      (eq n hn))
  have pos : 0 ≤ mass D := sum_nonneg fun _ _ => by positivity
  calc
    _ ≤ ∑ p ∈ Icc 1 D ×ˢ Icc 1 D, v p := by
      exact sum_le_sum_of_injOn f inj (image_subset_iff.mpr hf) le
        fun _ _ _ => by unfold v; positivity
    _ = mass D * ∑ d ∈ Icc 1 D, (1:ℚ)/(d:ℚ)^2 := by
      rw [sum_product, mass, sum_mul_sum]
    _ ≤ _ := by rw [mul_comm 2]; exact mul_le_mul_of_nonneg_left (sum_inv_sq_le D) pos

theorem dyadic_mass (h : ℕ) : (h:ℚ) + 2 ≤ 2 * harmonic (2^h) := by
  induction h with
  | zero => norm_num [harmonic]
  | succ h ih =>
    set m := 2^h
    have mp : 0 < m := Nat.pow_pos (by decide)
    have eq : Icc 1 (m*2) = Icc 1 m ∪ Ioc m (m*2) := by
      ext k
      simp only [mem_Icc, mem_Ioc, mem_union]
      omega
    have dis : Disjoint (Icc 1 m) (Ioc m (m*2)) :=
      disjoint_left.mpr fun _ a b => (mem_Ioc.mp b).1.not_ge (mem_Icc.mp a).2
    have part : (1:ℚ)/2 ≤ ∑ d ∈ Ioc m (m*2), (1:ℚ)/d := by
      have pos : (0:ℚ) < m := by exact_mod_cast mp
      calc
        _ = ∑ _ ∈ Ioc m (m*2), (1:ℚ)/((m:ℚ)*2) := by
          rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, show m*2-m = m by omega]
          field_simp
        _ ≤ _ := sum_le_sum fun d hd =>
          one_div_le_one_div_of_le (by exact_mod_cast mp.trans (mem_Ioc.mp hd).1)
            (by exact_mod_cast (mem_Ioc.mp hd).2)
    rw [pow_succ, harmonic, eq, sum_union dis]
    unfold harmonic at ih
    push_cast
    linarith

theorem mass_large (h : ℕ) : (h:ℚ)+2 ≤ 4 * mass (2^h) := by
  linarith [dyadic_mass h, remove_squares (2^h)]

theorem mass_one {D : ℕ} (pos : 1 ≤ D) : 1 ≤ mass D := by
  have h := single_le_sum (s := Icc 1 D) (f := fun t => (μ t : ℚ)^2 / t)
    (fun _ _ => by positivity) (mem_Icc.mpr ⟨le_rfl, pos⟩ : 1 ∈ Icc 1 D)
  simpa [mass] using h

end B0018
