module

public import B0198.Arithmetic.RayLimit
public import Mathlib.NumberTheory.Harmonic.Bounds

@[expose] public section

namespace B0198.Arithmetic

open Finset NumberField Filter
open scoped Classical Topology

variable {K : Type*} [Field K] [NumberField K]

noncomputable def idealSublevel (P : IntegralIdeal K → Prop) (n : ℕ) :=
  (idealsUpTo K n).filter P

noncomputable def idealHarmonic (P : IntegralIdeal K → Prop) (n : ℕ) :=
  ∑ I ∈ idealSublevel P n, (idealNorm I)⁻¹

theorem mem_idealSublevel (P : IntegralIdeal K → Prop) (n : ℕ) (I : IntegralIdeal K) :
    I ∈ idealSublevel P n ↔ Ideal.absNorm I.val ≤ n ∧ P I := by
  rw [idealSublevel, mem_filter, mem_idealsUpTo (Nat.cast_nonneg n), idealNorm, Nat.cast_le]

theorem idealHarmonic_step (P : IntegralIdeal K → Prop) (n : ℕ) :
    idealHarmonic P (n+1) - (idealSublevel P (n+1)).card / ((n : ℝ) + 1) =
      idealHarmonic P n - (idealSublevel P n).card / ((n : ℝ) + 1) := by
  have h : idealSublevel P n ⊆ idealSublevel P (n+1) := by
    intro I hi
    rw [mem_idealSublevel] at hi ⊢
    exact ⟨Nat.le_succ_of_le hi.1, hi.2⟩
  let f (I : IntegralIdeal K) := (idealNorm I)⁻¹ - ((n : ℝ) + 1)⁻¹
  have he : ∑ I ∈ idealSublevel P n, f I = ∑ I ∈ idealSublevel P (n+1), f I := by
    refine sum_subset h fun I hi hh => ?_
    rw [mem_idealSublevel] at hi hh
    have hu : Ideal.absNorm I.val = n + 1 :=
      le_antisymm hi.1 (Nat.succ_le_of_lt (not_le.mp fun hn => hh ⟨hn, hi.2⟩))
    simp [f, idealNorm, hu]
  simpa only [f, sum_sub_distrib, sum_const, nsmul_eq_mul, idealHarmonic, div_eq_mul_inv]
    using he.symm

theorem idealHarmonic_bounds (P : IntegralIdeal K → Prop) (a b : ℝ)
    (hl : ∀ n : ℕ, a * n ≤ (idealSublevel P n).card)
    (hu : ∀ n : ℕ, ((idealSublevel P n).card : ℝ) ≤ b * n) (n : ℕ) :
    a * (harmonic n : ℝ) ≤ idealHarmonic P n ∧ idealHarmonic P n ≤ b * (harmonic n : ℝ) := by
  have hz : idealSublevel P 0 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro I h
    exact (Ideal.absNorm_pos_of_nonZeroDivisors I).not_ge ((mem_idealSublevel _ _ _).mp h).1
  have he (m : ℕ) :
      a * ((harmonic (m+1) : ℝ) - 1) ≤
        idealHarmonic P m - (idealSublevel P m).card / (m + 1 : ℝ) ∧
      idealHarmonic P m - (idealSublevel P m).card / (m + 1 : ℝ) ≤
        b * ((harmonic (m+1) : ℝ) - 1) := by
    induction m with
    | zero => simp [idealHarmonic, hz]
    | succ m ih =>
      rw [harmonic_succ (m+1), Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_succ,
        Nat.cast_succ]
      have ht := idealHarmonic_step P m
      have ha := hl (m+1)
      have hb := hu (m+1)
      rw [Nat.cast_succ] at ha hb
      let c : ℝ := (idealSublevel P (m+1)).card
      have hp : (0 : ℝ) < m + 1 := by positivity
      have hq : (0 : ℝ) < m + 1 + 1 := by positivity
      have ht' : idealHarmonic P (m+1) - c / (m + 1 + 1 : ℝ) =
          idealHarmonic P m - (idealSublevel P m).card / (m + 1 : ℝ) +
            c / (m + 1 : ℝ) * ((m : ℝ) + 1 + 1)⁻¹ := by
        rw [← ht]
        unfold c
        field_simp
        ring
      rw [ht']
      have ha' : a ≤ c / (m + 1 : ℝ) := (le_div_iff₀ hp).mpr ha
      have hb' : c / (m + 1 : ℝ) ≤ b := (div_le_iff₀ hp).mpr hb
      rw [add_sub_right_comm, mul_add, mul_add]
      exact ⟨add_le_add ih.1 (mul_le_mul_of_nonneg_right ha' (inv_pos.mpr hq).le),
        add_le_add ih.2 (mul_le_mul_of_nonneg_right hb' (inv_pos.mpr hq).le)⟩
  cases n with
  | zero => simp [idealHarmonic, hz]
  | succ n =>
    have hp : (0 : ℝ) < n + 1 := by positivity
    have ha := hl (n+1)
    have hb := hu (n+1)
    rw [Nat.cast_succ] at ha hb
    have h := idealHarmonic_step P n
    have ha' := (le_div_iff₀ hp).mpr ha
    have hb' := (div_le_iff₀ hp).mpr hb
    constructor <;> linarith [(he n).1, (he n).2]

end B0198.Arithmetic
