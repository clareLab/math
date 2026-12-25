module

public import SelbergOrthogonality.DensityUpper.FirstTerm
public import SelbergOrthogonality.DensityUpper.Musq.Main

@[expose] public section

noncomputable section
open Real Filter Set MeasureTheory Complex ArithmeticFunction
namespace Selberg

def absC (f : Coeff) : Coeff := ⟨fun n => ((‖f n‖ : ℝ) : ℂ), by simp⟩

def NR (F : Coeff) : Prop := ∀ n, F n = ((‖F n‖ : ℝ) : ℂ)

theorem absC_apply (f : Coeff) (n : ℕ) : absC f n = ((‖f n‖ : ℝ) : ℂ) := rfl

theorem norm_absC (f : Coeff) (n : ℕ) : ‖absC f n‖ = ‖f n‖ := by
  rw [absC_apply, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]

theorem NR_absC (f : Coeff) : NR (absC f) := fun n => by rw [norm_absC, absC_apply]

theorem NR_one : NR (1 : Coeff) := fun n => by
  by_cases h : n = 1
  · subst h; simp
  · simp [ArithmeticFunction.one_apply_ne h]

theorem NR.mul_eq {F G : Coeff} (hF : NR F) (hG : NR G) (n : ℕ) :
    (F * G) n = ((∑ x ∈ n.divisorsAntidiagonal, ‖F x.1‖ * ‖G x.2‖ : ℝ) : ℂ) := by
  rw [ArithmeticFunction.mul_apply]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← hF x.1, ← hG x.2]

theorem NR.mul {F G : Coeff} (hF : NR F) (hG : NR G) : NR (F * G) := fun n => by
  rw [hF.mul_eq hG n, Complex.norm_real, Real.norm_of_nonneg
    (Finset.sum_nonneg fun x _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]

theorem NR.pow {F : Coeff} (hF : NR F) : ∀ k : ℕ, NR (F ^ k)
  | 0 => by rw [pow_zero]; exact NR_one
  | k + 1 => by rw [pow_succ]; exact (hF.pow k).mul hF

theorem maj_mul {f g F G : Coeff} (hF : NR F) (hG : NR G) (hf : ∀ n, ‖f n‖ ≤ ‖F n‖)
    (hg : ∀ n, ‖g n‖ ≤ ‖G n‖) (n : ℕ) : ‖(f * g) n‖ ≤ ‖(F * G) n‖ := by
  rw [hF.mul_eq hG n, Complex.norm_real, Real.norm_of_nonneg
    (Finset.sum_nonneg fun x _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    ArithmeticFunction.mul_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [norm_mul]
  exact mul_le_mul (hf x.1) (hg x.2) (norm_nonneg _) (norm_nonneg _)

theorem maj_pow {f F : Coeff} (hF : NR F) (hf : ∀ n, ‖f n‖ ≤ ‖F n‖) :
    ∀ k : ℕ, ∀ n, ‖(f ^ k) n‖ ≤ ‖(F ^ k) n‖
  | 0 => fun n => by rw [pow_zero, pow_zero]
  | k + 1 => fun n => by
    rw [pow_succ, pow_succ]
    exact maj_mul (hF.pow k) hF (maj_pow hF hf k) hf n

theorem lseriesSummable_of_support {f : ℕ → ℂ} {N : ℕ} (hf : ∀ n, N ≤ n → f n = 0) (s : ℂ) :
    LSeriesSummable f s := by
  apply summable_of_ne_finset_zero (s := Finset.range N)
  intro n hn
  rw [Finset.mem_range, not_lt] at hn
  rw [LSeries.term_def, hf n hn]
  simp

theorem mul_support_bound {f g : Coeff} {N₁ N₂ : ℕ} (hf : ∀ n, N₁ ≤ n → f n = 0)
    (hg : ∀ n, N₂ ≤ n → g n = 0) : ∀ n, N₁ * N₂ ≤ n → (f * g) n = 0 := by
  intro n hn
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro x hx
  rw [Nat.mem_divisorsAntidiagonal] at hx
  by_cases h1 : N₁ ≤ x.1
  · rw [hf _ h1, zero_mul]
  by_cases h2 : N₂ ≤ x.2
  · rw [hg _ h2, mul_zero]
  exfalso
  push Not at h1 h2
  have : x.1 * x.2 < N₁ * N₂ := by
    calc x.1 * x.2 ≤ x.1 * N₂ := Nat.mul_le_mul_left _ h2.le
      _ < N₁ * N₂ := by
        apply Nat.mul_lt_mul_of_pos_right h1
        omega
  omega

theorem lseries_mul_of_support {f g : Coeff} {N₁ N₂ : ℕ} (hf : ∀ n, N₁ ≤ n → f n = 0)
    (hg : ∀ n, N₂ ≤ n → g n = 0) (s : ℂ) :
    LSeries ⇑(f * g) s = LSeries ⇑f s * LSeries ⇑g s :=
  LSeries_mul' (lseriesSummable_of_support hf s) (lseriesSummable_of_support hg s)

theorem lseries_one (s : ℂ) : LSeries ⇑(1 : Coeff) s = 1 := by
  rw [lseries_eq_sum (N := 2) (fun n hn => ArithmeticFunction.one_apply_ne (show n ≠ 1 by omega)) s]
  simp [Finset.sum_range_succ, LSeries.term_def]

theorem pow_support_bound {f : Coeff} {N : ℕ} (hf : ∀ n, N ≤ n → f n = 0) :
    ∀ k : ℕ, ∀ n, 2 * (N + 2) ^ k ≤ n → (f ^ k) n = 0
  | 0 => fun n hn => by
    rw [pow_zero]; exact ArithmeticFunction.one_apply_ne (show n ≠ 1 by simp at hn; omega)
  | k + 1 => fun n hn => by
    rw [pow_succ]
    apply mul_support_bound (N₁ := 2 * (N + 2) ^ k) (N₂ := N) (pow_support_bound hf k) hf
    calc 2 * (N + 2) ^ k * N ≤ 2 * (N + 2) ^ k * (N + 2) := by
          apply Nat.mul_le_mul_left; omega
      _ = 2 * (N + 2) ^ (k + 1) := by ring
      _ ≤ n := hn

theorem lseries_pow_of_support {f : Coeff} {N : ℕ} (hf : ∀ n, N ≤ n → f n = 0) (s : ℂ) :
    ∀ k : ℕ, LSeries ⇑(f ^ k) s = LSeries ⇑f s ^ k
  | 0 => by rw [pow_zero, pow_zero, lseries_one]
  | k + 1 => by
    rw [pow_succ, pow_succ, lseries_mul_of_support (pow_support_bound hf k) hf,
      lseries_pow_of_support hf s k]

end Selberg
