module

public import B0165.Ingleton.Kernel
public import B0165.Information.Quantile

@[expose] public section

namespace B0165

open Finset Real Classical

noncomputable section

variable {Ω L R T : Type} [Fintype Ω] [Fintype L] [Fintype R] [Fintype T]

def classMass (μ : Ω → ℝ) (B : Ω → T) {V : Type} (Z : Ω → V) (k : ℕ) (C : Finset ℝ)
    (φ : ℝ → ℝ) (n : ℕ) (z : V) : ℝ :=
  ∑ p : T × Fin (8 * k + 1), condProb μ B Z p.1 z / (8 * k + 1) *
    (if intervalIndex C (φ (kernelValue μ B Z k z p.1 p.2)) = 2 * n then 1 else 0)

theorem kernelProb_eq {V : Type} (μ : Ω → ℝ) (B : Ω → T) (Z : Ω → V) (k : ℕ) (z : V)
    (lo hi : ℝ) : kernelProb μ B Z k z lo hi = ∑ p : T × Fin (8 * k + 1),
      condProb μ B Z p.1 z / (8 * k + 1) *
        (if lo ≤ kernelValue μ B Z k z p.1 p.2 ∧ kernelValue μ B Z k z p.1 p.2 ≤ hi then 1
          else 0) := by
  rw [kernelProb, Fintype.sum_prod_type]

theorem classMass_nonneg {V : Type} {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (B : Ω → T) (Z : Ω → V)
    (k : ℕ) (C : Finset ℝ) (φ : ℝ → ℝ) (n : ℕ) (z : V) : 0 ≤ classMass μ B Z k C φ n z := by
  refine sum_nonneg fun p _ => mul_nonneg (div_nonneg (condProb_nonneg hμ _ _ _ _)
    (by positivity)) ?_
  split_ifs <;> norm_num

theorem sum_range_indicator_le (C : Finset ℝ) (v : ℝ) (N : ℕ) :
    ∑ n ∈ range N, (if intervalIndex C v = 2 * n then (1 : ℝ) else 0) ≤ 1 := by
  rw [sum_boole]
  have : ((range N).filter (fun n => intervalIndex C v = 2 * n)).card ≤ 1 := by
    refine card_le_one.2 fun a ha b hb => ?_
    simp only [mem_filter] at ha hb
    omega
  exact_mod_cast this

theorem sum_classMass_le {V : Type} [Fintype V] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (B : Ω → T)
    (Z : Ω → V) (k : ℕ) (C : Finset ℝ) (φ : ℝ → ℝ) (N : ℕ) (z : V) :
    ∑ n ∈ range N, classMass μ B Z k C φ n z ≤ 1 := by
  unfold classMass
  rw [sum_comm]
  calc ∑ p : T × Fin (8 * k + 1), ∑ n ∈ range N, condProb μ B Z p.1 z / (8 * k + 1) *
        (if intervalIndex C (φ (kernelValue μ B Z k z p.1 p.2)) = 2 * n then 1 else 0)
      ≤ ∑ p : T × Fin (8 * k + 1), condProb μ B Z p.1 z / (8 * k + 1) := by
        refine sum_le_sum fun p _ => ?_
        rw [← mul_sum]
        have := sum_range_indicator_le C (φ (kernelValue μ B Z k z p.1 p.2)) N
        have h0 : 0 ≤ condProb μ B Z p.1 z / (8 * k + 1) :=
          div_nonneg (condProb_nonneg hμ _ _ _ _) (by positivity)
        nlinarith
    _ = ∑ β, condProb μ B Z β z := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun β _ => ?_
        dsimp only
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        have : (8 * (k : ℝ) + 1) ≠ 0 := by positivity
        push_cast
        field_simp
    _ ≤ 1 := sum_condProb_le_one hμ B Z z

theorem classMass_le_one {V : Type} [Fintype V] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (B : Ω → T)
    (Z : Ω → V) (k : ℕ) (C : Finset ℝ) (φ : ℝ → ℝ) (n : ℕ) (z : V) :
    classMass μ B Z k C φ n z ≤ 1 := by
  have h := sum_classMass_le hμ B Z k C φ (n + 1) z
  rw [sum_range_succ] at h
  have : 0 ≤ ∑ m ∈ range n, classMass μ B Z k C φ m z :=
    sum_nonneg fun m _ => classMass_nonneg hμ B Z k C φ m z
  linarith

omit [Fintype L] [Fintype R] in
theorem kernelProb_mul_le {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (B : Ω → T) (X : Ω → L)
    (Y : Ω → R) (k : ℕ) (C : Finset ℝ) (q : ℝ) (x : L) (y : R) (lox hix loy hiy : ℝ)
    (hsame : ∀ U V, lox ≤ U → U ≤ hix → loy ≤ V → V ≤ hiy →
      ∃ n ∈ range (C.card + 1), intervalIndex C U = 2 * n ∧ intervalIndex C (q - V) = 2 * n) :
    kernelProb μ B X k x lox hix * kernelProb μ B Y k y loy hiy ≤
      ∑ n ∈ range (C.card + 1), classMass μ B X k C id n x *
        classMass μ B Y k C (fun v => q - v) n y := by
  rw [kernelProb_eq, kernelProb_eq, sum_mul_sum]
  unfold classMass
  simp only [sum_mul_sum]
  rw [sum_comm (s := range (C.card + 1))]
  refine sum_le_sum fun p _ => ?_
  rw [sum_comm (s := range (C.card + 1))]
  refine sum_le_sum fun p' _ => ?_
  have ha := div_nonneg (condProb_nonneg hμ B X p.1 x) (by positivity : (0 : ℝ) ≤ 8 * k + 1)
  have hb := div_nonneg (condProb_nonneg hμ B Y p'.1 y) (by positivity : (0 : ℝ) ≤ 8 * k + 1)
  by_cases h1 : lox ≤ kernelValue μ B X k x p.1 p.2 ∧ kernelValue μ B X k x p.1 p.2 ≤ hix
  · by_cases h2 : loy ≤ kernelValue μ B Y k y p'.1 p'.2 ∧ kernelValue μ B Y k y p'.1 p'.2 ≤ hiy
    · obtain ⟨n, hn, e1, e2⟩ := hsame _ _ h1.1 h1.2 h2.1 h2.2
      rw [ite_eq_left h1, ite_eq_left h2]
      refine le_trans ?_ (single_le_sum (f := fun n => condProb μ B X p.1 x / (8 * k + 1) *
        (if intervalIndex C (id (kernelValue μ B X k x p.1 p.2)) = 2 * n then 1 else 0) *
        (condProb μ B Y p'.1 y / (8 * k + 1) *
          (if intervalIndex C ((fun v => q - v) (kernelValue μ B Y k y p'.1 p'.2)) = 2 * n
            then 1 else 0))) (fun n _ => ?_) hn)
      · simp only [id, e1, e2, ite_true]; exact le_rfl
      · refine mul_nonneg (mul_nonneg ha ?_) (mul_nonneg hb ?_) <;> split_ifs <;> norm_num
    · rw [ite_eq_right h2, mul_zero, mul_zero]
      refine sum_nonneg fun n _ => mul_nonneg (mul_nonneg ha ?_) (mul_nonneg hb ?_) <;>
        split_ifs <;> norm_num
  · rw [ite_eq_right h1, mul_zero, zero_mul]
    refine sum_nonneg fun n _ => mul_nonneg (mul_nonneg ha ?_) (mul_nonneg hb ?_) <;>
      split_ifs <;> norm_num

theorem exists_same_class (C : Finset ℝ) {s t : ℝ} (hst : s ≤ t)
    (h : ∀ r ∈ C, ¬ (s ≤ r ∧ r ≤ t)) :
    ∃ n ∈ range (C.card + 1), intervalIndex C t = 2 * n ∧ intervalIndex C s = 2 * n := by
  have h' : ∀ r ∈ C, r < s ∨ t < r := fun r hr => by
    by_contra hc
    simp only [not_or, not_lt] at hc
    exact h r hr ⟨hc.1, hc.2⟩
  obtain ⟨e1, e2⟩ := intervalIndex_eq_of_forall C hst h'
  exact ⟨(C.filter (· < s)).card, mem_range.2 (Nat.lt_succ_of_le (card_filter_le _ _)), e2, e1⟩

end

end B0165
