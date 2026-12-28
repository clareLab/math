module

public import B0173.Classification.Bounds
public import B0173.Comparison.FieldRestriction
public import B0118.Comparison.InterchangeComparison
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace B0173

open B0167

open Finset Matrix B0118

noncomputable section

variable {n : ℕ}

theorem isHermitian_laplacian {v : Matrix (Fin n) (Fin n) ℝ} (hv : v.IsSymm) :
    (laplacian v).IsHermitian := by
  unfold laplacian
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, diagonal_transpose,
    hv.eq]

theorem posSemidef_of_dirichletEnergy_le {u w : Matrix (Fin n) (Fin n) ℝ} (hu : IsWeight u)
    (hw : IsWeight w) (h : ∀ g, dirichletEnergy u g ≤ dirichletEnergy w g) :
    (laplacian w - laplacian u).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    ((isHermitian_laplacian hw.1).sub (isHermitian_laplacian hu.1)) fun x => ?_
  simp only [star_trivial]
  rw [sub_mulVec, dotProduct_sub, dotProduct_laplacian_mulVec w hw.1,
    dotProduct_laplacian_mulVec u hu.1]
  linarith [h x]

theorem weightedPairSum_biasedEnergy_nonneg {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w)
    (s : Fin n → ℝ) (ψ : (Fin n → Fin 2) → ℂ) : 0 ≤ weightedPairSum w (biasedEnergy s ψ) :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (hw.2.2 i j) (biasedEnergy_nonneg s ψ i j)

theorem FieldComparison.mono {s : Fin n → ℝ} {C C' : ℝ} (h : FieldComparison s C)
    (hC : C ≤ C') : FieldComparison s C' := fun u w hu hw huw ψ =>
  (h u w hu hw huw ψ).trans
    (mul_le_mul_of_nonneg_right hC (weightedPairSum_biasedEnergy_nonneg hw s ψ))

theorem fieldComparison_one : FieldComparison (fun _ : Fin n => (1 : ℝ)) 146 := by
  intro u w hu hw huw ψ
  have e : biasedEnergy (fun _ : Fin n => (1 : ℝ)) ψ = swapEnergy 2 ψ :=
    funext fun i => funext fun j => biasedEnergy_one ψ i j
  rw [e]
  exact sum_mul_swapEnergy_le (kronReductionInequality 2) (by norm_num) hu hw
    (posSemidef_of_dirichletEnergy_le hu hw huw) ψ

def fieldPower (s : Fin n → ℝ) (N m : ℕ) : Fin n → ℝ :=
  fun x => Real.exp (m * Real.log (s x) / N)

theorem fieldPower_zero (s : Fin n → ℝ) (N : ℕ) : fieldPower s N 0 = fun _ => 1 := by
  funext x
  simp [fieldPower]

theorem fieldPower_self {s : Fin n → ℝ} (hs : ∀ x, 0 < s x) {N : ℕ} (hN : (0 : ℝ) < N) :
    fieldPower s N N = s := by
  funext x
  simp only [fieldPower]
  rw [mul_div_cancel_left₀ _ hN.ne', Real.exp_log (hs x)]

theorem fieldPower_succ (s : Fin n → ℝ) (N m : ℕ) :
    fieldPower s N (m + 1) = fieldPower s N m * fieldPower s N 1 := by
  funext x
  simp only [fieldPower, Pi.mul_apply]
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem fieldComparison_of_le {K : ℝ} (hK : 1 ≤ K) (s : Fin n → ℝ)
    (hs : ∀ i, 1 ≤ s i ∧ s i ≤ K) : FieldComparison s (comparisonConstant K) := by
  rcases eq_or_lt_of_le hK with h1 | h1
  · subst h1
    have e : s = fun _ => 1 := funext fun i => le_antisymm (hs i).2 (hs i).1
    subst e
    have e2 : comparisonConstant 1 = 164 := by simp [comparisonConstant]
    rw [e2]
    exact fieldComparison_one.mono (by norm_num)
  have hL : 0 < Real.log K := Real.log_pos h1
  have hK6 : 1 ≤ K ^ 6 := one_le_pow₀ hK
  have hK26 : K ^ 2 ≤ K ^ 6 := pow_le_pow_right₀ hK (by norm_num)
  have hNge : 64 * K ^ 6 * Real.log K ≤ (⌈64 * K ^ 6 * Real.log K⌉₊ : ℝ) := Nat.le_ceil _
  have hNpos : (0 : ℝ) < (⌈64 * K ^ 6 * Real.log K⌉₊ : ℝ) :=
    lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) (pow_pos (by linarith) 6)) hL) hNge
  have hspos : ∀ x, 0 < s x := fun x => by linarith [(hs x).1]
  have hls : ∀ x, 0 ≤ Real.log (s x) ∧ Real.log (s x) ≤ Real.log K := fun x =>
    ⟨Real.log_nonneg (hs x).1, Real.log_le_log (hspos x) (hs x).2⟩
  have hf : ∀ m, m ≤ ⌈64 * K ^ 6 * Real.log K⌉₊ → ∀ x,
      1 ≤ fieldPower s ⌈64 * K ^ 6 * Real.log K⌉₊ m x ∧
        fieldPower s ⌈64 * K ^ 6 * Real.log K⌉₊ m x ≤ K := by
    intro m hm x
    have hm' : (m : ℝ) ≤ (⌈64 * K ^ 6 * Real.log K⌉₊ : ℝ) := by exact_mod_cast hm
    constructor
    · exact Real.one_le_exp (div_nonneg (mul_nonneg (Nat.cast_nonneg m) (hls x).1) hNpos.le)
    · calc fieldPower s ⌈64 * K ^ 6 * Real.log K⌉₊ m x ≤ Real.exp (Real.log K) := by
            refine Real.exp_le_exp.2 ?_
            rw [div_le_iff₀ hNpos]
            have := mul_le_mul hm' (hls x).2 (hls x).1 hNpos.le
            linarith
        _ = K := Real.exp_log (by linarith)
  set ρ : ℝ := 1 - 1 / (32 * K ^ 6) with hρdef
  have hδ : 1 / (32 * K ^ 6) ≤ 1 / 32 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hρ31 : 31 / 32 ≤ ρ := by linarith
  have hρ : 0 < ρ := by linarith
  have hρ2 : 961 / 1024 ≤ ρ ^ 2 := by nlinarith
  have hδq : 1 / (32 * K ^ 6) ≤ 1 / (4 * (2 * K ^ 2)) :=
    one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
  have hp : ∀ x, 0 ≤ Real.exp (-(2 * Real.log (s x) / ⌈64 * K ^ 6 * Real.log K⌉₊)) ∧
      Real.exp (-(2 * Real.log (s x) / ⌈64 * K ^ 6 * Real.log K⌉₊)) ≤ 1 := fun x => by
    refine ⟨(Real.exp_pos _).le, ?_⟩
    calc Real.exp (-(2 * Real.log (s x) / ⌈64 * K ^ 6 * Real.log K⌉₊)) ≤ Real.exp 0 := by
          refine Real.exp_le_exp.2 ?_
          have := div_nonneg (mul_nonneg zero_le_two (hls x).1) hNpos.le
          linarith
      _ = 1 := Real.exp_zero
  have hpt : ∀ x, Real.exp (-(2 * Real.log (s x) / ⌈64 * K ^ 6 * Real.log K⌉₊)) *
      fieldPower s ⌈64 * K ^ 6 * Real.log K⌉₊ 1 x ^ 2 = 1 := fun x => by
    simp only [fieldPower]
    rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
    congr 1
    push_cast
    ring
  have hpρ : ∀ x, ρ ≤ Real.exp (-(2 * Real.log (s x) / ⌈64 * K ^ 6 * Real.log K⌉₊)) :=
    fun x => by
    have h1 := Real.add_one_le_exp (-(2 * Real.log (s x) / ⌈64 * K ^ 6 * Real.log K⌉₊))
    have h2 : 2 * Real.log (s x) / ⌈64 * K ^ 6 * Real.log K⌉₊ ≤ 1 / (32 * K ^ 6) := by
      rw [div_le_div_iff₀ hNpos (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left (hls x).2 (show (0 : ℝ) ≤ K ^ 6 by positivity)]
    rw [hρdef]
    linarith
  have hq : ∀ x, 1 - Real.exp (-(2 * Real.log (s x) / ⌈64 * K ^ 6 * Real.log K⌉₊)) ≤
      1 / (4 * (2 * K ^ 2)) := fun x => by
    have := hpρ x
    rw [hρdef] at this
    linarith
  have key : ∀ m, m ≤ ⌈64 * K ^ 6 * Real.log K⌉₊ →
      FieldComparison (fieldPower s ⌈64 * K ^ 6 * Real.log K⌉₊ m) (146 * (9 / 4) ^ m) := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [fieldPower_zero, pow_zero, mul_one]
      exact fieldComparison_one
    | succ m ih =>
      intro hm
      have hC0 : (0 : ℝ) ≤ 146 * (9 / 4) ^ m := by positivity
      have hstep := fieldComparison_mul (ih (Nat.le_of_succ_le hm)) hC0 hK
        (fun x => by rw [← fieldPower_succ]; exact hf (m + 1) hm x) hp hpt hρ hpρ hq
      rw [← fieldPower_succ] at hstep
      refine hstep.mono ?_
      rw [div_le_iff₀ (pow_pos hρ 2), pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left hρ2 hC0]
  have hfin := key _ le_rfl
  rw [fieldPower_self hspos hNpos] at hfin
  refine hfin.mono ?_
  unfold comparisonConstant
  have : (0 : ℝ) ≤ (9 / 4) ^ ⌈64 * K ^ 6 * Real.log K⌉₊ := by positivity
  nlinarith

theorem boundedFieldExclusionComparison :
    Statements.BoundedFieldExclusionComparison := by
  intro K hK n u w hu hw huw s hs ψ
  have h := fieldComparison_of_le hK s hs u w hu hw
    (dirichletEnergy_le_of_posSemidef hu.1 hw.1 huw) ψ
  have hu2 : ∑ i, ∑ j, u i j * biasedEnergy s ψ i j =
      2 * ∑ i, ∑ j, (if i < j then u i j * biasedEnergy s ψ i j else 0) :=
    sum_sum_eq_two_mul_sum_lt _
      (fun i j => show u i j * biasedEnergy s ψ i j = u j i * biasedEnergy s ψ j i by
        rw [hu.1.apply i j, biasedEnergy_comm])
      (fun i => show u i i * biasedEnergy s ψ i i = 0 by rw [hu.2.1 i, zero_mul])
  have hw2 : ∑ i, ∑ j, w i j * biasedEnergy s ψ i j =
      2 * ∑ i, ∑ j, (if i < j then w i j * biasedEnergy s ψ i j else 0) :=
    sum_sum_eq_two_mul_sum_lt _
      (fun i j => show w i j * biasedEnergy s ψ i j = w j i * biasedEnergy s ψ j i by
        rw [hw.1.apply i j, biasedEnergy_comm])
      (fun i => show w i i * biasedEnergy s ψ i i = 0 by rw [hw.2.1 i, zero_mul])
  unfold weightedPairSum at h
  rw [hu2, hw2] at h
  linarith

end

end B0173
