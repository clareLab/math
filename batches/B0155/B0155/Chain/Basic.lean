module

public import B0155.Statements.Main
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Matrix.Normed

@[expose] public section

namespace B0155

open Matrix Finset

noncomputable section

variable {S : Type} [Fintype S] [DecidableEq S]

theorem exp_hasSum_apply (A : Matrix S S ℝ) (i j : S) :
    HasSum (fun m : ℕ => (((m.factorial : ℝ)⁻¹) • A ^ m) i j) (NormedSpace.exp A i j) := by
  open scoped Matrix.Norms.Operator in
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A
  exact Pi.hasSum.1 (Pi.hasSum.1 h i) j

theorem exp_mulVec_of_mulVec_eq {A : Matrix S S ℝ} {f : S → ℝ} {c : ℝ} (h : A *ᵥ f = c • f) :
    NormedSpace.exp A *ᵥ f = Real.exp c • f := by
  have hpow : ∀ m : ℕ, A ^ m *ᵥ f = c ^ m • f := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h, smul_smul, ← pow_succ]
  funext s
  have h1 : HasSum (fun m : ℕ => ((((m.factorial : ℝ)⁻¹) • A ^ m) *ᵥ f) s)
      ((NormedSpace.exp A *ᵥ f) s) := by
    simp only [Matrix.mulVec, dotProduct]
    exact hasSum_sum fun j _ => (exp_hasSum_apply A s j).mul_right (f j)
  have h2 : HasSum (fun m : ℕ => ((((m.factorial : ℝ)⁻¹) • A ^ m) *ᵥ f) s)
      (Real.exp c * f s) := by
    have h3 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) c).mul_right (f s)
    rw [← Real.exp_eq_exp_ℝ] at h3
    refine h3.congr_fun fun m => ?_
    rw [Matrix.smul_mulVec, hpow, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, mul_assoc]
  rw [Pi.smul_apply, smul_eq_mul]
  exact h1.unique h2

theorem vecMul_exp_of_vecMul_eq {A : Matrix S S ℝ} {f : S → ℝ} {c : ℝ} (h : f ᵥ* A = c • f) :
    f ᵥ* NormedSpace.exp A = Real.exp c • f := by
  rw [← Matrix.mulVec_transpose, ← Matrix.exp_transpose]
  exact exp_mulVec_of_mulVec_eq (by rw [Matrix.mulVec_transpose, h])

theorem transitionMatrix_zero (L : Matrix S S ℝ) : transitionMatrix L 0 = 1 := by
  simp [transitionMatrix]

theorem transitionMatrix_add (L : Matrix S S ℝ) (s t : ℝ) :
    transitionMatrix L (s + t) = transitionMatrix L s * transitionMatrix L t := by
  unfold transitionMatrix
  rw [neg_add, add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl L).smul_left _).smul_right _)

theorem transitionMatrix_mulVec {L : Matrix S S ℝ} {f : S → ℝ} {μ : ℝ} (h : L *ᵥ f = μ • f)
    (t : ℝ) : transitionMatrix L t *ᵥ f = Real.exp (-μ * t) • f := by
  apply exp_mulVec_of_mulVec_eq
  rw [Matrix.smul_mulVec, h, smul_smul]
  congr 1
  ring

theorem vecMul_transitionMatrix {L : Matrix S S ℝ} {f : S → ℝ} {μ : ℝ} (h : f ᵥ* L = μ • f)
    (t : ℝ) : f ᵥ* transitionMatrix L t = Real.exp (-μ * t) • f := by
  apply vecMul_exp_of_vecMul_eq
  rw [Matrix.vecMul_smul, h, smul_smul]
  congr 1
  ring

theorem generator_mulVec_apply (q : S → S → ℝ) (f : S → ℝ) (s : S) :
    (generator q *ᵥ f) s = ∑ r, q s r * (f s - f r) := by
  simp only [Matrix.mulVec, dotProduct, generator]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
  have h1 : ∀ x ∈ univ.erase s,
      (if s = x then ∑ r ∈ univ.erase s, q s r else -q s x) * f x = -q s x * f x := by
    intro x hx
    rw [ite_eq_right (Ne.symm (Finset.ne_of_mem_erase hx))]
  rw [Finset.sum_congr rfl h1, ite_eq_left rfl, sub_self, mul_zero, zero_add, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem generator_mulVec_one (q : S → S → ℝ) : generator q *ᵥ (fun _ => (1 : ℝ)) = 0 := by
  funext s
  rw [generator_mulVec_apply]
  simp

theorem generator_isSymm {q : S → S → ℝ} (hq : ∀ s s', q s s' = q s' s) :
    (generator q).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  unfold generator
  by_cases hij : i = j
  · subst hij
    rfl
  · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij), hq]

theorem transitionMatrix_isSymm {L : Matrix S S ℝ} (hL : L.IsSymm) (t : ℝ) :
    (transitionMatrix L t).IsSymm :=
  (hL.smul (-t)).exp

theorem transitionMatrix_mulVec_one (q : S → S → ℝ) (t : ℝ) :
    transitionMatrix (generator q) t *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := by
  rw [transitionMatrix_mulVec (μ := 0) (by rw [generator_mulVec_one, zero_smul])]
  simp

theorem sum_transitionMatrix_row (q : S → S → ℝ) (t : ℝ) (s : S) :
    ∑ s', transitionMatrix (generator q) t s s' = 1 := by
  have h := congrFun (transitionMatrix_mulVec_one q t) s
  simpa [Matrix.mulVec, dotProduct] using h

theorem sum_transitionMatrix_column {q : S → S → ℝ} (hq : ∀ s s', q s s' = q s' s) (t : ℝ)
    (s' : S) : ∑ s, transitionMatrix (generator q) t s s' = 1 := by
  have h := transitionMatrix_isSymm (generator_isSymm hq) t
  rw [← sum_transitionMatrix_row q t s']
  exact Finset.sum_congr rfl fun s _ => (h.apply s s').symm

theorem exp_nonneg_apply {B : Matrix S S ℝ} (hB : ∀ i j, 0 ≤ B i j) (i j : S) :
    0 ≤ NormedSpace.exp B i j := by
  have hpow : ∀ m : ℕ, ∀ i j, 0 ≤ (B ^ m) i j := by
    intro m
    induction m with
    | zero =>
      intro i j
      rw [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    | succ m ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (hB k j)
  refine hasSum_le (fun m => ?_) hasSum_zero (exp_hasSum_apply B i j)
  rw [Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (by positivity) (hpow m i j)

theorem exp_smul_one (a : ℝ) :
    NormedSpace.exp (a • (1 : Matrix S S ℝ)) = Matrix.diagonal fun _ => Real.exp a := by
  rw [Matrix.smul_one_eq_diagonal, Matrix.exp_diagonal, Pi.exp_def, Real.exp_eq_exp_ℝ]

theorem transitionMatrix_nonneg {q : S → S → ℝ} (hn : ∀ s s', s ≠ s' → 0 ≤ q s s') {t : ℝ}
    (ht : 0 ≤ t) (s s' : S) : 0 ≤ transitionMatrix (generator q) t s s' := by
  set L := generator q
  have hdiag : ∀ i, 0 ≤ L i i := fun i => by
    simp only [L, generator]
    exact Finset.sum_nonneg fun r hr => hn i r (Ne.symm (Finset.ne_of_mem_erase hr))
  set c := ∑ i, L i i
  set B := c • (1 : Matrix S S ℝ) - L
  have hB : ∀ i j, 0 ≤ (t • B) i j := by
    intro i j
    rw [Matrix.smul_apply, smul_eq_mul]
    refine mul_nonneg ht ?_
    simp only [B, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, mul_one, sub_nonneg]
      exact Finset.single_le_sum (fun k _ => hdiag k) (Finset.mem_univ i)
    · rw [ite_eq_right hij, mul_zero, zero_sub]
      simp only [L, generator, ite_eq_right hij, neg_neg]
      exact hn i j hij
  have hsplit : (-t) • L = (-(t * c)) • (1 : Matrix S S ℝ) + t • B := by
    simp only [B]
    module
  unfold transitionMatrix
  rw [hsplit, Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _), exp_smul_one,
    Matrix.diagonal_mul]
  exact mul_nonneg (Real.exp_pos _).le (exp_nonneg_apply hB s s')

theorem continuous_transitionMatrix_apply (L : Matrix S S ℝ) (s s' : S) :
    Continuous fun t => transitionMatrix L t s s' := by
  open scoped Matrix.Norms.Operator in
  have h : Continuous fun t : ℝ => NormedSpace.exp ((-t) • L) :=
    NormedSpace.exp_continuous.comp (continuous_neg.smul continuous_const)
  exact (continuous_apply s').comp ((continuous_apply s).comp h)

theorem transitionMatrix_add_apply (L : Matrix S S ℝ) (s t : ℝ) (x : S) :
    transitionMatrix L (s + t) x = transitionMatrix L s x ᵥ* transitionMatrix L t := by
  funext j
  rw [transitionMatrix_add, Matrix.mul_apply]
  rfl

theorem const_vecMul_transitionMatrix {q : S → S → ℝ} (hq : ∀ s s', q s s' = q s' s) (t a : ℝ) :
    (fun _ => a) ᵥ* transitionMatrix (generator q) t = fun _ => a := by
  funext j
  simp only [Matrix.vecMul, dotProduct]
  rw [← Finset.mul_sum, sum_transitionMatrix_column hq, mul_one]

end

end B0155
