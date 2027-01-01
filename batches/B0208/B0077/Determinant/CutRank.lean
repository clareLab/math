module

public import B0077.Determinant.Variance
public import B0077.Antisymmetric.Sign

@[expose] public section

namespace B0077

open Finset Matrix Equiv

section General

variable {α β : Type*} [Fintype α] [DecidableEq α] {S : Finset α}

omit [Fintype α] [DecidableEq α] in
theorem SchmidtRankLE.of_fintype_sum {ι : Type*} [Fintype ι] {f : (α → β) → ℂ}
    (F G : ι → (α → β) → ℂ) (hF : ∀ c, DependsOn (F c) (S : Set α))
    (hG : ∀ c, DependsOn (G c) ((S : Set α)ᶜ)) (h : ∀ w, f w = ∑ c, F c w * G c w) :
    SchmidtRankLE S f (Fintype.card ι) := by
  refine ⟨fun k => F ((Fintype.equivFin ι).symm k), fun k => G ((Fintype.equivFin ι).symm k),
    fun k => hF _, fun k => hG _, fun w => ?_⟩
  rw [h, ← (Fintype.equivFin ι).symm.sum_comp]

theorem det_signMatrix_eq {r : ℕ} (X : Fin r → Fin r → Fin 2) :
    (((signMatrix X).det : ℝ) : ℂ) =
      ∑ σ : Perm (Fin r), ((Perm.sign σ : ℤ) : ℂ) * ∏ i, (rademacherValue (X i (σ i)) : ℂ) := by
  rw [← det_transpose, det_apply']
  push_cast
  rfl

omit [Fintype α] in
theorem schmidtRankLE_det {r : ℕ} (p : Fin r × Fin r → α) (v : β → Fin 2) :
    SchmidtRankLE S (fun w => (((signMatrix fun i j => v (w (p (i, j)))).det : ℝ) : ℂ))
      ((2 * r).choose r) := by
  set A : Finset (Fin r × Fin r) := Finset.univ.filter fun q => p q ∈ S
  let t : (α → β) → Fin r → Perm (Fin r) → ℂ :=
    fun w i σ => (rademacherValue (v (w (p (i, σ i)))) : ℂ)
  let a : (α → β) → Perm (Fin r) → ℂ := fun w σ => ∏ i ∈ rowSet A σ, t w i σ
  let b : (α → β) → Perm (Fin r) → ℂ := fun w σ => ∏ i ∈ (rowSet A σ)ᶜ, t w i σ
  have hmem : ∀ σ i, i ∈ rowSet A σ ↔ p (i, σ i) ∈ S := fun σ i => by
    rw [mem_rowSet]
    simp [A]
  have ha : ∀ w σ τ, rowColumnSets A σ = rowColumnSets A τ → a w (piecewise A σ τ) = a w σ := by
    intro w σ τ h
    simp only [a, rowSet_piecewise h]
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [t, piecewise_apply_of_mem h (mem_rowSet.mp hi)]
  have hb : ∀ w σ τ, rowColumnSets A σ = rowColumnSets A τ → b w (piecewise A τ σ) = b w σ := by
    intro w σ τ h
    have hr : rowSet A τ = rowSet A σ := (rowSet_eq_of h).symm
    simp only [b, rowSet_piecewise h.symm, hr]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' : (i, τ i) ∉ A := by
      rw [← mem_rowSet, hr]
      exact Finset.mem_compl.mp hi
    simp only [t, piecewise_apply_of_notMem h.symm hi']
  have he : ∀ w, (((signMatrix fun i j => v (w (p (i, j)))).det : ℝ) : ℂ) =
      ∑ σ, ((Perm.sign σ : ℤ) : ℂ) * a w σ * b w σ := by
    intro w
    rw [det_signMatrix_eq]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [mul_assoc, Finset.prod_mul_prod_compl]
  have hc := card_equalCardPairs r
  rw [← hc]
  refine SchmidtRankLE.of_fintype_sum
    (fun c w => ∑ τ ∈ leftFactorSet A c.1, ((Perm.sign τ : ℤ) : ℂ) * a w τ)
    (fun c w => ((Perm.sign (classRepresentative A c.1) : ℤ) : ℂ) *
      ∑ τ ∈ rightFactorSet A c.1, ((Perm.sign τ : ℤ) : ℂ) * b w τ) (fun c => ?_) (fun c => ?_)
    (fun w => ?_)
  · intro w w' hw
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [a]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [t]
    rw [hw (p (i, τ i)) ((hmem τ i).mp hi)]
  · intro w w' hw
    beta_reduce
    congr 1
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [b]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [t]
    have : p (i, τ i) ∉ S := fun h => (Finset.mem_compl.mp hi) ((hmem τ i).mpr h)
    rw [hw (p (i, τ i)) this]
  · rw [he, sum_sign_mul_eq_sum_classes (a w) (b w) (ha w) (hb w)]

end General
section Approximant

variable {r K n : ℕ} (hn : K * (r * r) + K = n)

noncomputable def controlIndicator (i : Fin n) (a : Fin 2 × Fin 2) : ℂ :=
  Sum.elim (fun _ => if a.1 = a.2 then 1 else 0) (fun _ => 1) ((qubitEquiv hn).symm i)

noncomputable def targetFactor (l : Fin K) (i : Fin n) (a : Fin 2 × Fin 2) : ℂ :=
  Sum.elim (fun _ => 1) (fun t => jordanWignerFactor l t a.1 a.2) ((qubitEquiv hn).symm i)

noncomputable def readControls (w : Fin n → Fin 2 × Fin 2) : Fin K → Fin r → Fin r → Fin 2 :=
  fun l i j => (w (qubitEquiv hn (Sum.inl (l, i, j)))).2

noncomputable def approximantFunction (w : Fin n → Fin 2 × Fin 2) : ℂ :=
  (∏ i, controlIndicator hn i (w i)) *
    (((3 - meanSquare (readControls hn w)) / 2 : ℝ) : ℂ) *
      ∑ l, ((detAmplitude (readControls hn w l) / Real.sqrt K : ℝ) : ℂ) *
        ∏ i, targetFactor hn l i (w i)

theorem prod_controlIndicator (y x : Fin n → Fin 2) :
    ∏ i, controlIndicator hn i (pairConfiguration y x i) =
      if controlPart hn y = controlPart hn x then 1 else 0 := by
  rw [← (qubitEquiv hn).prod_comp, Fintype.prod_sum_type]
  simp only [controlIndicator, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
    Finset.prod_const_one, mul_one, pairConfiguration]
  by_cases h : controlPart hn y = controlPart hn x
  · rw [ite_eq_left h]
    refine Finset.prod_eq_one fun q _ => ?_
    have : y (qubitEquiv hn (Sum.inl q)) = x (qubitEquiv hn (Sum.inl q)) :=
      congrFun (congrFun (congrFun h q.1) q.2.1) q.2.2
    simp [this]
  · rw [ite_eq_right h]
    obtain ⟨q, hq⟩ : ∃ q : Fin K × Fin r × Fin r,
        y (qubitEquiv hn (Sum.inl q)) ≠ x (qubitEquiv hn (Sum.inl q)) := by
      by_contra hc
      exact h (funext fun l => funext fun i => funext fun j =>
        not_not.mp (not_exists.mp hc (l, i, j)))
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])

theorem prod_targetFactor (l : Fin K) (y x : Fin n → Fin 2) :
    ∏ i, targetFactor hn l i (pairConfiguration y x i) =
      jordanWignerOperator l (targetPart hn y) (targetPart hn x) := by
  rw [← (qubitEquiv hn).prod_comp, Fintype.prod_sum_type]
  simp [targetFactor, pairConfiguration, jordanWignerOperator, productOperator, targetPart]

theorem determinantApproximant_apply (y x : Fin n → Fin 2) :
    determinantApproximant hn y x = approximantFunction hn (pairConfiguration y x) := by
  have hc : readControls hn (pairConfiguration y x) = controlPart hn x := rfl
  rw [approximantFunction, prod_controlIndicator, hc]
  simp only [prod_targetFactor]
  simp only [determinantApproximant, submatrix_apply, configurationEquiv_apply,
    blockDiagonal_apply]
  by_cases h : controlPart hn y = controlPart hn x
  · rw [ite_eq_left h, ite_eq_left h, h, one_mul, Matrix.smul_apply, smul_eq_mul, blockOperator,
      Matrix.sum_apply]
    simp only [Matrix.smul_apply, smul_eq_mul]
  · rw [ite_eq_right h, ite_eq_right h, zero_mul, zero_mul]

theorem schmidtRankLE_detAmplitude (A : Finset (Fin n)) (l : Fin K) :
    SchmidtRankLE A (fun w => ((detAmplitude (readControls (r := r) hn w l) : ℝ) : ℂ))
      ((2 * r).choose r) := by
  refine (SchmidtRankLE.const_mul (schmidtRankLE_det (S := A)
    (fun q : Fin r × Fin r => qubitEquiv hn (Sum.inl (l, q.1, q.2))) Prod.snd)
    ((1 / Real.sqrt r.factorial : ℝ) : ℂ)).congr fun w => ?_
  have e : readControls hn w l = fun i j => (w (qubitEquiv hn (Sum.inl (l, i, j)))).2 := rfl
  simp only [detAmplitude, e]
  push_cast
  ring

theorem schmidtRankLE_meanSquare (A : Finset (Fin n)) :
    SchmidtRankLE A (fun w => ((meanSquare (readControls (r := r) hn w) : ℝ) : ℂ))
      (K * ((2 * r).choose r * (2 * r).choose r)) := by
  refine (SchmidtRankLE.const_mul (SchmidtRankLE.sum fun l =>
    (schmidtRankLE_detAmplitude hn A l).mul (schmidtRankLE_detAmplitude hn A l))
    ((K : ℂ))⁻¹).congr fun w => ?_
  simp only [meanSquare]
  push_cast
  rw [div_eq_inv_mul]
  simp [sq]

theorem schmidtRankLE_correction (A : Finset (Fin n)) :
    SchmidtRankLE A (fun w => (((3 - meanSquare (readControls (r := r) hn w)) / 2 : ℝ) : ℂ))
      (1 + K * ((2 * r).choose r * (2 * r).choose r)) := by
  refine ((SchmidtRankLE.const (3 / 2)).add
    ((schmidtRankLE_meanSquare hn A).const_mul (-1 / 2))).congr fun w => ?_
  push_cast
  ring

theorem schmidtRankLE_term (A : Finset (Fin n)) (l : Fin K) :
    SchmidtRankLE A (fun w =>
      ((detAmplitude (readControls (r := r) hn w l) / Real.sqrt K : ℝ) : ℂ) *
      ∏ i, targetFactor hn l i (w i)) ((2 * r).choose r) := by
  rw [← mul_one ((2 * r).choose r)]
  refine (((schmidtRankLE_detAmplitude hn A l).const_mul ((Real.sqrt K : ℂ))⁻¹).mul
    (SchmidtRankLE.prod_apply (targetFactor hn l))).congr fun w => ?_
  push_cast
  ring

theorem schmidtRankLE_approximantFunction (A : Finset (Fin n)) :
    SchmidtRankLE A (approximantFunction (r := r) hn)
      ((1 + K * ((2 * r).choose r * (2 * r).choose r)) * (K * (2 * r).choose r)) := by
  rw [← one_mul (1 + K * ((2 * r).choose r * (2 * r).choose r))]
  exact (((SchmidtRankLE.prod_apply (controlIndicator hn)).mul
    (schmidtRankLE_correction hn A)).mul
    (SchmidtRankLE.sum fun l => schmidtRankLE_term hn A l)).congr fun _ => rfl

end Approximant

end B0077
