module

public import B0077.Antisymmetric.Sign
public import B0077.Spectral.Entropy
public import B0077.Spectral.Gram
public import B0077.States.Reduced

@[expose] public section

namespace B0077

open Finset Equiv
open scoped ComplexOrder

variable {r : ℕ}

def permutationMatrix (σ : Perm (Fin r)) : Fin r × Fin r → Fin 2 :=
  fun p => if σ p.1 = p.2 then 1 else 0

theorem permutationMatrix_injective : Function.Injective (permutationMatrix (r := r)) := by
  intro σ τ h
  refine Equiv.ext fun i => ?_
  by_contra hne
  have h' := congrFun h (i, σ i)
  simp [permutationMatrix, Ne.symm hne] at h'

theorem permutationMatrixState_eq (x : Fin r × Fin r → Fin 2) :
    permutationMatrixState r x = ∑ σ, if x = permutationMatrix σ then
      ((Perm.sign σ : ℤ) : ℂ) / (Real.sqrt r.factorial : ℂ) else 0 :=
  rfl

theorem sum_mul_permutationMatrixState (f : (Fin r × Fin r → Fin 2) → ℂ) :
    ∑ x, f x * permutationMatrixState r x =
      ∑ σ, f (permutationMatrix σ) * (((Perm.sign σ : ℤ) : ℂ) / (Real.sqrt r.factorial : ℂ)) := by
  simp only [permutationMatrixState_eq, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp

theorem permutationMatrixState_permutationMatrix (σ : Perm (Fin r)) :
    permutationMatrixState r (permutationMatrix σ) =
      ((Perm.sign σ : ℤ) : ℂ) / (Real.sqrt r.factorial : ℂ) := by
  rw [permutationMatrixState_eq,
    Finset.sum_eq_single σ
      (fun τ _ hτ => ite_eq_right fun h => hτ (permutationMatrix_injective h).symm)
      (by simp)]
  simp

theorem star_sign_div_mul_self (σ : Perm (Fin r)) :
    star (((Perm.sign σ : ℤ) : ℂ) / (Real.sqrt r.factorial : ℂ)) *
      (((Perm.sign σ : ℤ) : ℂ) / (Real.sqrt r.factorial : ℂ)) = 1 / r.factorial := by
  have hs : ((Perm.sign σ : ℤ) : ℂ) * ((Perm.sign σ : ℤ) : ℂ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  have hc : (Real.sqrt r.factorial : ℂ) * (Real.sqrt r.factorial : ℂ) = r.factorial := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp
  rw [star_div₀, star_intCast, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm, hs, hc]

theorem permutationMatrixState_norm (r : ℕ) :
    star (permutationMatrixState r) ⬝ᵥ permutationMatrixState r = 1 := by
  rw [dotProduct, sum_mul_permutationMatrixState]
  simp only [Pi.star_apply, permutationMatrixState_permutationMatrix, star_sign_div_mul_self,
    Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
  field_simp

variable (A : Finset (Fin r × Fin r))

def permutationMatrixRestrict (σ : Perm (Fin r)) : ∀ _ : {p // p ∈ A}, Fin 2 :=
  fun p => permutationMatrix σ p.1

def permutationMatrixRestrictCompl (σ : Perm (Fin r)) : ∀ _ : {p // p ∉ A}, Fin 2 :=
  fun p => permutationMatrix σ p.1

theorem symm_eq_permutationMatrix_iff (y : ∀ _ : {p // p ∈ A}, Fin 2)
    (z : ∀ _ : {p // p ∉ A}, Fin 2)
    (σ : Perm (Fin r)) :
    (Equiv.piEquivPiSubtypeProd (· ∈ A) (fun _ => Fin 2)).symm (y, z) = permutationMatrix σ ↔
      y = permutationMatrixRestrict A σ ∧ z = permutationMatrixRestrictCompl A σ := by
  rw [Equiv.symm_apply_eq, Prod.ext_iff]
  rfl

variable {A}

theorem permutationMatrix_piecewise_of_mem {σ τ : Perm (Fin r)}
    (h : rowColumnSets A σ = rowColumnSets A τ) {p : Fin r × Fin r} (hp : p ∈ A) :
    permutationMatrix (piecewise A σ τ) p = permutationMatrix σ p := by
  by_cases hi : (p.1, σ p.1) ∈ A
  · simp only [permutationMatrix, piecewise_apply_of_mem h hi]
  · have h₁ : σ p.1 ≠ p.2 := fun e => hi (by rw [e]; exact hp)
    have hi' : (p.1, τ p.1) ∉ A := by rwa [← mem_iff_of_rowSet_eq (rowSet_eq_of h)]
    have h₂ : τ p.1 ≠ p.2 := fun e => hi' (by rw [e]; exact hp)
    simp only [permutationMatrix, piecewise_apply_of_notMem h hi, h₁, h₂, ↓reduceIte]

theorem permutationMatrix_piecewise_of_notMem {σ τ : Perm (Fin r)}
    (h : rowColumnSets A σ = rowColumnSets A τ) {p : Fin r × Fin r} (hp : p ∉ A) :
    permutationMatrix (piecewise A σ τ) p = permutationMatrix τ p := by
  by_cases hi : (p.1, σ p.1) ∈ A
  · have h₁ : σ p.1 ≠ p.2 := fun e => hp (by rw [e] at hi; exact hi)
    have hi' : (p.1, τ p.1) ∈ A := by rwa [← mem_iff_of_rowSet_eq (rowSet_eq_of h)]
    have h₂ : τ p.1 ≠ p.2 := fun e => hp (by rw [e] at hi'; exact hi')
    simp only [permutationMatrix, piecewise_apply_of_mem h hi, h₁, h₂, ↓reduceIte]
  · simp only [permutationMatrix, piecewise_apply_of_notMem h hi]

theorem permutationMatrixRestrict_piecewise {σ τ : Perm (Fin r)}
    (h : rowColumnSets A σ = rowColumnSets A τ) :
    permutationMatrixRestrict A (piecewise A σ τ) = permutationMatrixRestrict A σ :=
  funext fun p => permutationMatrix_piecewise_of_mem h p.2

theorem permutationMatrixRestrictCompl_piecewise {σ τ : Perm (Fin r)}
    (h : rowColumnSets A σ = rowColumnSets A τ) :
    permutationMatrixRestrictCompl A (piecewise A σ τ) = permutationMatrixRestrictCompl A τ :=
  funext fun p => permutationMatrix_piecewise_of_notMem h p.2

variable (A)

theorem rank_matricization_permutationMatrixState_le :
    (matricization (D := fun _ => 2) (permutationMatrixState r) A).rank ≤
      (2 * r).choose r := by
  let c : ℂ := (Real.sqrt r.factorial : ℂ)
  let a : (∀ _ : {p // p ∈ A}, Fin 2) → Perm (Fin r) → ℂ :=
    fun y σ => if y = permutationMatrixRestrict A σ then 1 else 0
  let b : (∀ _ : {p // p ∉ A}, Fin 2) → Perm (Fin r) → ℂ :=
    fun z σ => if z = permutationMatrixRestrictCompl A σ then 1 else 0
  have ha : ∀ y σ τ, rowColumnSets A σ = rowColumnSets A τ → a y (piecewise A σ τ) = a y σ :=
    fun y σ τ h => by simp only [a, permutationMatrixRestrict_piecewise h]
  have hb : ∀ z σ τ, rowColumnSets A σ = rowColumnSets A τ → b z (piecewise A τ σ) = b z σ :=
    fun z σ τ h => by simp only [b, permutationMatrixRestrictCompl_piecewise h.symm]
  let P : Matrix (∀ _ : {p // p ∈ A}, Fin 2) (EqualCardPairs r) ℂ :=
    fun y q => (∑ τ ∈ leftFactorSet A q.1, ((Perm.sign τ : ℤ) : ℂ) * a y τ) / c
  let Q : Matrix (EqualCardPairs r) (∀ _ : {p // p ∉ A}, Fin 2) ℂ :=
    fun q z => ((Perm.sign (classRepresentative A q.1) : ℤ) : ℂ) *
      ∑ τ ∈ rightFactorSet A q.1, ((Perm.sign τ : ℤ) : ℂ) * b z τ
  have hM : matricization (D := fun _ => 2) (permutationMatrixState r) A = P * Q := by
    ext y z
    calc matricization (D := fun _ => 2) (permutationMatrixState r) A y z
        = (∑ σ, ((Perm.sign σ : ℤ) : ℂ) * a y σ * b z σ) / c := by
          simp only [matricization, permutationMatrixState_eq]
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun σ _ => ?_
          by_cases h : y = permutationMatrixRestrict A σ ∧ z = permutationMatrixRestrictCompl A σ
          · rw [ite_eq_left ((symm_eq_permutationMatrix_iff A y z σ).mpr h)]
            simp [a, b, h.1, h.2, c]
          · rw [ite_eq_right (fun h' => h ((symm_eq_permutationMatrix_iff A y z σ).mp h'))]
            by_cases h₁ : y = permutationMatrixRestrict A σ
            · have h₂ : ¬ z = permutationMatrixRestrictCompl A σ := fun h₂ => h ⟨h₁, h₂⟩
              simp [a, b, h₂]
            · simp [a, b, h₁]
      _ = (∑ q : EqualCardPairs r,
            (∑ τ ∈ leftFactorSet A q.1, ((Perm.sign τ : ℤ) : ℂ) * a y τ) *
            (((Perm.sign (classRepresentative A q.1) : ℤ) : ℂ) *
              ∑ τ ∈ rightFactorSet A q.1, ((Perm.sign τ : ℤ) : ℂ) * b z τ)) / c := by
          rw [sum_sign_mul_eq_sum_classes (a y) (b z) (ha y) (hb z)]
      _ = (P * Q) y z := by
          rw [Matrix.mul_apply, Finset.sum_div]
          refine Finset.sum_congr rfl fun q _ => ?_
          simp only [P, Q]
          ring
  rw [hM]
  calc (P * Q).rank ≤ Q.rank := Matrix.rank_mul_le_right P Q
    _ ≤ Fintype.card (EqualCardPairs r) := Matrix.rank_le_card_height Q
    _ = (2 * r).choose r := card_equalCardPairs r

theorem vonNeumannEntropy_reducedState_permutationMatrixState_le :
    vonNeumannEntropy (reducedState (D := fun _ => 2) (permutationMatrixState r) A) ≤
      Real.logb 2 ((2 * r).choose r) := by
  apply vonNeumannEntropy_le_logb_rank (posSemidef_reducedState _ _)
  · rw [trace_reducedState, permutationMatrixState_norm]
  · rw [reducedState_eq_mul_conjTranspose, Matrix.rank_self_mul_conjTranspose]
    exact rank_matricization_permutationMatrixState_le A

theorem sum_prod_indicator_le {m : ℕ} (x : Fin m → Fin 2 → ℝ) (hx : ∀ j c, 0 ≤ x j c) :
    ∑ k, ∏ j, x j (if k = j then 1 else 0) ≤ ∏ j, ∑ c, x j c := by
  let g : Fin m → Fin m → Fin 2 := fun k j => if k = j then 1 else 0
  have hg : Function.Injective g := by
    intro k k' h
    by_contra hne
    have h' := congrFun h k
    simp [g, Ne.symm hne] at h'
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  calc ∑ k, ∏ j, x j (g k j)
      = Finset.sum (univ.image g) (fun f : Fin m → Fin 2 => ∏ j, x j (f j)) := by
        rw [Finset.sum_image fun a _ b _ h => hg h]
    _ ≤ ∑ f : Fin m → Fin 2, ∏ j, x j (f j) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun f _ _ => Finset.prod_nonneg fun j _ => hx j (f j)

def overlapMatrix (u : Fin r × Fin r → Fin 2 → ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun i k => ∏ j, star (u (i, j) (if k = j then 1 else 0))

theorem dotProduct_productVector_permutationMatrixState (u : Fin r × Fin r → Fin 2 → ℂ) :
    star (productVector (D := fun _ => 2) u) ⬝ᵥ permutationMatrixState r =
      (overlapMatrix u).det / (Real.sqrt r.factorial : ℂ) := by
  rw [dotProduct, sum_mul_permutationMatrixState, ← Matrix.det_transpose, Matrix.det_apply,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  simp only [Pi.star_apply, productVector, star_prod, Matrix.transpose_apply, overlapMatrix,
    Matrix.of_apply, Fintype.prod_prod_type, permutationMatrix]
  ring

theorem sum_norm_sq_overlapMatrix_le (u : Fin r × Fin r → Fin 2 → ℂ) (i : Fin r) :
    ∑ k, ‖overlapMatrix u i k‖ ^ 2 ≤ ∏ j, ∑ c, ‖u (i, j) c‖ ^ 2 := by
  have hΩ : ∀ k, ‖overlapMatrix u i k‖ ^ 2 =
      ∏ j, ‖u (i, j) (if k = j then 1 else 0)‖ ^ 2 := by
    intro k
    rw [overlapMatrix, Matrix.of_apply, norm_prod, ← Finset.prod_pow]
    simp only [norm_star]
  simp only [hΩ]
  exact sum_prod_indicator_le (fun j c => ‖u (i, j) c‖ ^ 2) fun _ _ => sq_nonneg _

theorem norm_sq_inner_productVector_le (u : Fin r × Fin r → Fin 2 → ℂ)
    (hu : ∏ p, ∑ k, ‖u p k‖ ^ 2 = 1) :
    ‖star (productVector (D := fun _ => 2) u) ⬝ᵥ permutationMatrixState r‖ ^ 2 ≤
      1 / r.factorial := by
  have hc : (0 : ℝ) < r.factorial := by exact_mod_cast r.factorial_pos
  have hdet : ‖(overlapMatrix u).det‖ ^ 2 ≤ 1 :=
    calc ‖(overlapMatrix u).det‖ ^ 2 ≤ ∏ i, ∑ k, ‖overlapMatrix u i k‖ ^ 2 :=
          norm_det_sq_le_prod_sum_norm_sq _
      _ ≤ ∏ i, ∏ j, ∑ c, ‖u (i, j) c‖ ^ 2 := by
          gcongr with i
          exact sum_norm_sq_overlapMatrix_le u i
      _ = 1 := (Fintype.prod_prod_type (fun p => ∑ c, ‖u p c‖ ^ 2)).symm.trans hu
  rw [dotProduct_productVector_permutationMatrixState, norm_div, div_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hc.le]
  exact div_le_div_of_nonneg_right hdet hc.le

theorem logb_factorial_le_shannonEntropy
    (u : (Fin r × Fin r → Fin 2) → Fin r × Fin r → Fin 2 → ℂ)
    (hu : ∀ x y, star (productVector (D := fun _ => 2) (u x)) ⬝ᵥ
      productVector (D := fun _ => 2) (u y) = if x = y then 1 else 0) :
    Real.logb 2 r.factorial ≤ shannonEntropy (fun x =>
      ‖star (productVector (D := fun _ => 2) (u x)) ⬝ᵥ permutationMatrixState r‖ ^ 2) := by
  have hc : (0 : ℝ) < r.factorial := by exact_mod_cast r.factorial_pos
  have hsum : ∑ x, ‖star (productVector (D := fun _ => 2) (u x)) ⬝ᵥ
      permutationMatrixState r‖ ^ 2 = 1 := by
    have h := sum_norm_sq_inner_eq (fun x => productVector (D := fun _ => 2) (u x)) hu
      (permutationMatrixState r)
    rw [permutationMatrixState_norm] at h
    exact_mod_cast h
  have hle : ∀ x, ‖star (productVector (D := fun _ => 2) (u x)) ⬝ᵥ
      permutationMatrixState r‖ ^ 2 ≤ 1 / r.factorial := by
    intro x
    apply norm_sq_inner_productVector_le
    have h := norm_sq_dotProduct_productVector (D := fun _ => 2) (u x)
    rw [hu x x, ite_eq_left rfl] at h
    exact_mod_cast h.symm
  rw [shannonEntropy, ← Finset.sum_div, Real.logb]
  gcongr
  calc Real.log r.factorial = ∑ x, ‖star (productVector (D := fun _ => 2) (u x)) ⬝ᵥ
        permutationMatrixState r‖ ^ 2 * Real.log r.factorial := by
        rw [← Finset.sum_mul, hsum, one_mul]
    _ ≤ _ := by
        refine Finset.sum_le_sum fun x _ => ?_
        set t := ‖star (productVector (D := fun _ => 2) (u x)) ⬝ᵥ
          permutationMatrixState r‖ ^ 2 with ht
        have h0 : 0 ≤ t := by positivity
        rcases h0.eq_or_lt with h | h
        · rw [← h]
          simp
        · have hlog : Real.log t ≤ -Real.log r.factorial := by
            rw [← Real.log_inv]
            apply Real.log_le_log h
            rw [inv_eq_one_div]
            exact hle x
          simp only [Real.negMulLog]
          nlinarith

theorem antisymmetricStateLowerBound : Statements.AntisymmetricStateLowerBound := fun r _ =>
  ⟨permutationMatrixState_norm r,
    fun A => vonNeumannEntropy_reducedState_permutationMatrixState_le A,
    fun u hu => norm_sq_inner_productVector_le u hu,
    fun u hu => logb_factorial_le_shannonEntropy u hu⟩

end B0077
