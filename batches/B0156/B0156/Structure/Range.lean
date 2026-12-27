module

public import B0156.Elementary.ProductAbove

@[expose] public section

namespace B0156

open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker

def toSquare (x : Fin 2 × Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a b => x (a, b)

lemma toSquare_apply (x : Fin 2 × Fin 2 → ℂ) (a b : Fin 2) : toSquare x a b = x (a, b) := rfl

lemma toSquare_kronecker_mulVec (A B : Matrix (Fin 2) (Fin 2) ℂ) (x : Fin 2 × Fin 2 → ℂ) :
    toSquare ((A ⊗ₖ B) *ᵥ x) = A * toSquare x * Bᵀ := by
  ext a b
  simp only [toSquare_apply, mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply,
    Matrix.mul_apply, transpose_apply, Fin.sum_univ_two]
  ring

lemma det_vecMulVec_star (p : Fin 2 → ℂ) : (vecMulVec p (star p)).det = 0 := by
  rw [det_fin_two]
  simp only [vecMulVec_apply, Pi.star_apply]
  ring

lemma det_toSquare_of_left {M : TwoQubitMatrix} (h : IsLeftProduct M) (x : Fin 2 × Fin 2 → ℂ) :
    (toSquare (M *ᵥ x)).det = 0 := by
  obtain ⟨p, B, -, -, -, rfl⟩ := h
  rw [toSquare_kronecker_mulVec, det_mul, det_mul, det_vecMulVec_star, zero_mul, zero_mul]

lemma det_toSquare_of_right {M : TwoQubitMatrix} (h : IsRightProduct M) (x : Fin 2 × Fin 2 → ℂ) :
    (toSquare (M *ᵥ x)).det = 0 := by
  obtain ⟨p, B, -, -, -, rfl⟩ := h
  rw [toSquare_kronecker_mulVec, det_mul, det_transpose, det_vecMulVec_star, mul_zero]

lemma exists_rank_one {Y : Matrix (Fin 2) (Fin 2) ℂ} (h0 : Y ≠ 0) (hd : Y.det = 0) :
    ∃ u v : Fin 2 → ℂ, u ≠ 0 ∧ v ≠ 0 ∧ Y = vecMulVec u v := by
  rw [det_fin_two] at hd
  by_cases h00 : Y 0 0 = 0
  · by_cases h01 : Y 0 1 = 0
    · refine ⟨![0, 1], ![Y 1 0, Y 1 1], ?_, ?_, ?_⟩
      · intro h
        have := congrFun h 1
        simp at this
      · intro h
        have e0 := congrFun h 0
        have e1 := congrFun h 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at e0 e1
        apply h0
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h00, h01, e0, e1]
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply, h00, h01]
    · have h10 : Y 1 0 = 0 := by
        have : Y 0 1 * Y 1 0 = 0 := by linear_combination -hd + Y 1 1 * h00
        exact (mul_eq_zero.mp this).resolve_left h01
      refine ⟨![1, Y 1 1 / Y 0 1], ![0, Y 0 1], ?_, ?_, ?_⟩
      · intro h
        have := congrFun h 0
        simp at this
      · intro h
        have := congrFun h 1
        simp only [Matrix.cons_val_one, Pi.zero_apply] at this
        exact h01 this
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply, h00, h10]
        field_simp
  · refine ⟨![1, Y 1 0 / Y 0 0], ![Y 0 0, Y 0 1], ?_, ?_, ?_⟩
    · intro h
      have := congrFun h 0
      simp at this
    · intro h
      have := congrFun h 0
      simp only [Matrix.cons_val_zero, Pi.zero_apply] at this
      exact h00 this
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply]
      · field_simp
      · field_simp
        linear_combination hd

lemma rank_one_dichotomy {u0 u1 v0 v1 y00 y01 y10 y11 : ℂ} (hu : u0 ≠ 0 ∨ u1 ≠ 0)
    (hv : v0 ≠ 0 ∨ v1 ≠ 0) (hdet : y00 * y11 - y01 * y10 = 0)
    (hβ : u1 * v1 * y00 - u1 * v0 * y01 - u0 * v1 * y10 + u0 * v0 * y11 = 0) :
    (u1 * y00 - u0 * y10 = 0 ∧ u1 * y01 - u0 * y11 = 0) ∨
      (y00 * v1 - y01 * v0 = 0 ∧ y10 * v1 - y11 * v0 = 0) := by
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · have hp : (u1 * y00 - u0 * y10) * (y00 * v1 - y01 * v0) = 0 := by
      linear_combination y00 * hβ - u0 * v0 * hdet
    rcases mul_eq_zero.mp hp with h1 | h1
    · have h2 : (u1 * y01 - u0 * y11) * v0 = 0 := by linear_combination v1 * h1 - hβ
      exact Or.inl ⟨h1, (mul_eq_zero.mp h2).resolve_right hv⟩
    · have h2 : u0 * (y10 * v1 - y11 * v0) = 0 := by linear_combination u1 * h1 - hβ
      exact Or.inr ⟨h1, (mul_eq_zero.mp h2).resolve_left hu⟩
  · have hp : (u1 * y01 - u0 * y11) * (y00 * v1 - y01 * v0) = 0 := by
      linear_combination y01 * hβ - u0 * v1 * hdet
    rcases mul_eq_zero.mp hp with h1 | h1
    · have h2 : (u1 * y00 - u0 * y10) * v1 = 0 := by linear_combination hβ + v0 * h1
      exact Or.inl ⟨(mul_eq_zero.mp h2).resolve_right hv, h1⟩
    · have h2 : u0 * (y10 * v1 - y11 * v0) = 0 := by linear_combination u1 * h1 - hβ
      exact Or.inr ⟨h1, (mul_eq_zero.mp h2).resolve_left hu⟩
  · have hp : (u1 * y00 - u0 * y10) * (y10 * v1 - y11 * v0) = 0 := by
      linear_combination y10 * hβ - u1 * v0 * hdet
    rcases mul_eq_zero.mp hp with h1 | h1
    · have h2 : (u1 * y01 - u0 * y11) * v0 = 0 := by linear_combination v1 * h1 - hβ
      exact Or.inl ⟨h1, (mul_eq_zero.mp h2).resolve_right hv⟩
    · have h2 : u1 * (y00 * v1 - y01 * v0) = 0 := by linear_combination hβ + u0 * h1
      exact Or.inr ⟨(mul_eq_zero.mp h2).resolve_left hu, h1⟩
  · have hp : (u1 * y01 - u0 * y11) * (y10 * v1 - y11 * v0) = 0 := by
      linear_combination y11 * hβ - u1 * v1 * hdet
    rcases mul_eq_zero.mp hp with h1 | h1
    · have h2 : (u1 * y00 - u0 * y10) * v1 = 0 := by linear_combination hβ + v0 * h1
      exact Or.inl ⟨(mul_eq_zero.mp h2).resolve_right hv, h1⟩
    · have h2 : u1 * (y00 * v1 - y01 * v0) = 0 := by linear_combination hβ + u0 * h1
      exact Or.inr ⟨(mul_eq_zero.mp h2).resolve_left hu, h1⟩

lemma ne_zero_components {u : Fin 2 → ℂ} (hu : u ≠ 0) : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
  by_contra h
  push Not at h
  apply hu
  ext i
  fin_cases i
  exacts [h.1, h.2]

def LeftCondition (u : Fin 2 → ℂ) (y : Fin 2 × Fin 2 → ℂ) : Prop :=
  u 1 * y (0, 0) - u 0 * y (1, 0) = 0 ∧ u 1 * y (0, 1) - u 0 * y (1, 1) = 0

def RightCondition (v : Fin 2 → ℂ) (y : Fin 2 × Fin 2 → ℂ) : Prop :=
  y (0, 0) * v 1 - y (0, 1) * v 0 = 0 ∧ y (1, 0) * v 1 - y (1, 1) * v 0 = 0

lemma left_or_right_condition {M : TwoQubitMatrix} (h0 : M ≠ 0)
    (hne : ∀ x, (toSquare (M *ᵥ x)).det = 0) :
    ∃ u v : Fin 2 → ℂ, u ≠ 0 ∧ v ≠ 0 ∧
      ((∀ x, LeftCondition u (M *ᵥ x)) ∨ ∀ x, RightCondition v (M *ᵥ x)) := by
  obtain ⟨x₀, hx₀⟩ : ∃ x, M *ᵥ x ≠ 0 := by
    by_contra h
    push Not at h
    exact h0 (Matrix.ext_of_mulVec_single fun i => by rw [h, zero_mulVec])
  have hY₀ : toSquare (M *ᵥ x₀) ≠ 0 := by
    intro h
    apply hx₀
    funext ⟨a, b⟩
    exact congrFun (congrFun h a) b
  obtain ⟨u, v, hu, hv, hY⟩ := exists_rank_one hY₀ (hne x₀)
  have hdich : ∀ x, LeftCondition u (M *ᵥ x) ∨ RightCondition v (M *ᵥ x) := by
    intro x
    have hdet := hne x
    have hsum := hne (x₀ + x)
    rw [det_fin_two] at hdet hsum
    simp only [toSquare_apply, mulVec_add, Pi.add_apply] at hdet hsum
    have hY' : ∀ a b, (M *ᵥ x₀) (a, b) = u a * v b := fun a b => by
      have e := congrFun (congrFun hY a) b
      rwa [toSquare_apply, vecMulVec_apply] at e
    simp only [hY'] at hsum
    exact rank_one_dichotomy (ne_zero_components hu) (ne_zero_components hv) hdet
      (by linear_combination hsum - hdet)
  refine ⟨u, v, hu, hv, ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ := hc
  have r₁ := (hdich x₁).resolve_left hx₁
  have l₂ := (hdich x₂).resolve_right hx₂
  rcases hdich (x₁ + x₂) with h | h
  · apply hx₁
    simp only [LeftCondition, mulVec_add, Pi.add_apply] at h l₂ ⊢
    exact ⟨by linear_combination h.1 - l₂.1, by linear_combination h.2 - l₂.2⟩
  · apply hx₂
    simp only [RightCondition, mulVec_add, Pi.add_apply] at h r₁ ⊢
    exact ⟨by linear_combination h.1 - r₁.1, by linear_combination h.2 - r₁.2⟩

lemma star_mul_self_ne_zero {z : ℂ} (hz : z ≠ 0) : z * star z ≠ 0 :=
  mul_ne_zero hz (star_ne_zero.mpr hz)

lemma zero_le_inv_mul_star (z : ℂ) : (0 : ℂ) ≤ (z * star z)⁻¹ := by
  rw [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_inv]
  exact Complex.zero_le_real.mpr (inv_nonneg.mpr (Complex.normSq_nonneg z))

lemma isLeftProduct_of_condition {M : TwoQubitMatrix} (hM : M.PosSemidef) (h0 : M ≠ 0)
    {u : Fin 2 → ℂ} (hu : u ≠ 0) (hL : ∀ x, LeftCondition u (M *ᵥ x)) : IsLeftProduct M := by
  have hcol : ∀ a k b c, M (a, b) c * u k = u a * M (k, b) c := by
    intro a k b c
    have hc : ∀ r, (M *ᵥ Pi.single c 1) r = M r c := fun r => by
      rw [mulVec_single_one]
      rfl
    have h := hL (Pi.single c 1)
    simp only [LeftCondition, hc] at h
    have key : ∀ b, M (0, b) c * u 1 = u 0 * M (1, b) c :=
      Fin.forall_fin_two.mpr ⟨by linear_combination h.1, by linear_combination h.2⟩
    have key' : ∀ b, M (1, b) c * u 0 = u 1 * M (0, b) c :=
      Fin.forall_fin_two.mpr ⟨by linear_combination -h.1, by linear_combination -h.2⟩
    fin_cases a <;> fin_cases k
    exacts [mul_comm _ _, key b, key' b, mul_comm _ _]
  have hH : ∀ r c, star (M c r) = M r c := fun r c => hM.1.apply r c
  obtain ⟨k, hk⟩ : ∃ k, u k ≠ 0 := by
    rcases ne_zero_components hu with h | h
    exacts [⟨0, h⟩, ⟨1, h⟩]
  set B : Matrix (Fin 2) (Fin 2) ℂ :=
    (u k * star (u k))⁻¹ • M.submatrix (fun b => (k, b)) (fun b => (k, b)) with hBdef
  have hform : M = vecMulVec u (star u) ⊗ₖ B := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    rw [kronecker_apply, vecMulVec_apply, hBdef, Matrix.smul_apply, submatrix_apply,
      Pi.star_apply, smul_eq_mul]
    have e1 := hcol a k b (a', b')
    have e2 := hcol a' k b' (k, b)
    have e3 : M (k, b) (a', b') * star (u k) = star (u a') * M (k, b) (k, b') := by
      have := congrArg star e2
      rw [star_mul', star_mul', hH, hH] at this
      linear_combination this
    have hk' := star_mul_self_ne_zero hk
    rw [inv_mul_eq_div, mul_div_assoc', eq_div_iff hk']
    linear_combination star (u k) * e1 + u a * e3
  have hB0 : B ≠ 0 := by
    intro hB
    apply h0
    rw [hform, hB, kronecker_zero]
  refine ⟨u, B, hu, ?_, hB0, hform⟩
  exact (hM.submatrix _).smul (zero_le_inv_mul_star (u k))

lemma isRightProduct_of_condition {M : TwoQubitMatrix} (hM : M.PosSemidef) (h0 : M ≠ 0)
    {v : Fin 2 → ℂ} (hv : v ≠ 0) (hR : ∀ x, RightCondition v (M *ᵥ x)) : IsRightProduct M := by
  have hrow : ∀ a b k c, M (a, b) c * v k = v b * M (a, k) c := by
    intro a b k c
    have hc : ∀ r, (M *ᵥ Pi.single c 1) r = M r c := fun r => by
      rw [mulVec_single_one]
      rfl
    have h := hR (Pi.single c 1)
    simp only [RightCondition, hc] at h
    have key : ∀ a, M (a, 0) c * v 1 = v 0 * M (a, 1) c :=
      Fin.forall_fin_two.mpr ⟨by linear_combination h.1, by linear_combination h.2⟩
    have key' : ∀ a, M (a, 1) c * v 0 = v 1 * M (a, 0) c :=
      Fin.forall_fin_two.mpr ⟨by linear_combination -h.1, by linear_combination -h.2⟩
    fin_cases b <;> fin_cases k
    exacts [mul_comm _ _, key a, key' a, mul_comm _ _]
  have hH : ∀ r c, star (M c r) = M r c := fun r c => hM.1.apply r c
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    rcases ne_zero_components hv with h | h
    exacts [⟨0, h⟩, ⟨1, h⟩]
  set B : Matrix (Fin 2) (Fin 2) ℂ :=
    (v k * star (v k))⁻¹ • M.submatrix (fun a => (a, k)) (fun a => (a, k)) with hBdef
  have hform : M = B ⊗ₖ vecMulVec v (star v) := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    rw [kronecker_apply, vecMulVec_apply, hBdef, Matrix.smul_apply, submatrix_apply,
      Pi.star_apply, smul_eq_mul]
    have e1 := hrow a b k (a', b')
    have e2 := hrow a' b' k (a, k)
    have e3 : M (a, k) (a', b') * star (v k) = star (v b') * M (a, k) (a', k) := by
      have := congrArg star e2
      rw [star_mul', star_mul', hH, hH] at this
      linear_combination this
    have hk' := star_mul_self_ne_zero hk
    rw [inv_mul_eq_div, div_mul_eq_mul_div, eq_div_iff hk']
    linear_combination star (v k) * e1 + v b * e3
  have hB0 : B ≠ 0 := by
    intro hB
    apply h0
    rw [hform, hB, zero_kronecker]
  refine ⟨v, B, hv, ?_, hB0, hform⟩
  exact (hM.submatrix _).smul (zero_le_inv_mul_star (v k))

theorem twoQubitRangeClassification : TwoQubitRangeClassification := by
  intro M hM h0
  refine ⟨?_, fun he => ⟨fun hl => ?_, fun hr => ?_⟩⟩
  · by_cases hd : M.det = 0
    · by_cases he : HasEntangledRange M
      · exact Or.inr (Or.inr (Or.inr ⟨hd, he⟩))
      · have hne : ∀ x, (toSquare (M *ᵥ x)).det = 0 := fun x => by
          by_contra h
          exact he ⟨x, h⟩
        obtain ⟨u, v, hu, hv, h | h⟩ := left_or_right_condition h0 hne
        · exact Or.inr (Or.inl (isLeftProduct_of_condition hM h0 hu h))
        · exact Or.inr (Or.inr (Or.inl (isRightProduct_of_condition hM h0 hv h)))
    · exact Or.inl (hM.posDef_iff_det_ne_zero.mpr hd)
  · obtain ⟨x, hx⟩ := he
    exact hx (det_toSquare_of_left hl x)
  · obtain ⟨x, hx⟩ := he
    exact hx (det_toSquare_of_right hr x)

end B0156
