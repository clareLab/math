module

public import B0110.Frobenius
public import B0110.Reality
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

namespace B0110

open Matrix B0042 B0042.Statements Statements
open scoped ComplexOrder

noncomputable section

section PositiveDefinite

variable {T : Type} [Fintype T] [DecidableEq T]

omit [DecidableEq T] in
theorem im_star_dotProduct_mulVec_eq_zero {A : Matrix T T ℂ} (hA : A.IsHermitian) (x : T → ℂ) :
    (star x ⬝ᵥ (A *ᵥ x)).im = 0 := by
  have h : star x ⬝ᵥ (A *ᵥ x) = star (star x ⬝ᵥ (A *ᵥ x)) := by
    conv_lhs => rw [star_dotProduct_mulVec_of_isHermitian hA, star_dotProduct_comm]
  exact Complex.conj_eq_iff_im.1 (by rw [← Complex.star_def]; exact h.symm)

theorem re_star_dotProduct_mulVec_ge {A : Matrix T T ℂ} (hA : A.IsHermitian) {m : ℝ}
    (hm : ∀ j, m ≤ hA.eigenvalues j) (x : T → ℂ) :
    m * sqNorm x ≤ (star x ⬝ᵥ (A *ᵥ x)).re := by
  have he := isOrthonormalEigenbasis_eigenvectorBasis hA
  have h1 : star x ⬝ᵥ (A *ᵥ x) = ∑ j, (hA.eigenvalues j : ℂ) *
      ((‖star (⇑(hA.eigenvectorBasis j)) ⬝ᵥ x‖ ^ 2 : ℝ) : ℂ) := by
    conv_lhs => rw [eq_sum_eigen he]
    rw [star_dotProduct_sum_smul_vecMulVec]
  rw [h1, Complex.re_sum, ← sum_norm_sq_dotProduct he.compl x, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_right (hm j) (sq_nonneg _)

omit [DecidableEq T] in
theorem norm_star_dotProduct_mulVec_le (E : Matrix T T ℂ) {ε : ℝ} (hE : ∀ i j, ‖E i j‖ ≤ ε)
    (x : T → ℂ) : ‖star x ⬝ᵥ (E *ᵥ x)‖ ≤ ε * (Fintype.card T * sqNorm x) := by
  have h1 : ‖star x ⬝ᵥ (E *ᵥ x)‖ ≤ ∑ i, ‖x i‖ * ∑ j, ε * ‖x j‖ := by
    simp only [dotProduct, mulVec]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, Pi.star_apply, norm_star]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hE i j) (norm_nonneg _)
  have h2 : ∑ i, ‖x i‖ * ∑ j, ε * ‖x j‖ = ε * (∑ i, ‖x i‖) ^ 2 := by
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have h3 : (∑ i, ‖x i‖) ^ 2 ≤ Fintype.card T * sqNorm x := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖x i‖)
    rw [Finset.card_univ] at this
    exact this
  rcases isEmpty_or_nonempty T with hT | hT
  · simp [Fintype.card_eq_zero]
  · obtain ⟨i⟩ := hT
    have hε : 0 ≤ ε := (norm_nonneg _).trans (hE i i)
    calc ‖star x ⬝ᵥ (E *ᵥ x)‖ ≤ ε * (∑ i, ‖x i‖) ^ 2 := h1.trans h2.le
      _ ≤ ε * (Fintype.card T * sqNorm x) := mul_le_mul_of_nonneg_left h3 hε

theorem posDef_of_near {A : Matrix T T ℂ} (hA : A.PosDef) :
    ∃ ε > 0, ∀ B : Matrix T T ℂ, B.IsHermitian → (∀ i j, ‖B i j - A i j‖ ≤ ε) → B.PosDef := by
  rcases isEmpty_or_nonempty T with hT | hT
  · refine ⟨1, one_pos, fun B hB _ => posDef_iff_dotProduct_mulVec.2 ⟨hB, fun x hx => ?_⟩⟩
    exact absurd (Subsingleton.elim x 0) hx
  set m := Finset.univ.inf' Finset.univ_nonempty hA.isHermitian.eigenvalues
  have hm : 0 < m := (Finset.lt_inf'_iff _).2 fun j _ => hA.eigenvalues_pos j
  have hmj : ∀ j, m ≤ hA.isHermitian.eigenvalues j :=
    fun j => Finset.inf'_le _ (Finset.mem_univ j)
  have hn : 0 < (Fintype.card T : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨m / (2 * Fintype.card T), by positivity,
    fun B hB hBA => posDef_iff_dotProduct_mulVec.2 ⟨hB, fun x hx => ?_⟩⟩
  have hx2 : 0 < sqNorm x := sqNorm_pos hx
  have hlow := re_star_dotProduct_mulVec_ge hA.isHermitian hmj x
  have hsplit : star x ⬝ᵥ (B *ᵥ x) = star x ⬝ᵥ (A *ᵥ x) + star x ⬝ᵥ ((B - A) *ᵥ x) := by
    rw [sub_mulVec, dotProduct_sub, add_sub_cancel]
  have hE := norm_star_dotProduct_mulVec_le (B - A) (fun i j => by
    rw [Matrix.sub_apply]; exact hBA i j) x
  have hval : m / (2 * Fintype.card T) * (Fintype.card T * sqNorm x) = m * sqNorm x / 2 := by
    field_simp
  have hre := (abs_le.1 (Complex.abs_re_le_norm (star x ⬝ᵥ ((B - A) *ᵥ x)))).1
  have hpos : 0 < (star x ⬝ᵥ (B *ᵥ x)).re := by
    rw [hsplit, Complex.add_re]
    have : 0 < m * sqNorm x := mul_pos hm hx2
    linarith [hval, hE, hre, hlow]
  exact Complex.lt_def.2 ⟨by rw [Complex.zero_re]; exact hpos,
    by rw [Complex.zero_im, im_star_dotProduct_mulVec_eq_zero hB]⟩

omit [DecidableEq T] in
theorem posDef_smul_add_smul {A B : Matrix T T ℂ} (hA : A.PosDef) (hB : B.PosDef) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) : ((a : ℂ) • A + (b : ℂ) • B).PosDef := by
  refine posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x hx => ?_⟩
  · unfold IsHermitian
    rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, hA.isHermitian.eq,
      hB.isHermitian.eq, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
  have h1 := Complex.lt_def.1 (hA.dotProduct_mulVec_pos hx)
  have h2 := Complex.lt_def.1 (hB.dotProduct_mulVec_pos hx)
  rw [Complex.zero_re, Complex.zero_im] at h1 h2
  rw [add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  refine Complex.lt_def.2 ⟨?_, ?_⟩
  · rw [Complex.zero_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    rcases ha.lt_or_eq with ha' | ha'
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' h1.1) (mul_nonneg hb h2.1.le)
    · rw [← ha'] at hab ⊢
      rw [zero_mul, zero_add]
      exact mul_pos (by linarith) h2.1
  · rw [Complex.zero_im, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, ← h1.2,
      ← h2.2, mul_zero, mul_zero, add_zero]

end PositiveDefinite

section Coordinates

variable {V : Type} [Fintype V] [DecidableEq V]

def hermitianCoordinatesInv (x₀ : V) (A : Matrix V V ℂ) : {p : V × V // p ≠ (x₀, x₀)} → ℝ :=
  fun p => if p.1.1 = p.1.2 then (A p.1.1 p.1.2).re else (A p.1.1 p.1.2).re + (A p.1.1 p.1.2).im

theorem isHermitian_hermitianCoordinates (x₀ : V) (c : {p : V × V // p ≠ (x₀, x₀)} → ℝ) :
    (hermitianCoordinates x₀ c).IsHermitian := by
  ext x y
  simp only [conjTranspose_apply]
  by_cases hxy : x = y
  · subst hxy
    by_cases hx : x = x₀
    · subst hx
      simp [hermitianCoordinates]
    · simp [hermitianCoordinates, hx]
  · have hyx : y ≠ x := Ne.symm hxy
    simp only [hermitianCoordinates, hxy, hyx, dite_false]
    apply Complex.ext <;> first | (simp; done) | (simp; ring)

theorem trace_hermitianCoordinates (x₀ : V) (c : {p : V × V // p ≠ (x₀, x₀)} → ℝ) :
    (hermitianCoordinates x₀ c).trace = 1 := by
  rw [Matrix.trace, Fintype.sum_eq_add_sum_subtype_ne _ x₀]
  have h2 : ∀ z : {z : V // z ≠ x₀}, diag (hermitianCoordinates x₀ c) z.1 =
      (c ⟨(z.1, z.1), fun h => z.2 (Prod.ext_iff.1 h).1⟩ : ℂ) := fun z => by
    simp [hermitianCoordinates, z.2]
  rw [Finset.sum_congr rfl fun z _ => h2 z]
  simp [hermitianCoordinates]

theorem hermitianCoordinatesInv_hermitianCoordinates (x₀ : V)
    (c : {p : V × V // p ≠ (x₀, x₀)} → ℝ) :
    hermitianCoordinatesInv x₀ (hermitianCoordinates x₀ c) = c := by
  funext ⟨⟨x, y⟩, h⟩
  simp only [hermitianCoordinatesInv]
  by_cases hxy : x = y
  · subst hxy
    have hx : x ≠ x₀ := fun hx => h (by rw [hx])
    simp [hermitianCoordinates, hx]
  · simp [hermitianCoordinates, hxy]
    ring

theorem hermitianCoordinates_hermitianCoordinatesInv (x₀ : V) {A : Matrix V V ℂ}
    (hA : A.IsHermitian) (htr : A.trace = 1) :
    hermitianCoordinates x₀ (hermitianCoordinatesInv x₀ A) = A := by
  have hdiag : ∀ x, ((A x x).re : ℂ) = A x x := fun x => hA.coe_re_apply_self x
  ext x y
  by_cases hxy : x = y
  · subst hxy
    by_cases hx : x = x₀
    · subst hx
      have h1 := htr
      rw [Matrix.trace, Fintype.sum_eq_add_sum_subtype_ne _ x] at h1
      simp only [diag_apply] at h1
      have h2 : ∑ z : {z : V // z ≠ x}, ((A z.1 z.1).re : ℂ) = ∑ z : {z // z ≠ x}, A z.1 z.1 :=
        Finset.sum_congr rfl fun z _ => hdiag z.1
      simp only [hermitianCoordinates, hermitianCoordinatesInv, dite_true, ite_true]
      rw [h2]
      linear_combination -h1
    · simp [hermitianCoordinates, hermitianCoordinatesInv, hx, hdiag]
  · have hyx : A y x = star (A x y) := (hA.apply y x).symm
    simp only [hermitianCoordinates, hermitianCoordinatesInv, hxy, Ne.symm hxy, dite_false,
      ite_false, hyx]
    apply Complex.ext <;> first | (simp; done) | (simp; ring)

theorem existsUnique_hermitianCoordinates (x₀ : V) {A : Matrix V V ℂ} (hA : A.IsHermitian)
    (htr : A.trace = 1) : ∃! c, hermitianCoordinates x₀ c = A :=
  ⟨hermitianCoordinatesInv x₀ A, hermitianCoordinates_hermitianCoordinatesInv x₀ hA htr,
    fun c hc => by rw [← hc, hermitianCoordinatesInv_hermitianCoordinates]⟩

theorem continuous_hermitianCoordinates_apply (x₀ x y : V) :
    Continuous fun c : {p : V × V // p ≠ (x₀, x₀)} → ℝ => hermitianCoordinates x₀ c x y := by
  by_cases hxy : x = y
  · by_cases hx : x = x₀
    · simp only [hermitianCoordinates, dite_eq_left hxy, dite_eq_left hx]
      fun_prop
    · simp only [hermitianCoordinates, dite_eq_left hxy, dite_eq_right hx]
      fun_prop
  · simp only [hermitianCoordinates, dite_eq_right hxy]
    fun_prop

theorem hermitianCoordinates_add_smul (x₀ : V) (p v : {p : V × V // p ≠ (x₀, x₀)} → ℝ)
    (s : ℝ) : hermitianCoordinates x₀ (p + s • v) = hermitianCoordinates x₀ p +
      (s : ℂ) • (hermitianCoordinates x₀ v - hermitianCoordinates x₀ 0) := by
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  by_cases hxy : x = y
  · by_cases hx : x = x₀
    · simp only [hermitianCoordinates, dite_eq_left hxy, dite_eq_left hx, Pi.add_apply,
        Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      push_cast
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
      ring
    · simp only [hermitianCoordinates, dite_eq_left hxy, dite_eq_right hx, Pi.add_apply,
        Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      push_cast
      ring
  · simp only [hermitianCoordinates, dite_eq_right hxy, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul]
    push_cast
    ring

theorem isOpen_setOf_posDef (x₀ : V) :
    IsOpen {c : {p : V × V // p ≠ (x₀, x₀)} → ℝ | (hermitianCoordinates x₀ c).PosDef} := by
  refine isOpen_iff_mem_nhds.2 fun c₁ hc₁ => ?_
  obtain ⟨ε, hε, hB⟩ := posDef_of_near hc₁
  have h : ∀ x y, ∀ᶠ c in nhds c₁,
      ‖hermitianCoordinates x₀ c x y - hermitianCoordinates x₀ c₁ x y‖ < ε := by
    intro x y
    have := Metric.tendsto_nhds.1 ((continuous_hermitianCoordinates_apply x₀ x y).tendsto c₁) ε hε
    simpa [dist_eq_norm] using this
  have h2 : ∀ᶠ c in nhds c₁, ∀ x y,
      ‖hermitianCoordinates x₀ c x y - hermitianCoordinates x₀ c₁ x y‖ < ε :=
    Filter.eventually_all.2 fun x => Filter.eventually_all.2 fun y => h x y
  filter_upwards [h2] with c hc
  exact hB _ (isHermitian_hermitianCoordinates x₀ c) fun i j => (hc i j).le

theorem ordConnected_setOf_posDef_line (x₀ : V) (p v : {p : V × V // p ≠ (x₀, x₀)} → ℝ) :
    Set.OrdConnected {s : ℝ | (hermitianCoordinates x₀ (p + s • v)).PosDef} := by
  refine ⟨fun s₁ h₁ s₂ h₂ s hs => ?_⟩
  rcases hs.1.eq_or_lt with h | h
  · rw [← h]
    exact h₁
  rcases hs.2.eq_or_lt with h' | h'
  · rw [h']
    exact h₂
  have hlt : s₁ < s₂ := h.trans h'
  have hD : s₂ - s₁ ≠ 0 := by linarith
  obtain ⟨a, b, ha, hb, hab, hs'⟩ : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧
      a * s₁ + b * s₂ = s := by
    refine ⟨(s₂ - s) / (s₂ - s₁), (s - s₁) / (s₂ - s₁), div_nonneg (by linarith) (by linarith),
      div_nonneg (by linarith) (by linarith), ?_, ?_⟩
    · rw [← add_div, div_eq_one_iff_eq hD]
      ring
    · field_simp
      ring
  have e1 : (a : ℂ) + b = 1 := by exact_mod_cast hab
  have e2 : (a : ℂ) * s₁ + b * s₂ = s := by exact_mod_cast hs'
  have key : hermitianCoordinates x₀ (p + s • v) = (a : ℂ) • hermitianCoordinates x₀ (p + s₁ • v) +
      (b : ℂ) • hermitianCoordinates x₀ (p + s₂ • v) := by
    rw [hermitianCoordinates_add_smul, hermitianCoordinates_add_smul,
      hermitianCoordinates_add_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    linear_combination (-(hermitianCoordinates x₀ p i j)) * e1 -
      (hermitianCoordinates x₀ v i j - hermitianCoordinates x₀ 0 i j) * e2
  show (hermitianCoordinates x₀ (p + s • v)).PosDef
  rw [key]
  exact posDef_smul_add_smul h₁ h₂ ha hb (by linarith)

end Coordinates

end

end B0110
