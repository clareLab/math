module

public import B0079.Matrix.Positivity
public import B0073.Matrix.Range

@[expose] public section

namespace B0079

open B0073 Finset Matrix Module
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem hermitianForm_one_eq_sum (x : n → ℂ) : hermitianForm 1 x = ∑ j, ‖x j‖ ^ 2 := by
  rw [hermitianForm, one_mulVec, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

noncomputable def frobenius (Z : Matrix n n ℂ) : ℝ :=
  ∑ i, hermitianForm 1 (fun j => Z j i)

theorem frobenius_eq (Z : Matrix n n ℂ) : frobenius Z = ∑ i, ∑ j, ‖Z j i‖ ^ 2 := by
  simp only [frobenius, hermitianForm_one_eq_sum]

theorem frobenius_conjTranspose (Z : Matrix n n ℂ) : frobenius Zᴴ = frobenius Z := by
  rw [frobenius_eq, frobenius_eq, Finset.sum_comm]
  simp [Matrix.conjTranspose_apply]

theorem trace_conjTranspose_mul_self (Z : Matrix n n ℂ) : (Zᴴ * Z).trace.re = frobenius Z := by
  rw [frobenius_eq]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.sq_norm, Complex.normSq_apply,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem hermitianForm_one_sub_add {P : Matrix n n ℂ} (x : n → ℂ) :
    hermitianForm P x + hermitianForm (1 - P) x = hermitianForm 1 x := by
  simp only [hermitianForm, sub_mulVec, dotProduct_sub, Complex.sub_re]
  ring

theorem posSemidef_one_sub {P : Matrix n n ℂ} (hP : P.PosSemidef) (hPP : P * P = P) :
    (1 - P).PosSemidef ∧ (1 - P) * (1 - P) = 1 - P := by
  have hPP' : (1 - P) * (1 - P) = 1 - P := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPP]
    abel
  refine ⟨?_, hPP'⟩
  have h : (1 - P)ᴴ * (1 - P) = 1 - P := by
    rw [conjTranspose_sub, conjTranspose_one, hP.isHermitian.eq, hPP']
  rw [← h]
  exact posSemidef_conjTranspose_mul_self _

theorem hermitianForm_le_one {P : Matrix n n ℂ} (hP : P.PosSemidef) (hPP : P * P = P)
    (x : n → ℂ) : hermitianForm 1 (P *ᵥ x) ≤ hermitianForm 1 x := by
  rw [hermitianForm_one_mulVec hP hPP, ← hermitianForm_one_sub_add (P := P) x]
  have := hermitianForm_nonneg (posSemidef_one_sub hP hPP).1 x
  linarith

theorem frobenius_mul_le {P : Matrix n n ℂ} (hP : P.PosSemidef) (hPP : P * P = P)
    (Z : Matrix n n ℂ) : frobenius (P * Z) ≤ frobenius Z := by
  refine Finset.sum_le_sum fun i _ => ?_
  exact hermitianForm_le_one hP hPP (fun j => Z j i)

theorem frobenius_projection {P : Matrix n n ℂ} (hP : P.PosSemidef) (hPP : P * P = P) :
    frobenius P = P.trace.re := by
  rw [← trace_conjTranspose_mul_self, hP.isHermitian.eq, hPP]

omit [DecidableEq n] in
theorem IsFeasiblePair.conjTranspose {X R L : Matrix n n ℂ} (h : IsFeasiblePair X R L) :
    IsFeasiblePair Xᴴ L R := by
  refine ⟨h.2.1, h.1, fun x y => ?_⟩
  have e : star x ⬝ᵥ (Xᴴ *ᵥ y) = star (star y ⬝ᵥ (X *ᵥ x)) := by
    rw [dotProduct_mulVec_eq_conjTranspose Xᴴ x y, conjTranspose_conjTranspose, star_dotProduct]
  rw [e, norm_star, mul_comm (hermitianForm L x)]
  exact h.2.2 y x

omit [DecidableEq n] in
theorem IsFeasiblePair.add {X₁ X₂ R₁ R₂ L₁ L₂ : Matrix n n ℂ} (h₁ : IsFeasiblePair X₁ R₁ L₁)
    (h₂ : IsFeasiblePair X₂ R₂ L₂) : IsFeasiblePair (X₁ + X₂) (R₁ + R₂) (L₁ + L₂) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun x y => ?_⟩
  let X : Bool → Matrix n n ℂ := fun b => cond b X₁ X₂
  let R : Bool → Matrix n n ℂ := fun b => cond b R₁ R₂
  let L : Bool → Matrix n n ℂ := fun b => cond b L₁ L₂
  have hf : ∀ b, IsFeasiblePair (X b) (R b) (L b) := fun b => by
    cases b
    · exact h₂
    · exact h₁
  have h := sum_norm_le_of_feasible univ X R L hf x y
  simp only [Fintype.sum_bool, X, R, L, Bool.cond_true, Bool.cond_false] at h
  have h0 : ‖star x ⬝ᵥ ((X₁ + X₂) *ᵥ y)‖ ≤
      √(hermitianForm (R₁ + R₂) x) * √(hermitianForm (L₁ + L₂) y) := by
    rw [add_mulVec, dotProduct_add]
    exact (norm_add_le _ _).trans h
  rw [← Real.sqrt_mul (hermitianForm_nonneg (h₁.1.add h₂.1) x)] at h0
  have h1 := pow_le_pow_left₀ (norm_nonneg _) h0 2
  rwa [Real.sq_sqrt (mul_nonneg (hermitianForm_nonneg (h₁.1.add h₂.1) x)
    (hermitianForm_nonneg (h₁.2.1.add h₂.2.1) y))] at h1

theorem isFeasiblePair_projection {ι : Type*} [Fintype ι] (G : ι → Matrix n n ℂ)
    {P Q : Matrix n n ℂ} (hP : P.PosSemidef) (hPP : P * P = P) {t : ℝ} (ht : 0 < t) (a : ι) :
    IsFeasiblePair (P * G a * Q) ((t : ℂ) • P)
      (((t⁻¹ : ℝ) : ℂ) • ∑ b, (P * G b * Q)ᴴ * (P * G b * Q)) := by
  have hsum : (∑ b, (P * G b * Q)ᴴ * (P * G b * Q)).PosSemidef :=
    posSemidef_sum univ fun b _ => posSemidef_conjTranspose_mul_self _
  refine ⟨hP.smul (Complex.zero_le_real.2 ht.le),
    hsum.smul (Complex.zero_le_real.2 (inv_pos.2 ht).le), fun x y => ?_⟩
  rw [hermitianForm_smul, hermitianForm_smul, hermitianForm_sum]
  have hform : ∀ b, hermitianForm ((P * G b * Q)ᴴ * (P * G b * Q)) y =
      hermitianForm 1 ((P * G b * Q) *ᵥ y) := fun b => by
    have := hermitianForm_mul_conjTranspose (P * G b * Q)ᴴ y
    rwa [conjTranspose_conjTranspose] at this
  simp only [hform]
  have e : star x ⬝ᵥ ((P * G a * Q) *ᵥ y) = star (P *ᵥ x) ⬝ᵥ ((P * G a * Q) *ᵥ y) := by
    have e1 : (P * G a * Q) *ᵥ y = P *ᵥ ((P * G a * Q) *ᵥ y) := by
      rw [mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP]
    conv_lhs => rw [e1]
    rw [dotProduct_mulVec_eq_conjTranspose P, hP.isHermitian.eq]
  rw [e]
  have h1 := norm_dotProduct_sq_le (P *ᵥ x) ((P * G a * Q) *ᵥ y)
  rw [hermitianForm_one_mulVec hP hPP] at h1
  have h2 : hermitianForm 1 ((P * G a * Q) *ᵥ y) ≤ ∑ b, hermitianForm 1 ((P * G b * Q) *ᵥ y) :=
    Finset.single_le_sum (f := fun b => hermitianForm 1 ((P * G b * Q) *ᵥ y))
      (fun b _ => hermitianForm_one_nonneg _) (Finset.mem_univ a)
  have hx := hermitianForm_nonneg hP x
  calc _ ≤ hermitianForm P x * hermitianForm 1 ((P * G a * Q) *ᵥ y) := h1
    _ ≤ hermitianForm P x * ∑ b, hermitianForm 1 ((P * G b * Q) *ᵥ y) :=
        mul_le_mul_of_nonneg_left h2 hx
    _ = t * hermitianForm P x * (t⁻¹ * ∑ b, hermitianForm 1 ((P * G b * Q) *ᵥ y)) := by
        rw [mul_mul_mul_comm, mul_inv_cancel₀ ht.ne', one_mul]

theorem trace_projection_le {ι : Type*} [Fintype ι] (G : ι → Matrix n n ℂ)
    {P Q : Matrix n n ℂ} (hP : P.PosSemidef) (hPP : P * P = P) (hQ : Q.PosSemidef)
    (hQQ : Q * Q = Q) {t : ℝ} (ht : 0 < t)
    (h1 : ∀ x, ∑ b, hermitianForm 1 ((G b)ᴴ *ᵥ x) ≤ t ^ 2 * hermitianForm 1 x) :
    ((((t⁻¹ : ℝ) : ℂ) • ∑ b, (P * G b * Q)ᴴ * (P * G b * Q))).trace.re ≤ t * P.trace.re := by
  rw [trace_smul, smul_eq_mul, Complex.re_ofReal_mul, trace_sum, Complex.re_sum]
  simp only [trace_conjTranspose_mul_self]
  have hb : ∀ b, frobenius (P * G b * Q) ≤ frobenius ((G b)ᴴ * P) := fun b => by
    rw [← frobenius_conjTranspose, conjTranspose_mul, conjTranspose_mul, hP.isHermitian.eq,
      hQ.isHermitian.eq]
    exact frobenius_mul_le hQ hQQ _
  have hs : ∑ b, frobenius ((G b)ᴴ * P) ≤ t ^ 2 * frobenius P := by
    simp only [frobenius]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    exact le_trans (le_of_eq (Finset.sum_congr rfl fun b _ => rfl)) (h1 (fun j => P j i))
  rw [frobenius_projection hP hPP] at hs
  have hinv := (inv_pos.2 ht).le
  calc t⁻¹ * ∑ b, frobenius (P * G b * Q) ≤ t⁻¹ * (t ^ 2 * P.trace.re) :=
        mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun b _ => hb b).trans hs) hinv
    _ = t * P.trace.re := by
        rw [sq, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]

theorem exists_projection (W : Submodule ℂ (n → ℂ)) :
    ∃ P : Matrix n n ℂ, P.PosSemidef ∧ P * P = P ∧ (∀ x, P *ᵥ x ∈ W) ∧
      (∀ x ∈ W, P *ᵥ x = x) ∧ P.trace.re = finrank ℂ W := by
  set b := Module.finBasis ℂ W
  set B : Matrix n (Fin (finrank ℂ W)) ℂ := Matrix.of fun i k => (b k : n → ℂ) i
  have hB : ∀ v, B *ᵥ v = ∑ k, v k • (b k : n → ℂ) := fun v => by
    ext i
    simp [B, mulVec, dotProduct, mul_comm]
  have hBW : ∀ v, B *ᵥ v ∈ W := fun v => by
    rw [hB]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (b k).2
  have hWB : ∀ x ∈ W, ∃ v, B *ᵥ v = x := fun x hx => by
    refine ⟨b.repr ⟨x, hx⟩, ?_⟩
    rw [hB]
    have := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    exact this
  obtain ⟨P, hP, hPP, hPB, htr, K, hK⟩ := exists_rangeProjection_mul B
  refine ⟨P, hP, hPP, fun x => ?_, fun x hx => ?_, ?_⟩
  · rw [hK, ← mulVec_mulVec]
    exact hBW _
  · obtain ⟨v, rfl⟩ := hWB x hx
    rw [mulVec_mulVec, hPB]
  · rw [htr, Matrix.rank]
    congr 1
    have : LinearMap.range B.mulVecLin = W := by
      ext x
      constructor
      · rintro ⟨v, rfl⟩
        exact hBW v
      · intro hx
        obtain ⟨v, hv⟩ := hWB x hx
        exact ⟨v, hv⟩
    rw [this]

theorem exists_pair_of_bound {ι : Type*} [Fintype ι] (G : ι → Matrix n n ℂ) {t : ℝ}
    (ht : 0 < t) (h1 : ∀ x, ∑ b, hermitianForm 1 ((G b)ᴴ *ᵥ x) ≤ t ^ 2 * hermitianForm 1 x)
    (h2 : ∀ y, ∑ b, hermitianForm 1 (G b *ᵥ y) ≤ t ^ 2 * hermitianForm 1 y) :
    ∃ R L : Matrix n n ℂ, R.PosSemidef ∧ L.PosSemidef ∧ (∀ a, IsFeasiblePair (G a) R L) ∧
      R.trace.re ≤ t * ncRank (fun a => Matrix.toLin' (G a)) ∧
      L.trace.re ≤ t * ncRank (fun a => Matrix.toLin' (G a)) := by
  obtain ⟨U, hU⟩ := exists_ncRank_eq (fun a => Matrix.toLin' (G a))
  set V := imageSum (fun a => Matrix.toLin' (G a)) U
  obtain ⟨D, hD, hDD, -, hDV, hDtr⟩ := exists_projection V
  obtain ⟨E, hE, hEE, hEU, -, hEtr⟩ := exists_projection U
  obtain ⟨hD', hDD'⟩ := posSemidef_one_sub hD hDD
  obtain ⟨hF, hFF⟩ := posSemidef_one_sub hE hEE
  have hdec : ∀ a, G a = D * G a * 1 + (1 - D) * G a * (1 - E) := fun a => by
    have h0 : (1 - D) * G a * E = 0 := by
      refine Matrix.toLin'.injective (LinearMap.ext fun y => ?_)
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, zero_mulVec, ← mulVec_mulVec,
        ← mulVec_mulVec, sub_mulVec, one_mulVec]
      have hv : G a *ᵥ (E *ᵥ y) ∈ V := by
        have := apply_mem_imageSum (fun a => Matrix.toLin' (G a)) a (hEU y)
        rwa [Matrix.toLin'_apply] at this
      rw [hDV _ hv, sub_self]
    rw [Matrix.mul_one, Matrix.mul_sub, Matrix.mul_one, h0, sub_zero, Matrix.sub_mul,
      Matrix.one_mul]
    abel
  have hGc : ∀ y, ∑ b, hermitianForm 1 (((G b)ᴴ)ᴴ *ᵥ y) ≤ t ^ 2 * hermitianForm 1 y := by
    simpa only [conjTranspose_conjTranspose] using h2
  set R₂ := (((t⁻¹ : ℝ) : ℂ) • ∑ b, ((1 - E) * (G b)ᴴ * (1 - D))ᴴ *
    ((1 - E) * (G b)ᴴ * (1 - D)))
  set L₁ := (((t⁻¹ : ℝ) : ℂ) • ∑ b, (D * G b * 1)ᴴ * (D * G b * 1))
  rw [Module.finrank_fintype_fun_eq_card] at hU
  have hle : finrank ℂ U ≤ Fintype.card n := by
    have := Submodule.finrank_le U
    rwa [Module.finrank_fintype_fun_eq_card] at this
  have hν : (ncRank (fun a => Matrix.toLin' (G a)) : ℝ) =
      Fintype.card n - finrank ℂ U + finrank ℂ V := by
    rw [← hU, Nat.cast_add, Nat.cast_sub hle]
  have htrF : (1 - E).trace.re = Fintype.card n - finrank ℂ U := by
    rw [trace_sub, Complex.sub_re, hEtr, trace_one]
    simp
  have hpair : ∀ a, IsFeasiblePair (G a) ((t : ℂ) • D + R₂) (L₁ + (t : ℂ) • (1 - E)) := by
    intro a
    have h : IsFeasiblePair ((1 - E) * (G a)ᴴ * (1 - D))ᴴ R₂ ((t : ℂ) • (1 - E)) :=
      IsFeasiblePair.conjTranspose (isFeasiblePair_projection (fun b => (G b)ᴴ) hF hFF ht a)
    have e : ((1 - E) * (G a)ᴴ * (1 - D))ᴴ = (1 - D) * G a * (1 - E) := by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        hD'.isHermitian.eq, hF.isHermitian.eq, Matrix.mul_assoc]
    rw [e] at h
    rw [hdec a]
    exact IsFeasiblePair.add (isFeasiblePair_projection G hD hDD ht a) h
  have hr : R₂.trace.re ≤ t * (1 - E).trace.re :=
    trace_projection_le (fun b => (G b)ᴴ) hF hFF hD' hDD' ht hGc
  have hl : L₁.trace.re ≤ t * D.trace.re :=
    trace_projection_le G hD hDD PosSemidef.one (Matrix.mul_one 1) ht h1
  have ht' : (0 : ℂ) ≤ ((t⁻¹ : ℝ) : ℂ) := Complex.zero_le_real.2 (inv_pos.2 ht).le
  have hR₂ : R₂.PosSemidef :=
    (posSemidef_sum univ fun b _ => posSemidef_conjTranspose_mul_self _).smul ht'
  have hL₁ : L₁.PosSemidef :=
    (posSemidef_sum univ fun b _ => posSemidef_conjTranspose_mul_self _).smul ht'
  have htc : (0 : ℂ) ≤ (t : ℂ) := Complex.zero_le_real.2 ht.le
  clear_value R₂ L₁
  have hs : ∀ X : Matrix n n ℂ, ((t : ℂ) • X).trace.re = t * X.trace.re := fun X => by
    rw [trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  refine ⟨(t : ℂ) • D + R₂, L₁ + (t : ℂ) • (1 - E), (hD.smul htc).add hR₂,
    hL₁.add (hF.smul htc), hpair, ?_, ?_⟩
  · rw [trace_add, Complex.add_re, hs, hDtr, hν]
    rw [htrF] at hr
    linarith
  · rw [trace_add, Complex.add_re, hs, htrF, hν]
    rw [hDtr] at hl
    linarith

end B0079
