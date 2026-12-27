module

public import B0059.Basic.Chars

@[expose] public section

namespace B0059

open Matrix

noncomputable section

variable {ι : Type} [Fintype ι]

def phaseVec (θ : ι → ZMod 3) (u : ι) : ℂ :=
  (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) * ZMod.stdAddChar (θ u)

abbrev PhaseIdx (ι : Type) : Type := (ι → ZMod 3) ⊕ (ι × ι)

def phaseCoef [DecidableEq ι] : PhaseIdx ι → ℝ
  | .inl _ => (Fintype.card ι : ℝ) / 3 ^ Fintype.card ι
  | .inr p => if p.1 = p.2 then 0 else -(Fintype.card ι : ℝ)⁻¹

def phaseLeft [DecidableEq ι] : PhaseIdx ι → ι → ℂ
  | .inl θ => phaseVec θ
  | .inr p => Pi.single p.1 1

def phaseRight [DecidableEq ι] : PhaseIdx ι → ι → ℂ
  | .inl θ => star (phaseVec θ)
  | .inr p => Pi.single p.2 1

theorem star_phaseVec (θ : ι → ZMod 3) (u : ι) :
    star (phaseVec θ u) =
      (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) * ZMod.stdAddChar (-θ u) := by
  rw [phaseVec, star_mul', star_ofReal', star_stdAddChar]

theorem phaseVec_quad (θ : ι → ZMod 3) (u v u' v' : ι) :
    phaseVec θ u * star (phaseVec θ u') * (star (phaseVec θ v) * phaseVec θ v') =
      (((Fintype.card ι : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) * ZMod.stdAddChar (θ u - θ u' - θ v + θ v') := by
  have hs : ((Real.sqrt (Fintype.card ι))⁻¹ * (Real.sqrt (Fintype.card ι))⁻¹ : ℝ) =
      (Fintype.card ι : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hS : (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) = (((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, hs]
  have e : θ u - θ u' - θ v + θ v' = θ u + -θ u' + (-θ v + θ v') := by ring
  rw [star_phaseVec, star_phaseVec, phaseVec, phaseVec, e, AddChar.map_add_eq_mul,
    AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, Complex.ofReal_pow, ← hS]
  ring

theorem sqNorm_phaseVec [Nonempty ι] (θ : ι → ZMod 3) : sqNorm (phaseVec θ) = 1 := by
  have hD : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have h : ∀ u, ‖phaseVec θ u‖ ^ 2 = (Fintype.card ι : ℝ)⁻¹ := by
    intro u
    rw [phaseVec, norm_mul, norm_stdAddChar, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
  simp only [sqNorm, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ hD.ne'

theorem sqNorm_star {κ : Type} [Fintype κ] (v : κ → ℂ) : sqNorm (star v) = sqNorm v := by
  simp only [sqNorm, Pi.star_apply, norm_star]

def indic [DecidableEq ι] (u t : ι) : ZMod 3 := if u = t then 1 else 0

theorem eval_sum [DecidableEq ι] (θ : ι → ZMod 3) (u : ι) : ∑ t, θ t * indic u t = θ u := by
  simp [indic]

theorem exponent_eq [DecidableEq ι] (θ : ι → ZMod 3) (u v u' v' : ι) :
    θ u - θ u' - θ v + θ v' =
      ∑ t, θ t * (indic u t - indic u' t - indic v t + indic v' t) := by
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, eval_sum]

theorem phase_theta_sum [DecidableEq ι] (n : ι → ZMod 3) :
    ∑ θ : ι → ZMod 3, ZMod.stdAddChar (∑ t, θ t * n t) =
      if ∀ t, n t = 0 then ((3 : ℕ) : ℂ) ^ Fintype.card ι else 0 := by
  calc ∑ θ : ι → ZMod 3, ZMod.stdAddChar (∑ t, θ t * n t)
      = ∏ t, ∑ a : ZMod 3, ZMod.stdAddChar (a * n t) := by
        rw [Fintype.prod_sum]
        exact Finset.sum_congr rfl fun θ _ => stdAddChar_sum _ _
    _ = ∏ t, (if n t = 0 then ((3 : ℕ) : ℂ) else 0) :=
        Finset.prod_congr rfl fun t _ => sum_stdAddChar_mul 3 (n t)
    _ = if ∀ t, n t = 0 then ((3 : ℕ) : ℂ) ^ Fintype.card ι else 0 := by
        rw [Fintype.prod_ite_zero, Finset.prod_const, Finset.card_univ]

omit [Fintype ι] in
theorem indic_cond [DecidableEq ι] (u v u' v' : ι) :
    (∀ t, indic u t - indic u' t - indic v t + indic v' t = 0) ↔
      (u = u' ∧ v = v') ∨ (u = v ∧ u' = v') := by
  have h1 : ∀ x : ι, indic x x = 1 := fun x => ite_eq_left rfl
  have h0 : ∀ x y : ι, x ≠ y → indic x y = 0 := fun x y h => ite_eq_right h
  constructor
  · intro h
    by_cases huu : u = u'
    · subst huu
      have hv := h v
      rw [sub_self, h1, zero_sub] at hv
      by_cases hvv : v' = v
      · exact Or.inl ⟨rfl, hvv.symm⟩
      · rw [h0 _ _ hvv, add_zero] at hv
        exact absurd hv (by decide)
    · have hu := h u
      rw [h1, h0 _ _ (Ne.symm huu), sub_zero] at hu
      by_cases hvu : v = u
      · have hu' := h u'
        rw [h0 _ _ huu, h1, hvu, h0 _ _ huu] at hu'
        by_cases hv' : v' = u'
        · exact Or.inr ⟨hvu.symm, hv'.symm⟩
        · rw [h0 _ _ hv'] at hu'
          exact absurd hu' (by decide)
      · rw [h0 _ _ hvu] at hu
        by_cases hv' : v' = u
        · rw [hv', h1] at hu
          exact absurd hu (by decide)
        · rw [h0 _ _ hv'] at hu
          exact absurd hu (by decide)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) t <;> ring

theorem phase_scalar (D : ℝ) (hD : D ≠ 0) (n : ℕ) :
    ((D / 3 ^ n : ℝ) : ℂ) * (((D⁻¹ ^ 2 : ℝ) : ℂ) * ((3 : ℕ) : ℂ) ^ n) = ((D : ℂ))⁻¹ := by
  have h3 : ((3 : ℕ) : ℂ) ^ n = (((3 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; ring
  have hr : D / 3 ^ n * (D⁻¹ ^ 2 * 3 ^ n) = D⁻¹ := by field_simp
  rw [h3, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hr, Complex.ofReal_inv]

theorem phase_theta_part [DecidableEq ι] [Nonempty ι] (u v u' v' : ι) :
    ∑ θ : ι → ZMod 3, (phaseCoef (Sum.inl θ : PhaseIdx ι) : ℂ) *
      (phaseLeft (Sum.inl θ : PhaseIdx ι) u * star (phaseLeft (Sum.inl θ : PhaseIdx ι) u')) *
        (phaseRight (Sum.inl θ : PhaseIdx ι) v * star (phaseRight (Sum.inl θ : PhaseIdx ι) v')) =
      if (u = u' ∧ v = v') ∨ (u = v ∧ u' = v') then ((Fintype.card ι : ℂ))⁻¹ else 0 := by
  have hD : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have e : ∀ θ : ι → ZMod 3, (phaseCoef (Sum.inl θ : PhaseIdx ι) : ℂ) *
      (phaseLeft (Sum.inl θ : PhaseIdx ι) u * star (phaseLeft (Sum.inl θ : PhaseIdx ι) u')) *
        (phaseRight (Sum.inl θ : PhaseIdx ι) v * star (phaseRight (Sum.inl θ : PhaseIdx ι) v')) =
      (((Fintype.card ι : ℝ) / 3 ^ Fintype.card ι : ℝ) : ℂ) *
        ((((Fintype.card ι : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) * ZMod.stdAddChar
          (∑ t, θ t * (indic u t - indic u' t - indic v t + indic v' t))) := by
    intro θ
    simp only [phaseCoef, phaseLeft, phaseRight, Pi.star_apply, star_star]
    rw [mul_assoc, phaseVec_quad, exponent_eq]
  simp only [e]
  rw [← Finset.mul_sum, ← Finset.mul_sum, phase_theta_sum]
  by_cases hc : (u = u' ∧ v = v') ∨ (u = v ∧ u' = v')
  · rw [ite_eq_left ((indic_cond u v u' v').mpr hc), ite_eq_left hc]
    exact phase_scalar _ hD _
  · rw [ite_eq_right (fun h => hc ((indic_cond u v u' v').mp h)), ite_eq_right hc, mul_zero,
      mul_zero]

omit [Fintype ι] in
theorem star_single [DecidableEq ι] (w x : ι) :
    star ((Pi.single w (1 : ℂ) : ι → ℂ) x) = (Pi.single w 1 : ι → ℂ) x := by
  by_cases h : x = w <;> simp [h]

theorem phase_pairs_part [DecidableEq ι] (u v u' v' : ι) :
    ∑ p : ι × ι, (phaseCoef (Sum.inr p : PhaseIdx ι) : ℂ) *
      (phaseLeft (Sum.inr p : PhaseIdx ι) u * star (phaseLeft (Sum.inr p : PhaseIdx ι) u')) *
        (phaseRight (Sum.inr p : PhaseIdx ι) v * star (phaseRight (Sum.inr p : PhaseIdx ι) v')) =
      if u = u' ∧ v = v' ∧ u ≠ v then -((Fintype.card ι : ℂ))⁻¹ else 0 := by
  have e : ∀ p : ι × ι, (phaseCoef (Sum.inr p : PhaseIdx ι) : ℂ) *
      (phaseLeft (Sum.inr p : PhaseIdx ι) u * star (phaseLeft (Sum.inr p : PhaseIdx ι) u')) *
        (phaseRight (Sum.inr p : PhaseIdx ι) v * star (phaseRight (Sum.inr p : PhaseIdx ι) v')) =
      if (u, v) = p then (if u = u' ∧ v = v' ∧ u ≠ v then -((Fintype.card ι : ℂ))⁻¹ else 0)
        else 0 := by
    rintro ⟨a, b⟩
    simp only [phaseLeft, phaseRight, star_single]
    by_cases hab : (u, v) = (a, b)
    · rw [ite_eq_left hab]
      obtain ⟨hua, hvb⟩ := Prod.mk.inj hab
      rw [← hua, ← hvb]
      simp only [Pi.single_eq_same, one_mul]
      by_cases huv : u = v
      · subst huv
        simp [phaseCoef]
      · by_cases h1 : u' = u
        · by_cases h2 : v' = v
          · subst h1 h2
            simp [phaseCoef, huv]
          · simp [phaseCoef, huv, Pi.single_apply, h2, Ne.symm h2]
        · simp [phaseCoef, huv, Pi.single_apply, h1, Ne.symm h1]
    · rw [ite_eq_right hab]
      by_cases hu : u = a
      · have hv : v ≠ b := fun hv => hab (by rw [hu, hv])
        simp [Pi.single_apply, hv]
      · simp [Pi.single_apply, hu]
  rw [Finset.sum_congr rfl fun p _ => e p, Finset.sum_ite_eq]
  simp

theorem phase_decomposition [DecidableEq ι] [Nonempty ι] (u v u' v' : ι) :
    ∑ t : PhaseIdx ι, (phaseCoef t : ℂ) * (phaseLeft t u * star (phaseLeft t u')) *
      (phaseRight t v * star (phaseRight t v')) =
      if u = v ∧ u' = v' then ((Fintype.card ι : ℂ))⁻¹ else 0 := by
  rw [Fintype.sum_sum_type, phase_theta_part, phase_pairs_part]
  by_cases h : u = v ∧ u' = v'
  · rw [ite_eq_left (Or.inr h), ite_eq_left h,
      ite_eq_right (show ¬(u = u' ∧ v = v' ∧ u ≠ v) from fun h' => h'.2.2 h.1), add_zero]
  · rw [ite_eq_right h]
    by_cases h' : u = u' ∧ v = v'
    · have hne : u ≠ v := fun huv => h ⟨huv, by rw [← h'.1, huv, h'.2]⟩
      rw [ite_eq_left (Or.inl h'), ite_eq_left ⟨h'.1, h'.2, hne⟩, add_neg_cancel]
    · rw [ite_eq_right (show ¬((u = u' ∧ v = v') ∨ (u = v ∧ u' = v')) from
          fun h'' => h''.elim h' h),
        ite_eq_right (show ¬(u = u' ∧ v = v' ∧ u ≠ v) from fun h'' => h' ⟨h''.1, h''.2.1⟩),
        add_zero]

theorem sum_abs_phaseCoef [DecidableEq ι] [Nonempty ι] :
    ∑ t : PhaseIdx ι, |phaseCoef t| = 2 * Fintype.card ι - 1 := by
  have hD : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Fintype.sum_sum_type]
  have h1 : ∑ θ : ι → ZMod 3, |phaseCoef (Sum.inl θ : PhaseIdx ι)| = Fintype.card ι := by
    have e : ∀ θ : ι → ZMod 3, |phaseCoef (Sum.inl θ : PhaseIdx ι)| =
        (Fintype.card ι : ℝ) / 3 ^ Fintype.card ι := fun θ =>
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Fintype.card ι : ℝ) / 3 ^ Fintype.card ι)
    rw [Finset.sum_congr rfl fun θ _ => e θ, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, ZMod.card, nsmul_eq_mul]
    push_cast
    field_simp
  have h2 : ∑ p : ι × ι, |phaseCoef (Sum.inr p : PhaseIdx ι)| = Fintype.card ι - 1 := by
    rw [Fintype.sum_prod_type]
    have e : ∀ a b : ι, |phaseCoef (Sum.inr (a, b) : PhaseIdx ι)| =
        (Fintype.card ι : ℝ)⁻¹ - if a = b then (Fintype.card ι : ℝ)⁻¹ else 0 := by
      intro a b
      by_cases hab : a = b <;> simp [phaseCoef, hab]
    simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_inv_cancel₀ hD]
    ring
  rw [h1, h2]
  ring

theorem sqNorm_phaseLeft [DecidableEq ι] [Nonempty ι] (t : PhaseIdx ι) :
    sqNorm (phaseLeft t) = 1 := by
  cases t with
  | inl θ => exact sqNorm_phaseVec θ
  | inr p => exact sqNorm_single p.1

theorem sqNorm_phaseRight [DecidableEq ι] [Nonempty ι] (t : PhaseIdx ι) :
    sqNorm (phaseRight t) = 1 := by
  cases t with
  | inl θ => exact (sqNorm_star _).trans (sqNorm_phaseVec θ)
  | inr p => exact sqNorm_single p.2

end

end B0059
