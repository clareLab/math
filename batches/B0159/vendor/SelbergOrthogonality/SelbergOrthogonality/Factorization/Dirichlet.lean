module

public import SelbergOrthogonality.Factorization.Surgery
public import SelbergOrthogonality.TwistContinuation
public import SelbergOrthogonality.TwistCompletion
public import SelbergOrthogonality.MellinGrowth
public import SelbergOrthogonality.Factorization
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

@[expose] public section

noncomputable section
open Filter Finset Real Set MeasureTheory HurwitzZeta
open scoped Topology ComplexConjugate
namespace Selberg

theorem dirichletCoeff_eq {N : ℕ} (χ : DirichletCharacter ℂ N) :
    dirichletCoeff χ = cmult (fun p => χ p) := by
  ext n
  by_cases hn : n = 0
  · subst hn
    simp
  · rw [cmult_apply hn]
    change (if n = 0 then 0 else χ n) = _
    rw [ite_eq_right hn]
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    rw [Finsupp.prod, Nat.cast_prod, map_prod, Finsupp.prod]
    simp [map_pow]

theorem expDecay_of_bigO {f : ℝ → ℝ} (hc : ContinuousOn f (Ioi 0))
    (h : ∃ p, 0 < p ∧ f =O[atTop] fun x => Real.exp (-p * x)) :
    ExpDecay (fun t => (f t : ℂ)) := by
  obtain ⟨p, hp, hO⟩ := h
  obtain ⟨c, hc0, hw⟩ := hO.exists_pos
  obtain ⟨T, hT⟩ := eventually_atTop.mp hw.bound
  set T' := max T 1
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Icc 1 T')).exists_bound_of_continuousOn
    (hc.mono fun t ht => lt_of_lt_of_le one_pos ht.1)
  refine ⟨p, c + |M| * exp (p * T'), hp, by positivity, fun t ht => ?_⟩
  rw [Complex.norm_real]
  have hE := exp_pos (-p * t)
  by_cases htT : t ≤ T'
  · have h1 := hM t ⟨ht, htT⟩
    have h2 : 1 ≤ exp (p * T') * exp (-p * t) := by
      rw [← exp_add]
      exact one_le_exp (by nlinarith)
    calc ‖f t‖ ≤ |M| := h1.trans (le_abs_self M)
      _ ≤ |M| * (exp (p * T') * exp (-p * t)) := le_mul_of_one_le_right (abs_nonneg _) h2
      _ ≤ (c + |M| * exp (p * T')) * exp (-p * t) := by nlinarith
  · have h1 := hT t (le_trans (le_max_left _ _) (not_le.mp htT).le)
    rw [Real.norm_of_nonneg hE.le] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (by nlinarith [abs_nonneg M, exp_pos (p * T')]) hE.le)

theorem hurwitzOdd_eq (a : UnitAddCircle) (s : ℂ) :
    completedHurwitzZetaOdd a s =
      mellin (fun t => (oddKernel a t : ℂ)) ((1 / 2 : ℂ) * s + 1 / 2) * (1 / 2 : ℂ) := by
  change (hurwitzOddFEPair a).Λ ((s + 1) / 2) / 2 = _
  rw [(isStrong_hurwitzOddFEPair a).Λ_eq]
  change mellin (fun t => (oddKernel a t : ℂ)) _ / 2 = _
  rw [div_eq_mul_one_div]
  congr 2
  ring

theorem hurwitzOdd_growth (a : UnitAddCircle) : QuadraticGrowth (completedHurwitzZetaOdd a) := by
  have hm : QuadraticGrowth (mellin (fun t => (oddKernel a t : ℂ))) := by
    refine mellin_growth_of_pair (g := fun t => (sinKernel a t : ℂ)) (k := 3 / 2) (by norm_num)
      (fun t ht => ?_) (expDecay_of_bigO (continuousOn_oddKernel a) (isBigO_atTop_oddKernel a))
      (expDecay_of_bigO (continuousOn_sinKernel a) (isBigO_atTop_sinKernel a))
    rw [oddKernel_functional_equation, one_div_one_div, Real.div_rpow zero_le_one ht.le,
      Real.one_rpow, one_div_one_div, Complex.ofReal_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (rpow_nonneg ht.le _)]
  have := (qg_affine hm (1 / 2) (1 / 2)).mul (qg_const (1 / 2 : ℂ))
  convert this using 1
  funext s
  exact hurwitzOdd_eq a s

theorem hurwitzOdd_conj (a : UnitAddCircle) (s : ℂ) :
    completedHurwitzZetaOdd a (conj s) = conj (completedHurwitzZetaOdd a s) := by
  rw [hurwitzOdd_eq, hurwitzOdd_eq, map_mul, ← mellin_conj_real (fun t => Complex.conj_ofReal _)]
  congr 1
  · congr 1
    simp only [map_add, map_mul, map_div₀, map_one, map_ofNat]
  · simp only [map_div₀, map_one, map_ofNat]

theorem cpow_real_eq_exp {x : ℝ} (hx : 0 < x) (w : ℂ) :
    (x : ℂ) ^ w = Complex.exp (Real.log x * w) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), ← Complex.ofReal_log hx.le]

section Char

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

theorem char_conj (h2 : χ ^ 2 = 1) (x : ZMod N) : conj (χ x) = χ x := by
  by_cases hx : IsUnit x
  · have hn : ‖χ x‖ = 1 := by simpa only [hx.unit_spec] using χ.unit_norm_eq_one hx.unit
    have hi : χ⁻¹ = χ := inv_eq_of_mul_eq_one_right (by rw [← sq, h2])
    rw [← Complex.inv_eq_conj hn, ← MulChar.inv_apply_eq_inv', hi]
  · rw [χ.map_nonunit hx, map_zero]

theorem char_inv (h2 : χ ^ 2 = 1) : χ⁻¹ = χ := by
  let _ := ‹NeZero N›
  exact inv_eq_of_mul_eq_one_right (by rw [← sq, h2])

theorem char_ne_one (hodd : χ.Odd) : χ ≠ 1 := by
  let _ := ‹NeZero N›
  intro h
  have := hodd
  rw [DirichletCharacter.Odd, h, MulChar.one_apply isUnit_one.neg] at this
  norm_num at this

theorem completed_conj (hodd : χ.Odd) (h2 : χ ^ 2 = 1) (s : ℂ) :
    DirichletCharacter.completedLFunction χ (conj s) =
      conj (DirichletCharacter.completedLFunction χ s) := by
  change ZMod.completedLFunction χ (conj s) = conj (ZMod.completedLFunction χ s)
  rw [ZMod.completedLFunction_def_odd hodd.to_fun, ZMod.completedLFunction_def_odd hodd.to_fun,
    map_mul, map_sum]
  congr 1
  · rw [← Complex.ofReal_natCast, conj_cpow_real (Nat.cast_nonneg N), map_neg]
  · refine sum_congr rfl fun j _ => ?_
    rw [map_mul, char_conj χ h2, hurwitzOdd_conj]

theorem completed_growth (hodd : χ.Odd) :
    QuadraticGrowth (DirichletCharacter.completedLFunction χ) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have := (qg_cpow hN (-1)).mul (qg_sum univ (fun j s => χ j * completedHurwitzZetaOdd
    (ZMod.toAddCircle j) s) fun j _ => (qg_const _).mul (hurwitzOdd_growth _))
  convert this using 1
  funext s
  change ZMod.completedLFunction χ s = _
  rw [ZMod.completedLFunction_def_odd hodd.to_fun, Complex.ofReal_natCast, neg_one_mul]

def charF (s : ℂ) : ℂ := (N : ℂ) ^ (s / 2) * DirichletCharacter.completedLFunction χ s

theorem charF_one_sub (hp : χ.IsPrimitive) (h2 : χ ^ 2 = 1) (s : ℂ) :
    charF χ (1 - s) = DirichletCharacter.rootNumber χ * charF χ s := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  unfold charF
  rw [hp.completedLFunction_one_sub, char_inv χ h2]
  calc (N : ℂ) ^ ((1 - s) / 2) * ((N : ℂ) ^ (s - 1 / 2) * DirichletCharacter.rootNumber χ *
        DirichletCharacter.completedLFunction χ s)
      = ((N : ℂ) ^ ((1 - s) / 2) * (N : ℂ) ^ (s - 1 / 2)) * DirichletCharacter.rootNumber χ *
        DirichletCharacter.completedLFunction χ s := by ring
    _ = _ := by
      rw [← Complex.cpow_add _ _ hN, show (1 - s) / 2 + (s - 1 / 2) = s / 2 by ring]
      ring

theorem rootNumber_norm (hp : χ.IsPrimitive) : ‖DirichletCharacter.rootNumber χ‖ = 1 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hs : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hN
  unfold DirichletCharacter.rootNumber
  rw [norm_div, norm_div, twistGauss_norm hp, norm_pow, Complex.norm_I, one_pow, div_one,
    Complex.norm_natCast_cpow_of_pos (NeZero.pos N)]
  rw [show ((1 / 2 : ℂ)).re = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, div_self hs.ne']

theorem charF_reflect (hp : χ.IsPrimitive) (hodd : χ.Odd) (h2 : χ ^ 2 = 1) (s : ℂ) :
    charF χ s = DirichletCharacter.rootNumber χ * conj (charF χ (1 - conj s)) := by
  rw [charF_one_sub χ hp h2, map_mul]
  have hc : conj (charF χ (conj s)) = charF χ s := by
    unfold charF
    rw [map_mul, completed_conj χ hodd h2, Complex.conj_conj, ← Complex.ofReal_natCast,
      conj_cpow_real (Nat.cast_nonneg N)]
    congr 2
    simp only [map_div₀, Complex.conj_conj, map_ofNat]
  rw [hc, ← mul_assoc, Complex.mul_conj', rootNumber_norm χ hp]
  simp

def charArch (hp : χ.IsPrimitive) : Archimedean :=
  ⟨((N : ℝ) / π) ^ (1 / 2 : ℝ), rpow_pos_of_pos (div_pos (Nat.cast_pos.mpr (NeZero.pos N)) pi_pos) _,
    1, fun _ => 1 / 2, fun _ => 1 / 2, fun _ => by norm_num, fun _ => by norm_num,
    DirichletCharacter.rootNumber χ, rootNumber_norm χ hp⟩

theorem charArch_degree (hp : χ.IsPrimitive) : (charArch χ hp).degree = 1 := by
  change 2 * ∑ _j : Fin 1, (1 / 2 : ℝ) = 1
  simp

def charC : ℝ := π ^ (-(1 / 2 : ℝ))

theorem charC_pos : 0 < charC := rpow_pos_of_pos pi_pos _

theorem charArch_factor (hp : χ.IsPrimitive) (s : ℂ) : (charArch χ hp).factor s =
    ((((N : ℝ) / π) ^ (1 / 2 : ℝ) : ℝ) : ℂ) ^ s *
      Complex.Gamma (((1 / 2 : ℝ) : ℂ) * s + ((1 / 2 : ℝ) : ℂ)) := by
  change _ * ∏ _j : Fin 1, Complex.Gamma (((1 / 2 : ℝ) : ℂ) * s + 1 / 2) = _
  rw [Fin.prod_univ_one]
  push_cast
  rfl

theorem charF_series (hp : χ.IsPrimitive) (hodd : χ.Odd) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n => LSeries.term (dirichletCoeff χ) s n * ((charC : ℂ) * (charArch χ hp).factor s))
      (charF χ s) := by
  have hs0 : 0 < s.re := by linarith
  have hL : LSeriesHasSum (dirichletCoeff χ) s (DirichletCharacter.LFunction χ s) := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
    have hcongr : LSeries (fun n => χ n) s = LSeries (dirichletCoeff χ) s :=
      LSeries_congr (fun {n} hn => by
        change χ n = if n = 0 then 0 else χ n
        rw [ite_eq_right hn]) s
    rw [hcongr]
    refine LSeriesSummable.LSeriesHasSum ?_
    rw [dirichletCoeff_eq]
    exact LSeriesSummable_of_le_const_mul_rpow hs ⟨1, fun n _ => by
      simpa using cmult_norm_le (fun p _ => χ.norm_le_one p) n⟩
  convert hL.mul_right ((charC : ℂ) * (charArch χ hp).factor s) using 1
  · have hγ := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s
      (.inl (fun h => by rw [h] at hs0; simp at hs0))
    have hg : DirichletCharacter.gammaFactor χ s ≠ 0 := by
      rw [hodd.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    have hΛ : DirichletCharacter.completedLFunction χ s =
        DirichletCharacter.gammaFactor χ s * DirichletCharacter.LFunction χ s := by
      rw [hγ]; field_simp
    unfold charF
    rw [hΛ, hodd.gammaFactor_def, Complex.Gammaℝ_def]
    rw [charArch_factor]
    unfold charC
    have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have hQ : (0 : ℝ) < (N / π) ^ (1 / 2 : ℝ) := rpow_pos_of_pos (div_pos hN pi_pos) _
    rw [← Complex.ofReal_natCast, cpow_real_eq_exp hN, cpow_real_eq_exp pi_pos,
      cpow_real_eq_exp hQ, Complex.ofReal_cpow pi_pos.le, cpow_real_eq_exp pi_pos,
      Real.log_rpow (div_pos hN pi_pos), Real.log_div hN.ne' pi_pos.ne']
    have e1 : (s + 1) / 2 = ((1 / 2 : ℝ) : ℂ) * s + ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [e1]
    have e2 : Complex.exp (Real.log N * (s / 2)) *
        (Complex.exp (Real.log π * (-(s + 1) / 2))) =
        Complex.exp (Real.log π * ((-(1 / 2 : ℝ) : ℝ) : ℂ)) *
        Complex.exp (((1 / 2 * (Real.log N - Real.log π) : ℝ) : ℂ) * s) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    linear_combination (Complex.Gamma (((1 / 2 : ℝ) : ℂ) * s + ((1 / 2 : ℝ) : ℂ)) *
      DirichletCharacter.LFunction χ s) * e2

theorem charF_differentiable (hodd : χ.Odd) : Differentiable ℂ (charF χ) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  exact ((differentiable_id.div_const 2).const_cpow (.inl hN)).mul
    (DirichletCharacter.differentiable_completedLFunction (char_ne_one χ hodd))

theorem charF_growth (hodd : χ.Odd) : QuadraticGrowth (charF χ) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have := (qg_cpow hN (1 / 2)).mul (completed_growth χ hodd)
  convert this using 2 with s
  unfold charF
  rw [Complex.ofReal_natCast]
  congr 2
  ring

theorem char_continuation (hp : χ.IsPrimitive) (hodd : χ.Odd) (h2 : χ ^ 2 = 1) :
    Continuation (dirichletCoeff χ) (charArch χ hp) 0 (twistFinitePart (charArch χ hp) charC (charF χ)) :=
  twistFinitePart_continuation charC_pos (charF_differentiable χ hodd) (charF_growth χ hodd)
    (fun _ hs => charF_series χ hp hodd hs) (charF_reflect χ hp hodd h2)

theorem dirichletCoeff_one : dirichletCoeff χ 1 = 1 := by
  let _ := ‹NeZero N›
  rw [dirichletCoeff_eq]
  exact cmult_one _

theorem char_selbergClass (hp : χ.IsPrimitive) (hodd : χ.Odd) (h2 : χ ^ 2 = 1) :
    SelbergClass (dirichletCoeff χ) := by
  have hc : ∀ p, p.Prime → ‖(fun p : ℕ => χ p) p‖ ≤ 1 := fun p _ => χ.norm_le_one _
  refine ⟨dirichletCoeff_one χ, ?_, ?_, _, _, _, char_continuation χ hp hodd h2⟩
  · rw [dirichletCoeff_eq]
    exact cmult_ramanujan hc
  · rw [dirichletCoeff_eq]
    exact globalEuler_of_local (cmult_mult _) (cmult_ramanujan hc) (cmult_euler hc)

theorem char_zero (hp : χ.IsPrimitive) {s : ℂ} (h1 : 0 < s.re)
    (hg : twistFinitePart (charArch χ hp) charC (charF χ) s = 0) :
    DirichletCharacter.LFunction χ s = 0 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  unfold twistFinitePart at hg
  rcases mul_eq_zero.mp hg with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact absurd h (inv_ne_zero (Complex.ofReal_ne_zero.mpr charC_pos.ne'))
    · unfold charF at h
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h (Complex.cpow_ne_zero_iff.mpr (.inl hN))
      · rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s
          (.inl fun e => by rw [e] at h1; simp at h1), h, zero_div]
  · rw [Archimedean.reciprocal_eq] at h
    exact absurd h (inv_ne_zero ((charArch χ hp).factor_ne h1))

theorem char_pole (hp : χ.IsPrimitive) (hodd : χ.Odd) (h2 : χ ^ 2 = 1) :
    twistFinitePart (charArch χ hp) charC (charF χ) (-1) = 0 := by
  refine (char_continuation χ hp hodd h2).zero_of_pole (⟨0, one_pos⟩ : Fin 1) (by norm_num) 0 ?_
  change ((1 / 2 : ℝ) : ℂ) * -1 + 1 / 2 = -((0 : ℕ) : ℂ)
  push_cast
  ring

theorem char_primitive (hp : χ.IsPrimitive) (hodd : χ.Odd) (h2 : χ ^ 2 = 1) :
    Primitive (dirichletCoeff χ) := by
  have hM : Member (dirichletCoeff χ) := (member_iff_selbergClass _).mpr (char_selbergClass χ hp hodd h2)
  have hd : degree (dirichletCoeff χ) = 1 := by
    rw [((char_continuation χ hp hodd h2).hasDegree (dirichletCoeff_one χ)).eq, charArch_degree]
  refine ⟨hM, fun h => ?_, fun b c hb hc he => ?_⟩
  · have h0 : degree (1 : Coeff) = 0 := by
      rw [(unit_continuation.hasDegree (by simp)).eq]
      change 2 * ∑ j : Fin 0, Fin.elim0 j = (0 : ℝ)
      simp
    rw [h, h0] at hd
    norm_num at hd
  · by_contra hne
    push Not at hne
    have hb1 := degree_gap b hb hne.1
    have hc1 := degree_gap c hc hne.2
    have hadd := degree_add b c hb hc
    rw [← he, hd] at hadd
    linarith

end Char

end Selberg
