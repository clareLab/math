module

public import B0127.RealAlgebra.Specialization

@[expose] public section

namespace B0127

open Polynomial Filter Topology

theorem exists_sign_change_specialization {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ∃ (m : ℚ[X]) (p : ι → ℚ[X]) (l r : ℚ), m.eval l * m.eval r < 0 ∧
      ∀ f : MvPolynomial ι ℚ, MvPolynomial.aeval x f = 0 → m ∣ MvPolynomial.aeval p f := by
  classical
  obtain ⟨u, hu, hind, halg⟩ := exists_algebraicIndependent_isAlgebraic x
  have : Fintype u := hu.fintype
  set L := IntermediateField.adjoin ℚ u
  obtain ⟨θ, hθ, hP⟩ := exists_primitive_polynomials L x halg
  choose P hP using hP
  have hμm : (minpoly L θ).Monic := minpoly.monic hθ.isIntegral
  have hder : aeval θ (derivative (minpoly L θ)) ≠ 0 :=
    (minpoly.irreducible hθ.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval L θ)
  obtain ⟨l, r, hlr⟩ := exists_rat_eval_mul_neg (q := (minpoly L θ).map (algebraMap L ℝ))
    (θ := θ) (by rw [eval_map, ← aeval_def, minpoly.aeval])
    (by rw [derivative_map, eval_map, ← aeval_def]; exact hder)
  choose fa fb hfb hfab using exists_fraction u
  obtain ⟨Cs, hCs1, hCs2⟩ : ∃ Cs : Finset L,
      (∀ n, (minpoly L θ).coeff n ≠ 0 → (minpoly L θ).coeff n ∈ Cs) ∧
        ∀ k n, (P k).coeff n ≠ 0 → (P k).coeff n ∈ Cs :=
    ⟨(minpoly L θ).coeffs ∪ Finset.univ.biUnion fun k => (P k).coeffs,
      fun n h => Finset.mem_union_left _ (coeff_mem_coeffs h),
      fun k n h => Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, coeff_mem_coeffs h⟩)⟩
  obtain ⟨D, hD, hdvd⟩ : ∃ D : MvPolynomial u ℚ, adjoinEval u D ≠ 0 ∧ ∀ c ∈ Cs, fb c ∣ D :=
    ⟨∏ c ∈ Cs, fb c, by rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun c _ => hfb c,
      fun c hc => Finset.dvd_prod_of_mem fb hc⟩
  obtain ⟨evL, hevL, hinj⟩ : ∃ evL : Localization.Away D →+* L,
      (∀ a, evL (algebraMap _ _ a) = adjoinEval u a) ∧ Function.Injective evL :=
    ⟨_, IsLocalization.Away.lift_eq D (isUnit_iff_ne_zero.mpr hD),
      lift_injective_of_injective D (adjoinEval_injective hind) hD⟩
  have hrange : ∀ c ∈ Cs, c ∈ Set.range evL := by
    intro c hc
    have hunit : IsUnit (algebraMap _ (Localization.Away D) (fb c)) :=
      isUnit_of_dvd_unit (map_dvd _ (hdvd c hc)) (IsLocalization.Away.algebraMap_isUnit D)
    refine ⟨algebraMap _ _ (fa c) * ↑hunit.unit⁻¹, ?_⟩
    have h1 : evL (algebraMap _ _ (fb c)) * evL ↑hunit.unit⁻¹ = 1 := by
      rw [← map_mul, IsUnit.mul_val_inv, map_one]
    rw [hevL] at h1
    rw [map_mul, hevL, ← hfab c, mul_assoc, h1, mul_one]
  have hlifts : ∀ Q : L[X], (∀ n, Q.coeff n ≠ 0 → Q.coeff n ∈ Cs) → Q ∈ lifts evL := by
    intro Q hQ
    rw [lifts_iff_coeff_lifts]
    intro n
    by_cases h : Q.coeff n = 0
    · rw [h]
      exact ⟨0, map_zero _⟩
    · exact hrange _ (hQ n h)
  obtain ⟨μB, hμB, -, hμBm⟩ := lifts_and_degree_eq_and_monic (hlifts _ hCs1) hμm
  choose PB hPB using fun k => (mem_lifts _).mp (hlifts (P k) (hCs2 k))
  let ev : Localization.Away D →+* ℝ := (algebraMap L ℝ).comp evL
  let ψ : ℚ →+* Localization.Away D := (algebraMap (MvPolynomial u ℚ) _).comp MvPolynomial.C
  have hevψ : ∀ q : ℚ, ev (ψ q) = q := fun q =>
    RingHom.congr_fun (RingHom.ext_rat (ev.comp ψ) (Rat.castHom ℝ)) q
  have hμmap : (minpoly L θ).map (algebraMap L ℝ) = μB.map ev := by
    rw [← hμB, Polynomial.map_map]
  have hbl : ((minpoly L θ).map (algebraMap L ℝ)).eval (l : ℝ) = ev (μB.eval (ψ l)) := by
    rw [hμmap, eval_map, ← hevψ l, eval₂_at_apply]
  have hbr : ((minpoly L θ).map (algebraMap L ℝ)).eval (r : ℝ) = ev (μB.eval (ψ r)) := by
    rw [hμmap, eval_map, ← hevψ r, eval₂_at_apply]
  rw [hbl, hbr] at hlr
  obtain ⟨al, yl, hyl, hal⟩ := localization_value D (μB.eval (ψ l))
  obtain ⟨ar, yr, hyr, har⟩ := localization_value D (μB.eval (ψ r))
  have hDv : MvPolynomial.aeval ((↑) : u → ℝ) D ≠ 0 := by
    rw [← coe_adjoinEval]
    exact fun h => hD (Subtype.ext h)
  have hvalR : ∀ (β : Localization.Away D) (a y : MvPolynomial u ℚ), (∃ n, y = D ^ n) →
      β * algebraMap _ _ y = algebraMap _ _ a →
        ev β = MvPolynomial.aeval ((↑) : u → ℝ) a / MvPolynomial.aeval ((↑) : u → ℝ) y ∧
          MvPolynomial.aeval ((↑) : u → ℝ) y ≠ 0 := by
    rintro β a y ⟨n, rfl⟩ h
    have hy : MvPolynomial.aeval ((↑) : u → ℝ) (D ^ n) ≠ 0 := by
      rw [map_pow]
      exact pow_ne_zero _ hDv
    refine ⟨eq_div_of_mul_eq hy ?_, hy⟩
    have h' := congrArg ev h
    rw [map_mul] at h'
    have e : ∀ z, ev (algebraMap (MvPolynomial u ℚ) (Localization.Away D) z) =
        MvPolynomial.aeval ((↑) : u → ℝ) z := fun z => by
      show ((evL (algebraMap (MvPolynomial u ℚ) (Localization.Away D) z) : L) : ℝ) = _
      rw [hevL, coe_adjoinEval]
    rwa [e, e] at h'
  obtain ⟨hl0, hyl0⟩ := hvalR _ al yl hyl hal
  obtain ⟨hr0, hyr0⟩ := hvalR _ ar yr hyr har
  rw [hl0, hr0] at hlr
  have hcl := (continuous_aeval al).continuousAt.div (continuous_aeval yl).continuousAt hyl0
  have hcr := (continuous_aeval ar).continuousAt.div (continuous_aeval yr).continuousAt hyr0
  have hev := ((continuous_aeval D).continuousAt.eventually_ne hDv).and
    ((eventually_mul_pos hcl (left_ne_zero_of_mul hlr.ne)).and
      (eventually_mul_pos hcr (right_ne_zero_of_mul hlr.ne)))
  obtain ⟨t, htD, htl, htr⟩ := exists_rat_of_eventually hev
  have hDt : MvPolynomial.eval t D ≠ 0 := fun h => htD (by rw [← cast_eval, h, Rat.cast_zero])
  obtain ⟨σ, hσ⟩ : ∃ σ : Localization.Away D →+* ℚ,
      ∀ a, σ (algebraMap _ _ a) = MvPolynomial.eval t a :=
    ⟨_, IsLocalization.Away.lift_eq D (isUnit_iff_ne_zero.mpr hDt)⟩
  have hσψ : ∀ q : ℚ, σ (ψ q) = q := fun q =>
    RingHom.congr_fun (RingHom.ext_rat (σ.comp ψ) (RingHom.id ℚ)) q
  have hσval : ∀ (β : Localization.Away D) (a y : MvPolynomial u ℚ), (∃ n, y = D ^ n) →
      β * algebraMap _ _ y = algebraMap _ _ a →
        ((σ β : ℚ) : ℝ) = MvPolynomial.aeval (fun i => (t i : ℝ)) a /
          MvPolynomial.aeval (fun i => (t i : ℝ)) y := by
    rintro β a y ⟨n, rfl⟩ h
    have hy : MvPolynomial.eval t (D ^ n) ≠ 0 := by
      rw [map_pow]
      exact pow_ne_zero _ hDt
    have h' := congrArg σ h
    rw [map_mul, hσ, hσ] at h'
    rw [eq_div_of_mul_eq hy h', Rat.cast_div, cast_eval, cast_eval]
  refine ⟨μB.map σ, fun k => (PB k).map σ, l, r, ?_, fun f hf => ?_⟩
  · have e1 : (μB.map σ).eval l = σ (μB.eval (ψ l)) := by
      rw [eval_map, ← hσψ l, eval₂_at_apply, hσψ]
    have e2 : (μB.map σ).eval r = σ (μB.eval (ψ r)) := by
      rw [eval_map, ← hσψ r, eval₂_at_apply, hσψ]
    rw [e1, e2]
    have key : ((σ (μB.eval (ψ l)) * σ (μB.eval (ψ r)) : ℚ) : ℝ) < 0 := by
      rw [Rat.cast_mul, hσval _ al yl hyl hal, hσval _ ar yr hyr har]
      set a := MvPolynomial.aeval (fun i => (t i : ℝ)) al /
        MvPolynomial.aeval (fun i => (t i : ℝ)) yl
      set b := MvPolynomial.aeval (fun i => (t i : ℝ)) ar /
        MvPolynomial.aeval (fun i => (t i : ℝ)) yr
      set a₀ := MvPolynomial.aeval ((↑) : u → ℝ) al / MvPolynomial.aeval ((↑) : u → ℝ) yl
      set b₀ := MvPolynomial.aeval ((↑) : u → ℝ) ar / MvPolynomial.aeval ((↑) : u → ℝ) yr
      by_contra hn
      push Not at hn
      have h1 : 0 < (a * a₀) * (b * b₀) := mul_pos htl htr
      have h2 : (a * a₀) * (b * b₀) = (a * b) * (a₀ * b₀) := by ring
      rw [h2] at h1
      exact absurd h1 (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hn hlr.le))
    exact_mod_cast key
  · let Γ : MvPolynomial ι ℚ →+* (Localization.Away D)[X] := MvPolynomial.eval₂Hom (C.comp ψ) PB
    have h1 : MvPolynomial.aeval x f = aeval θ ((Γ f).map evL) := by
      have hring : (MvPolynomial.aeval x).toRingHom =
          (aeval θ).toRingHom.comp ((mapRingHom evL).comp Γ) := by
        refine MvPolynomial.ringHom_ext (fun q => RingHom.congr_fun (RingHom.ext_rat
          ((MvPolynomial.aeval x).toRingHom.comp MvPolynomial.C)
          (((aeval θ).toRingHom.comp ((mapRingHom evL).comp Γ)).comp MvPolynomial.C)) q)
          fun k => ?_
        show MvPolynomial.aeval x (MvPolynomial.X k) = aeval θ ((Γ (MvPolynomial.X k)).map evL)
        rw [MvPolynomial.aeval_X, MvPolynomial.eval₂Hom_X', hPB, hP]
      exact RingHom.congr_fun hring f
    have h2 : MvPolynomial.aeval (fun k => (PB k).map σ) f = (Γ f).map σ := by
      have hring : (MvPolynomial.aeval fun k => (PB k).map σ).toRingHom =
          (mapRingHom σ).comp Γ := by
        refine MvPolynomial.ringHom_ext (fun q => RingHom.congr_fun (RingHom.ext_rat
          ((MvPolynomial.aeval fun k => (PB k).map σ).toRingHom.comp MvPolynomial.C)
          (((mapRingHom σ).comp Γ).comp MvPolynomial.C)) q) fun k => ?_
        show MvPolynomial.aeval (fun k => (PB k).map σ) (MvPolynomial.X k) =
          (Γ (MvPolynomial.X k)).map σ
        rw [MvPolynomial.aeval_X, MvPolynomial.eval₂Hom_X']
      exact RingHom.congr_fun hring f
    rw [h1] at hf
    have h3 : ((Γ f).map evL) %ₘ (minpoly L θ) = 0 :=
      (modByMonic_eq_zero_iff_dvd hμm).mpr (minpoly.dvd L θ hf)
    rw [← hμB, ← map_modByMonic evL hμBm] at h3
    have h4 : Γ f %ₘ μB = 0 := Polynomial.map_injective evL hinj (by rw [h3, Polynomial.map_zero])
    rw [h2]
    exact Polynomial.map_dvd σ ((modByMonic_eq_zero_iff_dvd hμBm).mp h4)

end B0127
