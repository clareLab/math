module

public import B0200.Statements.Main
public import B0200.Discriminant.Norm
public import Mathlib.FieldTheory.IntermediateField.Algebraic

public section

namespace B0200

open NumberField IntermediateField Polynomial IsDedekindDomain B0198.Arithmetic B0198.Twists

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
theorem out_not_isSquare {a : SquareClass F} (ha : a ≠ 1) : ¬ IsSquare (Quotient.out a).val := by
  rintro ⟨w, hw⟩
  apply ha
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact (Quotient.out a).ne_zero (by simp at hw)
  rw [← QuotientGroup.out_eq' a, QuotientGroup.eq_one_iff]
  refine ⟨Units.mk0 w hw0, Units.ext ?_⟩
  simp [hw, sq]

theorem squareRoot_mem_range {a : SquareClass F} (ha : a = 1) :
    squareRoot (AlgebraicClosure F) a ∈ Set.range (algebraMap F (AlgebraicClosure F)) := by
  obtain ⟨w, hw⟩ := (QuotientGroup.eq_one_iff _).mp ((QuotientGroup.out_eq' a).trans ha)
  have h := squareRoot_sq (AlgebraicClosure F) a
  rw [← hw] at h
  change _ = algebraMap F (AlgebraicClosure F) (w ^ 2 : Fˣ).val at h
  rw [Units.val_pow_eq_pow_val, map_pow, sq_eq_sq_iff_eq_or_eq_neg] at h
  rcases h with h | h
  · exact ⟨w.val, h.symm⟩
  · exact ⟨-w.val, by rw [map_neg, h]⟩

omit [NumberField F] in
theorem squareRoot_notMem_range {a : SquareClass F} (ha : a ≠ 1) :
    squareRoot (AlgebraicClosure F) a ∉ Set.range (algebraMap F (AlgebraicClosure F)) := by
  rintro ⟨w, hw⟩
  apply out_not_isSquare ha
  refine ⟨w, (algebraMap F (AlgebraicClosure F)).injective ?_⟩
  rw [map_mul, hw, ← sq, squareRoot_sq]

theorem quadraticExtension_eq_bot {a : SquareClass F} (ha : a = 1) : quadraticExtension a = ⊥ :=
  adjoin_simple_eq_bot_iff.mpr (mem_bot.mpr (squareRoot_mem_range ha))

omit [NumberField F] in
theorem isSquare_quadraticExtension (a : SquareClass F) :
    IsSquare (algebraMap F (quadraticExtension a) (Quotient.out a).val) := by
  refine ⟨⟨_, mem_adjoin_simple_self F (squareRoot (AlgebraicClosure F) a)⟩, ?_⟩
  apply Subtype.ext
  change algebraMap F (AlgebraicClosure F) _ =
    squareRoot (AlgebraicClosure F) a * squareRoot (AlgebraicClosure F) a
  rw [← sq, squareRoot_sq]

omit [NumberField F] in
theorem finrank_quadraticExtension_of_ne_one {a : SquareClass F} (ha : a ≠ 1) :
    Module.finrank F (quadraticExtension a) = 2 := by
  have hint : IsIntegral F (squareRoot (AlgebraicClosure F) a) :=
    Algebra.IsIntegral.isIntegral _
  rw [adjoin.finrank hint]
  have hle : (minpoly F (squareRoot (AlgebraicClosure F) a)).natDegree ≤ 2 := by
    have hd := minpoly.dvd F (squareRoot (AlgebraicClosure F) a)
      (p := X ^ 2 - C (Quotient.out a).val) (by simp [squareRoot_sq])
    have hne : (X ^ 2 - C (Quotient.out a).val : F[X]) ≠ 0 := X_pow_sub_C_ne_zero two_pos _
    exact (natDegree_le_of_dvd hd hne).trans (natDegree_X_pow_sub_C _).le
  have hge := (minpoly.two_le_natDegree_iff hint).mpr (squareRoot_notMem_range ha)
  omega

theorem relativeDiscriminant_of_eq_one {a : SquareClass F} (ha : a = 1) :
    relativeDiscriminant F (quadraticExtension a) = ⊤ ∧
      (discr (quadraticExtension a)).natAbs = (discr F).natAbs := by
  have hb := quadraticExtension_eq_bot ha
  have hf : Module.finrank F (quadraticExtension a) = 1 := finrank_eq_one_iff.mpr hb
  let φ : quadraticExtension a ≃+* F := ((equivOfEq hb).trans (botEquiv F _)).toRingEquiv
  have hd : discr (quadraticExtension a) = discr F := discr_eq_discr_of_ringEquiv _ φ
  have e := natAbs_discr_eq F (quadraticExtension a)
  rw [hf, pow_one, hd] at e
  have h1 : Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 (quadraticExtension a))) = 1 := by
    have h0 : (discr F).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (discr_ne_zero F)
    exact (Nat.mul_eq_right h0).mp e.symm
  rw [Ideal.absNorm_eq_one_iff] at h1
  refine ⟨?_, hd ▸ rfl⟩
  change Ideal.relNorm (𝓞 F) (differentIdeal (𝓞 F) (𝓞 (quadraticExtension a))) = ⊤
  rw [h1, Ideal.relNorm_top]

theorem localClass_one (p : PrimeIdeal F) :
    localClass (p.adicCompletion F) (1 : SquareClass F) = 1 := by
  change localClass (p.adicCompletion F) (QuotientGroup.mk (1 : Fˣ)) = _
  rw [localClass_mk, map_one]
  rfl

open scoped Classical in
theorem relativeDiscriminant_quadraticExtension (a : SquareClass F) :
    Module.finrank F (quadraticExtension a) = (if a = 1 then 1 else 2) ∧
    (∀ p : PrimeIdeal F, p.maxPowDividing (relativeDiscriminant F (quadraticExtension a)) =
      p.asIdeal ^ discriminantExponent p (localClass (p.adicCompletion F) a)) ∧
    relativeDiscriminantNorm a = discriminantNorm a ∧
    (discr (quadraticExtension a)).natAbs =
      (discr F).natAbs ^ Module.finrank F (quadraticExtension a) * discriminantNorm a := by
  by_cases ha : a = 1
  · obtain ⟨h1, h2⟩ := relativeDiscriminant_of_eq_one ha
    have hf : Module.finrank F (quadraticExtension a) = 1 :=
      finrank_eq_one_iff.mpr (quadraticExtension_eq_bot ha)
    subst ha
    refine ⟨by rw [hf]; simp, fun p => ?_, ?_, ?_⟩
    · rw [h1, maxPowDividing_eq, exponentAt_top, localClass_one, discriminantExponent_one]
    · rw [relativeDiscriminantNorm, h1, Ideal.absNorm_top, discriminantNorm_one]
    · rw [h2, hf, pow_one, discriminantNorm_one, mul_one]
  · have hf := finrank_quadraticExtension_of_ne_one ha
    obtain ⟨h1, h2, -, h4⟩ := quadratic_discriminant (F := F) (K := quadraticExtension a) hf
      (Quotient.out a) (out_not_isSquare ha) (isSquare_quadraticExtension a)
    rw [QuotientGroup.out_eq'] at h1 h2 h4
    exact ⟨by rw [hf]; simp [ha], h1, h2, by rw [h4, hf]⟩

theorem exists_nonsquare (K : Type*) [Field K] [Algebra F K] (h2 : Module.finrank F K = 2) :
    ∃ x : Fˣ, ¬ IsSquare x.val ∧ IsSquare (algebraMap F K x.val) ∧
      ∀ y : Fˣ, ¬ IsSquare y.val → IsSquare (algebraMap F K y.val) →
        (QuotientGroup.mk y : SquareClass F) = QuotientGroup.mk x := by
  have : FiniteDimensional F K := Module.finite_of_finrank_eq_succ h2
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨θ, hθ⟩ : ∃ θ : K, θ ∉ Set.range (algebraMap F K) := by
    by_contra! h
    have e := (LinearEquiv.ofBijective (Algebra.linearMap F K)
      ⟨(algebraMap F K).injective, fun y => h y⟩).finrank_eq
    rw [Module.finrank_self] at e
    omega
  have hmon := minpoly.monic (Algebra.IsIntegral.isIntegral (R := F) θ)
  have hf := monic_natDegree_two hmon (natDegree_minpoly_field h2 hθ)
  set b := (minpoly F θ).coeff 1
  set c := (minpoly F θ).coeff 0
  have h0 : θ ^ 2 + algebraMap F K b * θ + algebraMap F K c = 0 := by
    have h := minpoly.aeval F θ
    rw [hf] at h
    simpa [Algebra.smul_def] using h
  set y := 2 * θ + algebraMap F K b
  have hy2 : y ^ 2 = algebraMap F K (b ^ 2 - 4 * c) := by
    simp only [y, map_sub, map_pow, map_mul, map_ofNat]
    linear_combination 4 * h0
  have hyF : y ∉ Set.range (algebraMap F K) := by
    rintro ⟨r, hr⟩
    apply hθ
    refine ⟨(r - b) / 2, ?_⟩
    rw [map_div₀, map_sub, hr, map_ofNat]
    simp only [y, add_sub_cancel_right]
    exact mul_div_cancel_left₀ _ two_ne_zero
  have hx0 : b ^ 2 - 4 * c ≠ 0 := by
    intro h
    rw [h, map_zero, pow_eq_zero_iff two_ne_zero] at hy2
    exact hyF ⟨0, by rw [hy2, map_zero]⟩
  refine ⟨Units.mk0 _ hx0, ?_, ⟨y, by rw [Units.val_mk0, ← hy2, sq]⟩, ?_⟩
  · rintro ⟨w, hw⟩
    rw [Units.val_mk0] at hw
    rw [hw, map_mul, ← sq, sq_eq_sq_iff_eq_or_eq_neg] at hy2
    rcases hy2 with h | h
    · exact hyF ⟨w, h.symm⟩
    · exact hyF ⟨-w, by rw [map_neg, h]⟩
  · rintro z hzF ⟨β, hβ⟩
    have hβF : β ∉ Set.range (algebraMap F K) := by
      rintro ⟨r, rfl⟩
      exact hzF ⟨r, (algebraMap F K).injective (by rw [map_mul, hβ])⟩
    obtain ⟨d, hd, hβd⟩ := exists_eq_mul_of_sq h2 two_ne_zero hyF hy2 hβF (s := z.val)
      (by rw [sq, hβ])
    refine ((squareClass_eq _ _).mpr ⟨Units.mk0 d hd, Units.ext ?_⟩).symm
    apply (algebraMap F K).injective
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_mk0, map_mul, map_pow,
      ← hy2, hβ, hβd]
    ring

theorem exists_unique_quadraticExtension (K : IntermediateField F (AlgebraicClosure F))
    (h2 : Module.finrank F K = 2) : ∃! a : SquareClass F, a ≠ 1 ∧ quadraticExtension a = K := by
  obtain ⟨x, hxF, ⟨β, hβ⟩, huniq⟩ := exists_nonsquare K h2
  have hβ' : algebraMap F (AlgebraicClosure F) x.val = (β : AlgebraicClosure F) ^ 2 := by
    rw [sq]
    exact congrArg Subtype.val hβ
  have hne : (QuotientGroup.mk x : SquareClass F) ≠ 1 := by
    intro h
    obtain ⟨w, hw⟩ := (QuotientGroup.eq_one_iff _).mp h
    exact hxF ⟨w.val, by rw [← hw]; simp [sq]⟩
  refine ⟨QuotientGroup.mk x, ⟨hne, ?_⟩, ?_⟩
  · obtain ⟨g, hg⟩ := (squareClass_eq x (Quotient.out (QuotientGroup.mk x : SquareClass F))).mp
      (QuotientGroup.out_eq' _).symm
    have hr : squareRoot (AlgebraicClosure F) (QuotientGroup.mk x) ∈ K := by
      have h := squareRoot_sq (AlgebraicClosure F) (QuotientGroup.mk x : SquareClass F)
      rw [hg, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, hβ', ← mul_pow,
        sq_eq_sq_iff_eq_or_eq_neg] at h
      have hm : (β : AlgebraicClosure F) * algebraMap F _ g.val ∈ K :=
        mul_mem β.2 (K.algebraMap_mem _)
      rcases h with h | h
      · exact h ▸ hm
      · exact h ▸ neg_mem hm
    have : FiniteDimensional F K := Module.finite_of_finrank_eq_succ h2
    refine eq_of_le_of_finrank_eq (adjoin_simple_le_iff.mpr hr) ?_
    rw [finrank_quadraticExtension_of_ne_one hne, h2]
  · rintro a' ⟨ha', rfl⟩
    have h := huniq (Quotient.out a') (out_not_isSquare ha') (isSquare_quadraticExtension a')
    rwa [QuotientGroup.out_eq'] at h

end B0200
