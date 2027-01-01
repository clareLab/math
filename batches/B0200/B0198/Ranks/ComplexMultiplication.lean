module

public import B0198.Ranks.Elliptic

@[expose] public section

noncomputable section

namespace B0198.Twists

open B0198.Arithmetic NumberField Polynomial

theorem quadratic_no_rational_root {t n : ℤ} (h : t ^ 2 < 4 * n) (q : ℚ) :
    q * q - t * q + n ≠ 0 := by
  intro hq
  have h' : ((t : ℚ)) ^ 2 < 4 * n := by exact_mod_cast h
  nlinarith [sq_nonneg (2 * q - t)]

theorem idempotent_of_quadratic {E : Type} [Ring E] [Algebra ℚ_[2] E] (U : E) (t n : ℤ)
    (hU : U * U = (t : E) * U - n) (hli : LinearIndependent ℚ_[2] ![(1 : E), U])
    (hsq : ¬IsSquare ((t ^ 2 - 4 * n : ℤ) : ℚ_[2])) (c d : ℚ_[2])
    (he : (c • 1 + d • U) * (c • 1 + d • U) = c • 1 + d • U) :
    c • (1 : E) + d • U = 0 ∨ c • (1 : E) + d • U = 1 := by
  have hp : aeval U (X ^ 2 - Polynomial.C (t : ℚ_[2]) * X + Polynomial.C (n : ℚ_[2])) = 0 := by
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_intCast]
    rw [sq, hU]
    abel
  have hpoly : (Polynomial.C c + Polynomial.C d * X) * (Polynomial.C c + Polynomial.C d * X) =
      Polynomial.C (d ^ 2) * (X ^ 2 - Polynomial.C (t : ℚ_[2]) * X + Polynomial.C (n : ℚ_[2])) +
        (Polynomial.C (c ^ 2 - d ^ 2 * n) + Polynomial.C (2 * c * d + d ^ 2 * t) * X) := by
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
    ring
  have hev : ∀ a b : ℚ_[2], aeval U (Polynomial.C a + Polynomial.C b * X) = a • 1 + b • U :=
    fun a b => by
      simp only [map_add, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul]
  have h2 := congrArg (aeval U) hpoly
  rw [map_mul, hev, map_add, map_mul, hp, mul_zero, zero_add, hev, he] at h2
  have hz : (c ^ 2 - d ^ 2 * n - c) • (1 : E) + (2 * c * d + d ^ 2 * t - d) • U = 0 := by
    have : (c ^ 2 - d ^ 2 * n - c) • (1 : E) + (2 * c * d + d ^ 2 * t - d) • U =
        ((c ^ 2 - d ^ 2 * n) • 1 + (2 * c * d + d ^ 2 * t) • U) - (c • 1 + d • U) := by
      simp only [sub_smul]
      abel
    rw [this, ← h2, sub_self]
  obtain ⟨h1, h3⟩ := LinearIndependent.pair_iff.mp hli _ _ hz
  by_cases hd : d = 0
  · subst hd
    have hc : c * (c - 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp hc with h | h
    · left
      simp [h]
    · right
      rw [sub_eq_zero] at h
      simp [h]
  · exfalso
    apply hsq
    have h4 : 2 * c + d * t = 1 := by
      have : d * (2 * c + d * t - 1) = 0 := by linear_combination h3
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hd
      · linear_combination h
    refine ⟨d⁻¹, ?_⟩
    push_cast
    field_simp
    linear_combination (d * t + 1 - 2 * c) * h4 + 4 * h1

theorem linearIndependent_quadratic {D : Type} [DivisionRing D] [Algebra ℚ D] (u : D) {t n : ℤ}
    (ht : t ^ 2 < 4 * n) (hu : u * u = (t : D) * u - n) : LinearIndependent ℚ ![(1 : D), u] := by
  refine (LinearIndependent.pair_iff' one_ne_zero).mpr fun q hq => ?_
  have hu' : u = algebraMap ℚ D q := by
    rw [← hq, Algebra.algebraMap_eq_smul_one]
  have hq' : algebraMap ℚ D (q * q) = algebraMap ℚ D (t * q - n) := by
    rw [map_mul, map_sub, map_mul, map_intCast, map_intCast, ← hu', hu]
  have := (algebraMap ℚ D).injective hq'
  exact quadratic_no_rational_root ht q (by rw [this]; ring)

theorem linearIndependent_endAction {F L : Type} [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L] (A : AbelianRealization F L) (hF : Faltings A)
    (u : A.Endomorphisms) {t n : ℤ} (ht : t ^ 2 < 4 * n)
    (hu : u * u = (t : A.Endomorphisms) * u - n) :
    LinearIndependent ℚ_[2]
      ![(1 : Module.End ℚ_[2] (Space (2 * A.dimension))), A.endAction u] := by
  have := hF.2.2 2 ![1, u] (by simpa using linearIndependent_quadratic u ht hu)
  convert this using 1
  funext i
  fin_cases i <;> simp

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
  {𝒜 : RealizationClass} {w : RootNumbers}

theorem endSpan_idempotent (hE : ExternalTheorems 𝒜 w) {A : AbelianRealization F L}
    (hA : A ∈ 𝒜 F L) {E : WeierstrassCurve F} [E.IsElliptic] (hR : Realizes A E)
    (hcm : ComplexMultiplicationFieldAtTwo E) {e : Module.End ℚ_[2] (Space (2 * A.dimension))}
    (he : e ∈ endSpan A) (hee : e * e = e) : e = 0 ∨ e = 1 := by
  obtain ⟨t, n, hc, hsq⟩ := hcm
  obtain ⟨u, hu⟩ := (hE.ellipticEndomorphisms F L E A hA hR).2 t n hc
  have hD : Module.finrank ℚ A.Endomorphisms = 2 := by
    rcases (hE.ellipticEndomorphisms F L E A hA hR).1 with ⟨-, h⟩ | ⟨h, -⟩
    · exact absurd ⟨t, n, hc⟩ h
    · exact h
  have hli := linearIndependent_quadratic u hc.1 hu
  have hfd := finiteDimensional_endomorphisms A (hE.rosatiPositive F L A hA)
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis (Fin 2) ℚ A.Endomorphisms, ⇑b = ![1, u] :=
    ⟨basisOfLinearIndependentOfCardEqFinrank hli (by simp [hD]),
      coe_basisOfLinearIndependentOfCardEqFinrank _ _⟩
  have hspan : ∀ x : A.Endomorphisms, ∃ p q : ℚ, x = p • 1 + q • u := fun x => by
    have := b.sum_repr x
    rw [Fin.sum_univ_two, hb] at this
    exact ⟨b.repr x 0, b.repr x 1, by simpa using this.symm⟩
  have hform : ∀ f ∈ endSpan A, ∃ c d : ℚ_[2], f = c • 1 + d • A.endAction u := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨x, rfl⟩ := hf
      obtain ⟨p, q, rfl⟩ := hspan x
      exact ⟨p, q, by rw [map_add, endAction_smul, endAction_smul, map_one]⟩
    | zero => exact ⟨0, 0, by simp⟩
    | add f f' _ _ h h' =>
      obtain ⟨c, d, rfl⟩ := h
      obtain ⟨c', d', rfl⟩ := h'
      exact ⟨c + c', d + d', by simp only [add_smul]; abel⟩
    | smul r f _ h =>
      obtain ⟨c, d, rfl⟩ := h
      exact ⟨r * c, r * d, by simp only [smul_add, smul_smul]⟩
  obtain ⟨c, d, rfl⟩ := hform e he
  have hU : A.endAction u * A.endAction u =
      ((t : ℤ) : Module.End ℚ_[2] (Space (2 * A.dimension))) * A.endAction u - (n : ℤ) := by
    rw [← map_mul, hu, map_sub, map_mul, map_intCast, map_intCast]
  have hli2 := linearIndependent_endAction A (hE.faltings F L A hA) u hc.1 hu
  exact idempotent_of_quadratic _ t n hU hli2 hsq c d hee

theorem vanishes_selmerCorank_of_field (hG : Statements.GeneratingClasses)
    (hE : ExternalTheorems 𝒜 w) {A : AbelianRealization F L} (hA : A ∈ 𝒜 F L)
    {E : WeierstrassCurve F} [E.IsElliptic] (hR : Realizes A E)
    (hcm : ComplexMultiplicationFieldAtTwo E) : Vanishes Set.univ A.selmerCorank := by
  obtain ⟨t, n, hc, hsq⟩ := hcm
  obtain ⟨u, hu⟩ := rosati_ne_of_complexMultiplication hE.toRealizationHypotheses hA E hR hc
  have hP := hE.polarisation F L A hA
  have hF := hE.faltings F L A hA
  have hs : A.rosati (u - A.rosati u) = -(u - A.rosati u) := by
    rw [rosati_sub A hP hF, rosati_rosati A hP hF, neg_sub]
  have hH := skew_hypotheses A hE.toSemisimpleAbelianHypotheses hA hs
    (sub_ne_zero.mpr (Ne.symm hu))
  refine vanishes_of_generating hG hH _ (fun a ha => ?_) (fun a => Nat.le_add_left _ _)
  have := selmer_finiteDimensional hG hH a
  have : Nontrivial (selmer L A.rep A.badPrimes A.localKummer a) :=
    Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero ha)
  obtain ⟨c, hc0⟩ := exists_ne (0 : selmer L A.rep A.badPrimes A.localKummer a)
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ c.1
  refine ⟨z, hz ▸ c.2, fun e he hee he0 hx => ?_⟩
  rcases endSpan_idempotent hE hA hR ⟨t, n, hc, hsq⟩ (mem_endSpan_of_commute A hF e he)
    hee with h | h
  · exact he0 h
  · apply hc0
    apply Subtype.ext
    rw [← hz, Submodule.coe_zero, mk_eq_zero_iff]
    obtain ⟨x, hx⟩ := hx
    exact ⟨x, fun g => by rw [← hx g, h, one_apply_eq_self]⟩

end B0198.Twists
