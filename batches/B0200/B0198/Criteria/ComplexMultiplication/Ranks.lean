module

public import B0198.Criteria.ComplexMultiplication.Faltings
public import B0198.Corollaries
public import B0198.Ranks.EllipticCurves

@[expose] public section

noncomputable section

namespace B0198.Criteria

open B0198.Arithmetic B0198.Twists NumberField

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
  {𝒜 : RealizationClass}

theorem faltings_of_realizes (hE : RealizationHypotheses 𝒜)
    {A : AbelianRealization F L} (hA : A ∈ 𝒜 F L) {E : WeierstrassCurve F} [E.IsElliptic]
    (hR : Realizes A E) {t n : ℤ} (hcm : HasComplexMultiplication E t n) : Faltings A := by
  obtain ⟨u, hu⟩ := (hE.ellipticEndomorphisms F L E A hA hR).2 t n hcm
  have hD : Module.finrank ℚ A.Endomorphisms = 2 := by
    rcases (hE.ellipticEndomorphisms F L E A hA hR).1 with ⟨-, h⟩ | ⟨h, -⟩
    · exact absurd ⟨t, n, hcm⟩ h
    · exact h
  exact faltings_of_quadratic A hR.1 (hE.equivariance F L A hA) (hE.weilBound F L A hA)
    (hE.polarisation F L A hA) (hE.rosatiPositive F L A hA) hD u hcm.1 hu

theorem skewHypotheses_of_faltings (hE : RealizationHypotheses 𝒜)
    {A : AbelianRealization F L} (hA : A ∈ 𝒜 F L) (hF : Faltings A) {u : A.Endomorphisms}
    (hu : A.rosati u = -u) (hu0 : u ≠ 0) :
    GeneratingHypotheses L A.rep A.badPrimes A.localKummer (skewForm A u) where
  continuous := hE.continuity F L A hA
  dyadic := (hE.neronOggShafarevich F L A hA).1
  semisimple := hF.1
  unramified := (hE.neronOggShafarevich F L A hA).2
  frobenius := noFrobeniusSigns_of_weilBound A (hE.weilBound F L A hA)
  stable := stable_localKummer A (hE.equivariance F L A hA) hF (hE.kummerDescent F L A hA)
  ne_zero := skewForm_ne_zero A (hE.polarisation F L A hA) hF hu0
  symm := skewForm_symm A (hE.polarisation F L A hA) hF hu
  cyclotomic := skewForm_cyclotomic A (hE.equivariance F L A hA) (hE.polarisation F L A hA) u
  isotropic := skewForm_isotropic A (hE.equivariance F L A hA) (hE.kummerDescent F L A hA)
    (hE.kummerIsotropy F L A hA) u

theorem vanishes_points_of_faltings (hG : B0198.Statements.GeneratingClasses)
    (hE : RealizationHypotheses 𝒜) {A : AbelianRealization F L} (hA : A ∈ 𝒜 F L)
    (hF : Faltings A) {u : A.Endomorphisms} (hu : A.rosati u ≠ u) :
    Vanishes Set.univ fun a => Module.finrank ℚ (A.Points a) := by
  have hP := hE.polarisation F L A hA
  have hK := hE.kummerDescent F L A hA
  have := finiteDimensional_endomorphisms A (hE.rosatiPositive F L A hA)
  have hs : A.rosati (u - A.rosati u) = -(u - A.rosati u) := by
    rw [rosati_sub A hP hF, rosati_rosati A hP hF, neg_sub]
  have h0 : u - A.rosati u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
  have hH := skewHypotheses_of_faltings hE hA hF hs h0
  refine vanishes_of_generating hG hH _ (fun a ha => ?_) (fun a => ?_)
  · have := hE.mordellWeil F L A hA a
    obtain ⟨P, hP0⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℚ)).mp (Nat.pos_of_ne_zero ha)
    exact isGenerating_of_point A (hE.equivariance F L A hA) hF hK a P hP0
  · have := selmer_finiteDimensional hG hH a
    exact (finrank_points_le A hK (hE.mordellWeil F L A hA) a).trans (Nat.le_add_left _ _)

theorem vanishes_rank_of_realizationHypotheses (hG : B0198.Statements.GeneratingClasses)
    (hE : RealizationHypotheses 𝒜) (E : WeierstrassCurve F) [E.IsElliptic]
    (hcm : ComplexMultiplication E) :
    Vanishes Set.univ fun a => rank (quadraticTwist E a) := by
  obtain ⟨A, hA, hR⟩ := hE.weierstrass F (AlgebraicClosure F) E
  obtain ⟨t, n, h⟩ := hcm
  have hF := faltings_of_realizes hE hA hR h
  obtain ⟨u, hu⟩ := (hE.ellipticEndomorphisms F _ E A hA hR).2 t n h
  have hne := rosati_ne_of_quadratic A (hE.rosatiPositive F _ A hA) u h.1 hu
  have := vanishes_points_of_faltings hG hE hA hF hne
  simpa only [rank_twist_eq hR] using this

theorem endSpan_idempotent_of_faltings (hE : RealizationHypotheses 𝒜)
    {A : AbelianRealization F L} (hA : A ∈ 𝒜 F L) (hF : Faltings A) {E : WeierstrassCurve F}
    [E.IsElliptic] (hR : Realizes A E) (hcm : ComplexMultiplicationFieldAtTwo E)
    {e : Module.End ℚ_[2] (Space (2 * A.dimension))} (he : e ∈ endSpan A) (hee : e * e = e) :
    e = 0 ∨ e = 1 := by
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
  have hli2 := linearIndependent_endAction A hF u hc.1 hu
  exact idempotent_of_quadratic _ t n hU hli2 hsq c d hee

theorem vanishes_selmerCorank_of_realizationHypotheses (hG : B0198.Statements.GeneratingClasses)
    (hE : RealizationHypotheses 𝒜) {A : AbelianRealization F L} (hA : A ∈ 𝒜 F L)
    {E : WeierstrassCurve F} [E.IsElliptic] (hR : Realizes A E)
    (hcm : ComplexMultiplicationFieldAtTwo E) : Vanishes Set.univ A.selmerCorank := by
  obtain ⟨t, n, hc, hsq⟩ := hcm
  have hF := faltings_of_realizes hE hA hR hc
  obtain ⟨u0, hu0⟩ := (hE.ellipticEndomorphisms F L E A hA hR).2 t n hc
  have hu := rosati_ne_of_quadratic A (hE.rosatiPositive F L A hA) u0 hc.1 hu0
  set u := 2 * u0 - (t : A.Endomorphisms)
  have hP := hE.polarisation F L A hA
  have hs : A.rosati (u - A.rosati u) = -(u - A.rosati u) := by
    rw [rosati_sub A hP hF, rosati_rosati A hP hF, neg_sub]
  have hH := skewHypotheses_of_faltings hE hA hF hs (sub_ne_zero.mpr (Ne.symm hu))
  refine vanishes_of_generating hG hH _ (fun a ha => ?_) (fun a => Nat.le_add_left _ _)
  have := selmer_finiteDimensional hG hH a
  have : Nontrivial (selmer L A.rep A.badPrimes A.localKummer a) :=
    Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero ha)
  obtain ⟨c, hc0⟩ := exists_ne (0 : selmer L A.rep A.badPrimes A.localKummer a)
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ c.1
  refine ⟨z, hz ▸ c.2, fun e he hee he0 hx => ?_⟩
  rcases endSpan_idempotent_of_faltings hE hA hF hR ⟨t, n, hc, hsq⟩
    (mem_endSpan_of_commute A hF e he) hee with h | h
  · exact he0 h
  · apply hc0
    apply Subtype.ext
    rw [← hz, Submodule.coe_zero, B0198.Twists.mk_eq_zero_iff]
    obtain ⟨x, hx⟩ := hx
    exact ⟨x, fun g => by rw [← hx g, h, one_apply_eq_self]⟩

theorem complexMultiplicationRanksOfRealizations
    (hG : B0198.Statements.GeneratingClasses) :
    ComplexMultiplicationRanksOfRealizations := by
  intro 𝒜 hE F L _ _ _ _ _ E _ U hU hcm
  exact ⟨vanishes_of_density hU (vanishes_rank_of_realizationHypotheses hG hE E hcm),
    fun hf A hA hR =>
      vanishes_of_density hU (vanishes_selmerCorank_of_realizationHypotheses hG hE hA hR hf)⟩

end B0198.Criteria
