module

public import B0062.Main
public import B0187.Groups.CommonEmbedding
public import B0190.Approximation
public import B0190.Generators

public section

namespace B0190

open B0062.Statements (EL V HasPropertyT IsSofic IsLinearSofic)
open B0187 B0187.Statements
open scoped commutatorElement

universe u v w

theorem exists_nonsofic (k : Type w) [Field k] :
    ∃ (H : Type) (_ : Group H), Countable H ∧ IsLinearSofic k H ∧ ¬ IsSofic H := by
  rcases CharP.exists' k with h | ⟨p, hp, h⟩
  · obtain ⟨_, _, _, _, hl, hn⟩ := B0062.linearSoficNotSofic.{w}
    have := B0062.countable_GL (MonoidAlgebra ℤ V) 4
    exact ⟨EL 4 (MonoidAlgebra ℤ V), inferInstance, inferInstance, hl k, hn⟩
  · obtain ⟨_, _, hl, hn⟩ := B0062.linearSoficNotSoficFiniteField.{w} p hp.out
    have := B0062.countable_GL (MonoidAlgebra (ZMod p) V) 4
    exact ⟨EL 4 (MonoidAlgebra (ZMod p) V), inferInstance, inferInstance, hl k, hn⟩

theorem nonsofic_extension {k : Type w} [Field k] (G : ℕ → Type u) [∀ j, Group (G j)]
    (hc : ∀ j, Countable (G j)) (d : ∀ j, G j → G j → ℝ)
    (hd : ∀ j, IsRankMetric k (G j) (d j)) :
    ∃ (L : Type w) (_ : Group L) (r : L → L → ℝ) (ι : ∀ j, G j →* L),
      Countable L ∧ IsRankMetric k L r ∧ ¬ IsSofic L ∧
      ∀ j, Function.Injective (ι j) ∧ ∀ x y, r (ι j x) (ι j y) = d j x y := by
  obtain ⟨H, _, hH, hl, hn⟩ := exists_nonsofic k
  obtain ⟨e, he, _⟩ := exists_rankMetric_of_isLinearSofic hH hl
  obtain ⟨A, _, a, f, ha, hr, hf⟩ := exists_countable_joint_embedding G d hc hd
  obtain ⟨L, _, r, i, j, hL, hm, hi, hj, hri, _⟩ := exists_joint_embedding ha hH hr he
  refine ⟨L, inferInstance, r, fun n => i.comp (f n), hL, hm,
    fun hs => hn (isSofic_of_injective j hj hs), fun n => ⟨hi.comp (hf n).1, ?_⟩⟩
  exact fun x y => (hri _ _).trans ((hf n).2 x y)

theorem projectiveGroup {D : Type*} [Ring D] [Infinite D]
    [IsSimpleGroup (ProjectiveElementaryGroup D)] (hg : IsGeneratedAsRing 2 D) :
    ∃ (S : Type) (_ : Group S) (_ : S ≃* ProjectiveElementaryGroup D),
      Infinite S ∧ IsSimpleGroup S ∧ Group.FG S ∧ HasPropertyT S ∧
      (∃ t : Fin 5 → S, Subgroup.closure (Set.range t) = ⊤) ∧
      ∀ m : ℕ, 2 ≤ m → ∃ π : EL 5 (FreeAlgebra ℤ (Fin m)) →* S, Function.Surjective π := by
  let P := ProjectiveElementaryGroup D
  have : Countable P := countable_projectiveElementaryGroup hg
  have : Infinite P := infinite_projectiveElementaryGroup
  let S := Shrink.{0} P
  let e : S ≃* P := Shrink.mulEquiv
  let π := e.symm.toMonoidHom.comp (projectiveMap D)
  have hπ : Function.Surjective π := e.symm.surjective.comp (QuotientGroup.mk'_surjective _)
  obtain ⟨hfg, ht, _, h₂⟩ := elementaryGroup_quotient_properties hg π hπ
  exact ⟨S, inferInstance, e, Infinite.of_injective e.symm e.symm.injective, e.isSimpleGroup,
    hfg, ht, five_generators hg π hπ, freeAlgebra_quotient_of_two h₂⟩

set_option maxHeartbeats 1600000 in
theorem commonEmbeddings : CommonEmbedding.{u,w} B0190.Statements.HasJointEmbeddings := by
  apply commonEmbedding_of_rankMetric
  intro k _ G _ hc d hd
  obtain ⟨L, _, t, l, hL, hmet, hnso, hl⟩ := nonsofic_extension G hc d hd
  obtain ⟨ω, n, B, f, hn, hB, hv, hs, hcmp, hz, hf, he, b, hcom⟩ :=
    exists_regular_subring_embedding hL hmet
  obtain ⟨β, hβ, h0⟩ := exists_surjective_of_countable B hB
  let D := envelopeSubring β
  let i := envelopeRingHom β hβ
  have hi := envelopeRingHom_injective β hβ
  have hg := isGeneratedAsRing_envelopeSubring β h0
  have hρ := isSylvesterRank_comap B.subtype (isSylvesterRank_quotientRank hn)
  have hu := isUnique_of_strictRankComparison hρ hcmp
  have hfaith := faithful_comap_of_injective (isFaithful_quotientRank hn) B.subtype
    Subtype.val_injective
  have hreal := isMatrixRealizable_comap B.subtype
    (isMatrixRealizable_of_isAlgebraRealizable
      (isAlgebraRealizable_quotientRank (k := k) (ω := ω) hn))
  obtain ⟨r, hr, hri⟩ := unique_extension_of_homeomorphism hu i
    (isRankHomeomorphism_envelopeRingHom β hβ)
  have hreg : IsRegularSubring i r :=
    ⟨hi, hB, hs, hv, by rw [hri]; exact hu, by rw [hri]; exact hcmp⟩
  have hnt : Nontrivial B := @IsSimpleRing.instNontrivial B _ hs
  have hinf : Infinite D := infinite_envelopeSubring β
  have hsimple := isSimpleGroup_projectiveEnvelope β hβ hρ hfaith hv
  obtain ⟨F, hF, _, _⟩ := exists_central_embedding hβ hn B.subtype Subtype.val_injective hz
  have hn' (i : ℕ) : 0 < pairedSize n i := Nat.mul_pos (Nat.two_pow_pos _) (hn _)
  have hlin : IsLinearSofic k Dˣ :=
    isLinearSofic_of_isRankMetric (isRankMetric_of_unit_hom hn' (Units.map F.toMonoidHom)
      (fun _ _ h => Units.ext (hF (congrArg Units.val h))))
  obtain ⟨S, _, E, hS, hss, hfg, ht, hgen, hq⟩ := projectiveGroup hg
  obtain ⟨e, j, hem, hj, hjd⟩ := exists_projective_embedding hn B.subtype
    Subtype.val_injective hz β hβ f hf (fun x => by
      obtain ⟨a, ha⟩ := hcom x
      exact ⟨a, b, ha⟩) t he
  let φ : Bˣ →* Dˣ := Units.map i.toMonoidHom
  have hφ : Function.Injective φ := fun _ _ h => Units.ext (hi (congrArg Units.val h))
  have hns : ¬ IsSofic Bˣ := fun h => hnso (isSofic_of_injective f hf h)
  let ψ := E.symm.toMonoidHom.comp j
  have hψ : Function.Injective ψ := E.symm.injective.comp hj
  refine ⟨D, inferInstance, r, fun m => (φ.comp f).comp (l m), B, inferInstance, i, b,
    S, inferInstance, fun x y => e (E x) (E y), fun m => ψ.comp (l m),
    countable_of_isGeneratedAsRing hg, hinf, (isSimpleRing_envelopeSubring_iff β hβ).mpr hs,
    hg, hr, (isFaithful_iff_envelopeRingHom β hβ r hr.1).mpr ?_,
    (isMatrixRealizable_iff_envelopeRingHom β hβ k r hr.1).mpr ?_, hreg,
    hasSameCentre_envelopeRingHom β hβ, isDyadicMatrixCompletion_envelopeRingHom β hβ,
    ⟨E⟩, hS, hss, hfg, ht, hgen, hq, isRankMetric_comap hem E.toMonoidHom E.injective,
    fun h => hnso (isSofic_of_injective ψ hψ h), fun h => hns (isSofic_of_injective φ hφ h),
    hns, hlin, isLinearSofic_of_injective φ hφ hlin,
    fun m => ⟨(hφ.comp hf).comp (hl m).1, ?_, ?_, hψ.comp (hl m).1, ?_⟩⟩
  · rw [hri]
    exact hfaith
  · rw [hri]
    exact hreal
  · intro x y
    have h := (he (l m x) (l m y)).trans ((hl m).2 x y)
    rw [← hri] at h
    change r 1 1 (Matrix.of fun _ _ => i (f (l m x)).val - i (f (l m y)).val) = _
    rw [← i.map_sub (f (l m x)).val (f (l m y)).val]
    exact h
  · intro x
    obtain ⟨a, ha⟩ := hcom (l m x)
    refine ⟨a, ?_⟩
    change φ (a * b * a⁻¹ * b⁻¹) = φ (f (l m x))
    rw [← ha, commutatorElement_def]
  · intro x y
    simpa only [ψ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.apply_symm_apply, (hl m).2] using hjd (l m x) (l m y)

end B0190
