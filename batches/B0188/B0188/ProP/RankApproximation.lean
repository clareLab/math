module

public import B0188.ProP.QuotientLimits
public import B0188.ProP.SeparatingChains
public import B0188.ProP.VirtualRankLimit

public section

namespace B0188

open B0176 B0183 Filter Topology IsLocalRing

universe v u w z

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [IsDomain R]

theorem integralNet_of_residue [IsDiscreteValuationRing R] (ch : SeparatingChain G)
    (h : HasIntegralApproximation G (ResidueField R)) : IntegralNet G R := by
  intro a c A
  obtain ⟨s, hs, M, hm⟩ := exists_smul_matrix_eq A
  obtain ⟨d, hl, hu⟩ := rankLimit_of_residue h (IsDiscreteValuationRing.not_a_field R) M
  refine ⟨d, ?_, ?_⟩
  · rw [← quotientRankLimit_smul_iff hs, hm]
    exact (rankLimit_iff_tendsto_atBot ch _ _).mp hl
  rw [← quotientRankBound_smul_iff hs, hm]
  exact hu

theorem integralNet_of_fields [IsNoetherianRing R] (hp : ¬IsUnit (p : R))
    (ch : SeparatingChain G)
    (h : ∀ (k : Type u) [Field k] [CharP k p], HasIntegralApproximation G k) :
    IntegralNet G R := by
  intro a c A
  obtain ⟨s, hs, M, hm⟩ := exists_smul_matrix_eq A
  have liftRank (O : Type u) [CommRing O] [IsDomain O] [IsLocalRing O] [IsNoetherianRing O]
      (f : R →+* O) (hf : Function.Injective f) (ho : (p : O) ∈ maximalIdeal O) :
      ∃ d : ℕ, QuotientRankLimit A d ∧ QuotientRankBound A d := by
    let B := (M.map (mapCoefficients G f)).map (toLocalization G O)
    obtain ⟨d, hl, hu⟩ := compact_rankLimit_of_residue ho h B
    have he : normalizedRank B = normalizedRank A := by
      funext U
      unfold B
      rw [normalizedRank_mapCoefficients f hf, ← hm, normalizedRank_smul hs]
    have ht := (rankLimit_iff_tendsto_atBot ch _ _).mp hl
    unfold QuotientRankBound at hu
    rw [he] at ht hu
    exact ⟨d, ht, hu⟩
  by_cases hz : (p : R) = 0
  · apply liftRank (FractionRing R) (algebraMap R _) (IsFractionRing.injective R _)
    rw [← map_natCast (algebraMap R (FractionRing R)), hz, map_zero]
    exact zero_mem _
  obtain ⟨O, _, _, _, _, _, f, hf, ho⟩ := exists_complete_principal_extension hz hp
  rw [map_natCast] at ho
  exact liftRank O f hf ho

variable [T2Space G] (hg : IsProPGroup p G)

include hg in
theorem chain_and_approximation (h : CountableFreeOrExtension.{v,w} p G) :
    Nonempty (SeparatingChain G) ∧
    ∀ (k : Type u) [Field k] [CharP k p], HasIntegralApproximation G k := by
  rcases h with ⟨X, hc, ⟨b⟩⟩ | he | ⟨hf, ht, hv⟩
  · exact ⟨(FreeProPBasis.exists_chain_iff_countable hg b).mpr hc,
      free_integral_approximation hg b⟩
  · exact ⟨chain_of_free_extension hg he, fun _ _ _ =>
      integralApproximation_of_freeByPadic hg he⟩
  exact ⟨IsProPGroup.separatingChain_of_finite_generation hg hf,
    residualVirtualRank p G hg hf ht hv⟩

include hg in
theorem integralNet_of_extension [IsNoetherianRing R] (hp : ¬IsUnit (p : R))
    (h : FreeOrExtension.{v,w} p G) : IntegralNet G R := by
  rcases h with ⟨X, ⟨b⟩⟩ | hv
  · intro a c A
    obtain ⟨_, _, d, hl, hu, _⟩ := (freeApproximation.{u,v,w,u}).2 p R hp G hg X b A
    exact ⟨d, hl, hu⟩
  obtain ⟨⟨ch⟩, hr⟩ := chain_and_approximation.{v,u,w} hg (Or.inr hv)
  exact integralNet_of_fields hp ch hr

omit [T2Space G] in
theorem IntegralNet.of_injective {S : Type z} [CommRing S] [IsDomain S]
    (f : R →+* S) (hf : Function.Injective f) (h : IntegralNet G S) : IntegralNet G R := by
  intro a c A
  obtain ⟨s, hs, M, hm⟩ := exists_smul_matrix_eq A
  let B := (M.map (mapCoefficients G f)).map (toLocalization G S)
  obtain ⟨d, hl, hu⟩ := h B
  have he : normalizedRank B = normalizedRank A := by
    funext U
    unfold B
    rw [normalizedRank_mapCoefficients f hf, ← hm, normalizedRank_smul hs]
  unfold QuotientRankLimit at hl
  unfold QuotientRankBound at hu
  rw [he] at hl hu
  exact ⟨d, hl, hu⟩

include hg in
theorem integralNet_of_domain (hR : IsNoetherianRing R ∨ CharP R p) (hp : ¬IsUnit (p : R))
    (h : FreeOrExtension.{v,w} p G) : IntegralNet G R := by
  rcases hR with hR | hR
  · exact integralNet_of_extension hg hp h
  apply IntegralNet.of_injective (algebraMap R (FractionRing R)) (IsFractionRing.injective R _)
  have hp' : ¬IsUnit (p : FractionRing R) := by
    rw [← map_natCast (algebraMap R (FractionRing R)), CharP.cast_eq_zero R p, map_zero]
    exact not_isUnit_zero
  intro a c A
  exact integralNet_of_extension (R := FractionRing R) hg hp' h A

theorem rankApproximation : Statements.RankApproximation := by
  intro p _ R _ _ hR hp G _ _ _ _ _
  constructor
  · intro hg h
    exact IntegralNet.limits (integralNet_of_domain hg hR hp h)
  constructor
  · intro H _ ho hh h
    exact IntegralNet.overgroup H ho (integralNet_of_domain hh hR hp h)
  intro _ hg a b c A B hab
  refine ⟨(positiveCharacteristicHomologyLimit A B hab hg).1, ?_⟩
  have ha := (residualTransfer.{_,_,0}.1 p R G hg A).2
  have hb := (residualTransfer.{_,_,0}.1 p R G hg B).2
  unfold QuotientRankLimit at ha hb
  rw [show normalizedHomology A B = _ from funext (normalizedHomology_eq A B hab)]
  exact (tendsto_const_nhds.sub ha).sub hb

theorem fieldRankLimits :
    ∀ (p : ℕ) [Fact p.Prime] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G], IsProPGroup p G →
      ((∃ f : G →* Multiplicative ℤ_[p], Continuous f ∧ Function.Surjective f ∧
        ∃ X : Type w, Nonempty (FreeProPBasis p f.ker X)) ∨ TorsionFreeVirtualExtension p G) →
      ∀ (k : Type u) [Field k] [CharP k p], Statements.FieldRankLimits G k := by
  intro p _ G _ _ _ _ _ hg h k _ _
  rcases h with ⟨f, hf, hs, X, ⟨b⟩⟩ | ⟨hf, ht, hv⟩
  · have := openNormal_nonempty G
    have lim {a c : ℕ} (A : Mat (completedGroupAlgebra G k) a c) :
        Tendsto (integralRank A) atBot (𝓝 (innerRank A : ℝ)) ∧
        ∀ U, integralRank A U ≤ innerRank A := by
      have hu (U) : integralRank A U ≤ innerRank A :=
        (normalizedRank_le_innerRank _ _).trans
          (Nat.cast_le.mpr (innerRank_map_le (toLocalization G k).toRingHom A))
      refine ⟨?_, hu⟩
      rw [innerRank_eq_iSup_of_free_kernel hg f hf hs b A]
      exact tendsto_atBot_ciSup (normalizedRank_antitone hg (A.map (toLocalization G k)))
        ⟨innerRank A, Set.forall_mem_range.mpr hu⟩
    have hn : Nontrivial (completedGroupAlgebra G k) := by
      obtain ⟨U, _⟩ := hg.basis Set.univ univ_mem
      refine ⟨0, 1, fun he => ?_⟩
      have hh := congrArg (quotientEvaluation k U) he
      rw [map_zero, map_one] at hh
      exact zero_ne_one hh
    refine ⟨⟨hn, ?_⟩, fun {_ _} A => lim A⟩
    intro a m c A B hab
    let l := (toLocalization G k).toRingHom
    have he : A.map l * B.map l = 0 := by
      rw [← Matrix.map_mul, hab]
      ext
      simp
    have he' := ((tendsto_const_nhds (x := (m : ℝ))).sub (lim A).1).sub (lim B).1
    have hle := ge_of_tendsto he' (Eventually.of_forall fun U => by
      change 0 ≤ (m : ℝ) - normalizedRank (A.map l) U - normalizedRank (B.map l) U
      rw [← normalizedHomology_eq _ _ he U]
      unfold normalizedHomology
      positivity)
    rw [sub_sub, sub_nonneg] at hle
    exact_mod_cast hle
  exact residualSylvester_virtual hg hf ht hv k

theorem fieldApproximation : Statements.FieldApproximation := by
  intro p _ G _ _ _ _ _ hg h k _ _
  have hk := fieldRankLimits p G hg h k
  refine ⟨hk, ?_⟩
  intro L _ _ f a c A
  have := openNormal_nonempty G
  have hl := ((fieldRankLimits p G hg h L).2 (A.map (mapCoefficients G f))).1
  have he : integralRank (A.map (mapCoefficients G f)) = integralRank A :=
    funext (normalizedRank_mapCoefficients f f.injective A)
  rw [he] at hl
  exact_mod_cast tendsto_nhds_unique hl (hk.2 A).1

end B0188

namespace B0188

open B0176 B0183 Filter

theorem freeSylvesterRank : Statements.FreeSylvesterRank := by
  intro p _ R _ _ _ _ _ G _ _ _ _ _ hG X b
  refine ⟨FreeProPBasis.exists_chain_iff_countable hG b, fun hc => ?_⟩
  obtain ⟨ch⟩ := (FreeProPBasis.exists_chain_iff_countable hG b).mpr hc
  obtain ⟨r, hr, hl⟩ := exists_integral_sylvesterMatrixRank (R := R) hG b ch
  refine ⟨@r, hr, ?_⟩
  intro m n A
  obtain ⟨ht, hu⟩ := hl A
  have hb : BddAbove (Set.range (normalizedRank A)) := ⟨r A, Set.forall_mem_range.mpr hu⟩
  have : Nonempty (OpenNormalSubgroup G) := ⟨ch.subgroup 0⟩
  refine ⟨le_antisymm (ciSup_le hu) ?_, (rankLimit_iff_tendsto_atBot ch _ _).mp ht⟩
  exact le_of_tendsto (ht ch) (Eventually.of_forall fun i => le_ciSup hb (ch.subgroup i))

end B0188
