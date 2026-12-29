module

public import B0188.ProP.FoxRefinement

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MonoidAlgebra

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {p : ℕ} [Fact p.Prime] {X : Type w} {R : Type u} [Field R]
  {f : G →* Multiplicative ℤ_[p]} {t : Multiplicative ℤ_[p] →* G} [CompactSpace f.ker]
  {he : Function.RightInverse t f} {hp : (p : R) ∈ (⊥ : Ideal R)}
  {hG : IsProPGroup p G} {b : FreeProPBasis p f.ker X}

namespace FoxDerivatives

variable (D : FoxDerivatives f t he hp hG b) (hf : Continuous (t.comp f))
  (V : OpenNormalSubgroup G)

include hf in
theorem exists_padic_quotients (ht : Continuous t) (J : Finset X) (n₀ : ℕ) :
    let j := Multiplicative.ofAdd (1 : ℤ_[p])
    ∃ n ≥ n₀, ∃ B : OpenNormalSubgroup G, B ≤ V ∧
    ∀ m₀ : ℕ, ∃ m ≥ m₀, ∃ (U W : OpenNormalSubgroup G) (hb : U ≤ B) (_ : W ≤ U)
      (S : SectionQuotient f t W) (g : S.proj.range),
      QuotientGroup.mk' W.toSubgroup (t j) = g.val ∧
      Nat.card S.proj.range = p ^ (n + m) ∧
      subgroupIntersection f.ker U = subgroupIntersection f.ker V ∧
      (∀ x ∈ J, ∀ y z : completedGroupAlgebra G R, quotientEvaluation R W y =
        quotientEvaluation R W z → quotientEvaluation R U (D.deriv x y) =
          quotientEvaluation R U (D.deriv x z)) ∧
      Nat.card (GroupQuotient U) = p ^ m * Nat.card (GroupQuotient B) ∧
      let τ := QuotientGroup.mk' U.toSubgroup (t (j ^ (p ^ n)))
      (quotientHom hb).ker = Subgroup.zpowers τ ∧ τ ∈ Subgroup.center (GroupQuotient U) ∧
      τ ^ (p ^ m) = 1 := by
  intro j
  obtain ⟨L₀, hl₀, hc⟩ := D.exists_deriv_refinement hf V J
  obtain ⟨L, hl', n, hn', hn⟩ := exists_large_section_order hG f t he L₀ n₀
  have hl := hl'.trans hl₀
  let B := sectionRefinement f t hf V L
  refine ⟨n, hn', B, sectionRefinement_le f t hf V L, fun m₀ => ?_⟩
  obtain ⟨K, hk, r, hr, horder⟩ := exists_large_section_order hG f t he L (n + m₀)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ r by omega)
  let U := sectionRefinement f t hf V K
  let W := invariantSubgroup f t hf K
  let S := invariantSectionQuotient f t he hf K
  have hb : U ≤ B := sectionRefinement_mono f t hf V L hk
  have hw : W ≤ U := invariantSubgroup_le_sectionRefinement f t hf V K (hk.trans hl)
  have hg : QuotientGroup.mk' W.toSubgroup (t j) ∈ S.proj.range :=
    ⟨QuotientGroup.mk' W.toSubgroup (t j), by rw [S.proj_mk, he _]⟩
  refine ⟨m, by omega, U, W, hb, hw, S, ⟨_, hg⟩, rfl, ?_,
    sectionRefinement_intersection f t hf V K, hc K (hk.trans hl'),
    sectionRefinement_card f t ht hf he V L K hl hk hn horder, ?_⟩
  · rw [sectionQuotient_range f t ht he S, Nat.card_zpowers]
    exact (sectionRefinement_order f t hf he K K le_rfl _).trans horder
  · dsimp only
    rw [map_pow t, map_pow]
    refine ⟨sectionRefinement_ker f t ht hf he V L K hl hk hn, ?_, ?_⟩
    · rw [← map_pow]
      apply sectionRefinement_center
      apply hl
      change (t j) ^ (p ^ n) ∈ L.toSubgroup
      rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.coe_mk', map_pow, ← hn]
      exact pow_orderOf_eq_one _
    · have hU : orderOf (QuotientGroup.mk' U.toSubgroup (t j)) = p ^ (n + m) :=
        (sectionRefinement_order f t hf he V K (hk.trans hl) _).trans horder
      rw [← pow_mul, ← pow_add, ← hU, pow_orderOf_eq_one]

end FoxDerivatives

end B0188
