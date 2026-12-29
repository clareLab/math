module

public import B0188.ProP.PrimitiveRank
public import B0188.ProP.SectionIndex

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

theorem exists_deriv_refinement (J : Finset X) :
    ∃ L : OpenNormalSubgroup G, L ≤ V ∧ ∀ K : OpenNormalSubgroup G, K ≤ L →
      let W := invariantSubgroup f t hf K
      let U := sectionRefinement f t hf V K
      ∀ x ∈ J, ∀ a c : completedGroupAlgebra G R, quotientEvaluation R W a =
        quotientEvaluation R W c → quotientEvaluation R U (D.deriv x a) =
          quotientEvaluation R U (D.deriv x c) := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨V, le_rfl, by simp⟩
  | @insert x J _ ih =>
    obtain ⟨L, hl, hJ⟩ := ih
    obtain ⟨N, _, hn⟩ := exists_magnusCocycle_quotient ⊥ hp (IsProPGroup.subgroup f.ker hG) b
      (subgroupIntersection f.ker V) x rfl
    obtain ⟨M, hm⟩ := IsProPGroup.subgroup_basis f.ker hG N (N.isOpen.mem_nhds (one_mem N))
    refine ⟨L ⊓ M, inf_le_left.trans hl, ?_⟩
    intro K hk W U y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · let F := (quotientEvaluation R U).toLinearMap.comp (D.deriv y)
      have hd (g h : G) (e : QuotientGroup.mk' W.toSubgroup g = QuotientGroup.mk' W.toSubgroup h) :
          F (groupElement R g) = F (groupElement R h) := by
        have h₁ : QuotientGroup.mk' W.toSubgroup (t (f g)) =
            QuotientGroup.mk' W.toSubgroup (t (f h)) := by
          apply QuotientGroup.eq.mpr
          have hh := section_mem_invariantSubgroup f t hf he K (g := g⁻¹ * h)
            (QuotientGroup.eq.mp e)
          rwa [map_mul f, map_inv, map_mul, map_inv] at hh
        have h₂ : QuotientGroup.mk' U.toSubgroup (t (f g)) =
            QuotientGroup.mk' U.toSubgroup (t (f h)) :=
          congrArg (quotientHom (invariantSubgroup_le_sectionRefinement f t hf V K
            ((hk.trans inf_le_left).trans hl))) h₁
        have hs := splitKernel_congr f t hf he K e
        have hle : subgroupIntersection f.ker K ≤ N :=
          (subgroupIntersection_mono f.ker (hk.trans inf_le_right)).trans hm
        change quotientEvaluation R U (D.deriv y (groupElement R g)) =
          quotientEvaluation R U (D.deriv y (groupElement R h))
        rw [D.deriv_apply, D.deriv_apply, map_mul, map_mul, quotientEvaluation_groupElement,
          quotientEvaluation_groupElement, h₂, quotientEvaluation_kernelDerivative,
          quotientEvaluation_kernelDerivative]
        apply congrArg (fun z => single (QuotientGroup.mk' U.toSubgroup (t (f h))) (1 : R) * z)
        apply congrArg
        rw [sectionRefinement_intersection]
        exact hn _ _ (congrArg (quotientHom hle) hs)
      obtain ⟨P, hc, hP⟩ := exists_linearMap_at_quotient (R := R)
        (fun g => F (groupElement R g)) W hd
      have hPF : P = F := linearMap_ext_groupElement _ _ ⟨W, hc⟩ (D.continuous_deriv y U) hP
      intro a c e
      change F a = F c
      rw [← hPF]
      exact hc a c e
    · exact hJ K (hk.trans inf_le_left) y hy

end FoxDerivatives

end B0188
