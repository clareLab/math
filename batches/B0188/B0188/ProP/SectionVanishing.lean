module

public import B0188.ProP.ApproximateDerivative
public import B0188.ProP.CyclicAnnihilator
public import B0188.ProP.SectionEvaluation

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

theorem proj_eq_zero_of_sectionEvaluation [CharP R p]
    (ht : Continuous t) {W : OpenNormalSubgroup G} (h : W ≤ V) (S : SectionQuotient f t W)
    (g : S.proj.range) (hg : QuotientGroup.mk' W.toSubgroup (t (Multiplicative.ofAdd 1)) = g.val)
    {e n : ℕ} (hn : V.toSubgroup.index = p ^ n) (he' : e + p ^ n ≤ Nat.card S.proj.range)
    (x : completedGroupAlgebra G R)
    (hx : sectionEvaluation S R (x * (groupElement R (t (Multiplicative.ofAdd 1)) - 1) ^ e) = 0) :
    quotientEvaluation R V (D.proj x) = 0 := by
  let j := Multiplicative.ofAdd (1 : ℤ_[p])
  have hgen : ∀ a : S.proj.range, a ∈ Subgroup.zpowers g := by
    intro a
    have hm := (sectionQuotient_range f t ht he S).le a.property
    rw [hg] at hm
    obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.mp hm
    exact Subgroup.mem_zpowers_iff.mpr ⟨l, Subtype.ext (by rw [Subgroup.coe_zpow, hl])⟩
  have hc := (hG.isPGroup_quotient W).to_subgroup S.proj.range
  rw [map_mul, map_pow, map_sub, map_one (sectionEvaluation S R),
    sectionEvaluation_section S he _ g hg] at hx
  obtain ⟨y, hy⟩ := exists_mul_pow_of_cyclic hc g hgen he' _ hx
  let ψ := mapDomainAlgHom R R S.proj.range.subtype
  have hpow : quotientAlgebraMap R h (ψ (single g 1 - 1)) ^ (p ^ n) = 0 := by
    have heq : quotientHom h g.val = QuotientGroup.mk' V.toSubgroup (t j) := by
      rw [← hg]
      rfl
    have hz : quotientAlgebraMap R h (ψ (single g 1 - 1)) =
        single (QuotientGroup.mk' V.toSubgroup (t j)) 1 - 1 := by
      unfold ψ quotientAlgebraMap
      rw [map_sub, map_one, map_sub, map_one, mapDomainAlgHom_apply, mapDomainAlgHom_apply,
        mapDomain_single, mapDomain_single]
      exact congrArg (fun q => single q (1 : R) - 1) heq
    rw [hz]
    apply single_sub_pow_eq_zero
    rw [← hn, Subgroup.index_eq_card, pow_card_eq_one']
  rw [← quotientEvaluation_compatible R h, D.quotientEvaluation_proj S, hy,
    map_mul, map_pow, map_mul, map_pow, hpow, mul_zero]

set_option maxHeartbeats 800000 in
include hf in
theorem exists_polynomial_relation [CharP R p] (ht : Continuous t)
    {a c l : ℕ} (M : Mat (completedGroupAlgebra G R) a c)
    (L : (Fin l → R) →ₗ[R] Fin c → R) (J : Finset X)
    {r : ℝ} (hr : 0 ≤ r) (hl : r < l) (hu : ∀ U, integralRank M U ≤ r)
    (ha : ∀ η : ℝ, 0 < η → ∃ U, r - η ≤ integralRank M U)
    (ε : ℝ) (hε : 0 < ε) :
    let z := groupElement R (t (Multiplicative.ofAdd 1)) - 1
    ∃ (k : ℕ) (w : Fin (k + 1) → Fin l → R), w 0 ≠ 0 ∧
      let y := fun i => ∑ u, M i u * sectionPolynomial L z w u
      (∀ i, quotientEvaluation R V (D.proj (y i)) = 0) ∧
      ∀ x ∈ J, integralRank (adjoinColumn M (fun i => D.deriv x (y i))) V ≤ r + ε := by
  intro z
  obtain ⟨n, hn⟩ := hG.index V
  obtain ⟨k, w, hw, hder, W, hW, S, hfin, g, H, e, hg, heq, hle, d, hd, hpoly⟩ :=
    D.exists_approximate_derivative hf V ht M L J n hr hl hu ha ε hε
  refine ⟨k, w, hw, fun i => ?_, hder⟩
  apply D.proj_eq_zero_of_sectionEvaluation V ht hW S g hg (e := e) hn (by omega)
  let _ := Fintype.ofFinite S.proj.range
  have h := sectionEvaluation_eq_zero_of_modelMap S he M L _ g hg d hd i
  simp only [hpoly, ← mul_assoc, ← Finset.sum_mul] at h
  exact h

end FoxDerivatives

end B0188
