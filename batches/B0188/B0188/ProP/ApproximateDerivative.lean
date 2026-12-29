module

public import B0188.ProP.PadicRelation
public import B0188.ProP.RankTruncation
public import B0188.ProP.MatrixUnits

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

omit [T2Space G] in
theorem integralRank_eq {a c : ℕ} (M : Mat (completedGroupAlgebra G R) a c)
    [Fintype (GroupQuotient V)] :
    integralRank M V = ((regularMatrix (M.map (quotientEvaluation R V))).rank : ℝ) /
      Nat.card (GroupQuotient V) := by
  rw [integralRank, normalizedRank, quotientRank_of_field, Subgroup.index_eq_card]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] in
theorem map_adjoinColumn {a c : ℕ} (M : Mat (completedGroupAlgebra G R) a c)
    (y : Fin a → completedGroupAlgebra G R) :
    (adjoinColumn M y).map (quotientEvaluation R V) =
      adjoinColumn (M.map (quotientEvaluation R V)) (fun i => quotientEvaluation R V (y i)) := by
  refine Matrix.ext fun i j => ?_
  cases j using Fin.cases <;> simp [adjoinColumn]

set_option maxHeartbeats 800000 in
include hf in
theorem exists_approximate_derivative [CharP R p] (ht : Continuous t)
    {a c l : ℕ} (M : Mat (completedGroupAlgebra G R) a c)
    (L : (Fin l → R) →ₗ[R] Fin c → R) (J : Finset X) (n₀ : ℕ)
    {r : ℝ} (hr : 0 ≤ r) (hl : r < l) (hu : ∀ U, integralRank M U ≤ r)
    (ha : ∀ η : ℝ, 0 < η → ∃ U, r - η ≤ integralRank M U)
    (ε : ℝ) (hε : 0 < ε) :
    let j := Multiplicative.ofAdd (1 : ℤ_[p])
    let z := groupElement R (t j) - 1
    ∃ (k : ℕ) (w : Fin (k + 1) → Fin l → R), w 0 ≠ 0 ∧
      (∀ x ∈ J, integralRank (adjoinColumn M (fun i => D.deriv x
        (∑ u, M i u * sectionPolynomial L z w u))) V ≤ r + ε) ∧
      ∃ (W : OpenNormalSubgroup G) (_ : W ≤ V) (S : SectionQuotient f t W)
        (_inst : Fintype (GroupQuotient W)) (g : S.proj.range) (H e : ℕ),
        QuotientGroup.mk' W.toSubgroup (t j) = g.val ∧ k + 1 + e = H ∧
        H + p ^ n₀ ≤ Nat.card S.proj.range ∧
        ∃ d : Fin H → Fin l → R,
          modelMap (translationRepresentation R S.proj.rangeRestrict)
            (M.map (quotientEvaluation R W)) (sectionCoefficients L S.proj.range g H d) = 0 ∧
          ∀ u, sectionPolynomial L z d u = sectionPolynomial L z w u * z ^ e := by
  classical
  intro j z
  obtain ⟨d, α, γ, hα, hγ, hd⟩ :=
    exists_rank_truncation (Fact.out : p.Prime).one_lt hl
  let C := (α / (α - r) + 1) / γ
  have ha' : 0 < α := hr.trans_lt hα
  have hc : 0 < C := by unfold C; have := sub_pos.mpr hα; positivity
  let η := ε / C
  have hη : 0 < η := div_pos hε hc
  obtain ⟨V', hv'⟩ := ha η hη
  obtain ⟨n, hn, B, hb, hB⟩ := D.exists_padic_relation hf (V ⊓ V') ht J n₀
  obtain ⟨m, hm, U, W, hU, hW, S, g, hg, hq, hcard, hM⟩ := hB d
  let _ := Fintype.ofFinite (GroupQuotient W)
  let _ := Fintype.ofFinite (GroupQuotient U)
  let _ := Fintype.ofFinite (GroupQuotient B)
  let _ := Fintype.ofFinite S.proj.range
  obtain ⟨s, i, hsi, hL, hi⟩ := hd n m hm
  have hp' := (Fact.out : p.Prime).pos
  have haw := hu W
  rw [integralRank_eq] at haw
  have hlt := truncated_rank_lt Nat.card_pos (pow_pos hp' _) hα haw hL
  obtain ⟨e, k, hk, w, hw, hlow, δ, hδ, ht'⟩ := hM M L s i hsi hlt
  refine ⟨k, w, hw, ?_, W, hW.trans (hU.trans (hb.trans inf_le_left)), S,
    inferInstance, g, _, e, hg, hk, ?_, hlow⟩
  · intro x hx
    have hanti : Antitone (integralRank M) := normalizedRank_antitone hG _
    have h₁ := hv'.trans (hanti (hb.trans inf_le_right))
    have h₂ := hanti hU
    have h₃ := hanti hW
    simp only [integralRank_eq] at h₁ h₂ h₃
    let y := fun i => D.deriv x (∑ u, M i u * sectionPolynomial L z w u)
    have hb' : integralRank (adjoinColumn M y) V ≤ integralRank (adjoinColumn M y) B :=
      normalizedRank_antitone hG _ (hb.trans inf_le_left)
    apply hb'.trans
    rw [integralRank_eq, map_adjoinColumn]
    rw [← hsi] at hcard hi
    have hbnd := normalized_cyclic_rank_le Nat.card_pos Nat.card_pos Nat.card_pos
      (pow_pos hp' _) ha'.le hα hγ hη.le hL hi hcard h₁ h₂ h₃ haw hδ (ht' x hx)
    have he : C * η = ε := mul_div_cancel₀ ε hc.ne'
    change _ ≤ r + C * η at hbnd
    rw [he] at hbnd
    exact hbnd
  · rw [hq, pow_add, ← hsi, Nat.mul_add, Nat.mul_add]
    have hle : p ^ n₀ ≤ p ^ n := Nat.pow_le_pow_right hp' hn
    rw [Nat.mul_one]
    omega

end FoxDerivatives

end B0188
