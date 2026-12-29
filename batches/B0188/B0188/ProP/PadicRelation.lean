module

public import B0188.ProP.PadicQuotients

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

set_option maxHeartbeats 800000 in
include hf in
theorem exists_padic_relation [CharP R p] (ht : Continuous t) (J : Finset X) (n₀ : ℕ) :
    let j := Multiplicative.ofAdd (1 : ℤ_[p])
    let z := groupElement R (t j) - 1
    ∃ n ≥ n₀, ∃ B : OpenNormalSubgroup G, B ≤ V ∧
    ∀ m₀ : ℕ, ∃ m ≥ m₀, ∃ (U W : OpenNormalSubgroup G) (_ : U ≤ B) (_ : W ≤ U)
      (S : SectionQuotient f t W) (g : S.proj.range),
      QuotientGroup.mk' W.toSubgroup (t j) = g.val ∧
      Nat.card S.proj.range = p ^ (n + m) ∧
      Nat.card (GroupQuotient U) = p ^ m * Nat.card (GroupQuotient B) ∧
      ∀ [Fintype (GroupQuotient W)] [Fintype (GroupQuotient U)] [Fintype (GroupQuotient B)]
        [Fintype S.proj.range] {a c l : ℕ} (M : Mat (completedGroupAlgebra G R) a c)
        (L : (Fin l → R) →ₗ[R] Fin c → R) (s i : ℕ), s + i + 1 = p ^ m →
      let N := M.map (quotientEvaluation R W)
      let C := M.map (quotientEvaluation R B)
      let r := (regularMatrix N).rank
      let o := Nat.card (GroupQuotient W)
      let q := p ^ (n + m)
      let dU := (regularMatrix (M.map (quotientEvaluation R U))).rank
      let H := p ^ n * s
      r * q < o * (H * l) →
      ∃ (e k : ℕ) (_ : k + 1 + e = H) (w : Fin (k + 1) → Fin l → R), w 0 ≠ 0 ∧
        (∃ d : Fin H → Fin l → R,
          modelMap (translationRepresentation R S.proj.rangeRestrict) N
            (sectionCoefficients L S.proj.range g H d) = 0 ∧
          ∀ u, sectionPolynomial L z d u = sectionPolynomial L z w u * z ^ e) ∧
        ∃ δ : ℕ, (o * (H * l) - r * q) * δ ≤
          (r * Nat.card (GroupQuotient U) - o * dU) * (H * l) ∧
        ∀ x ∈ J,
          let y := fun a' => D.deriv x (∑ u, M a' u * sectionPolynomial L z w u)
          (i + 1) * (regularMatrix (adjoinColumn C (fun u => quotientEvaluation R B (y u)))).rank +
            s * (regularMatrix C).rank ≤ δ + dU := by
  intro j z
  obtain ⟨n₁, hr⟩ := D.exists_primitive_rank_bound V J
  obtain ⟨n, hn, B, hb, hB⟩ := D.exists_padic_quotients hf V ht J (max n₀ n₁)
  refine ⟨n, (le_max_left _ _).trans hn, B, hb, fun m₀ => ?_⟩
  obtain ⟨m, hm, U, W, hU, hW, S, g, hg, hq, hu, hc, hcard, hk, hz, hpw⟩ := hB m₀
  refine ⟨m, hm, U, W, hU, hW, S, g, hg, hq, hcard, ?_⟩
  intro _ _ _ _ a c l M L s i hsi N C r o q dU H h
  rw [Nat.card_eq_fintype_card] at hq
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
  have hh : r * Fintype.card S.proj.range < Fintype.card (GroupQuotient W) * (H * l) := by
    rw [hq, ← Nat.card_eq_fintype_card]
    exact h
  obtain ⟨e, k, hk', w, hw, hd, δ, hδ, ht'⟩ :=
    hr n ((le_max_right _ _).trans hn) U hu W hW S hc M L j g hg H hh
  refine ⟨e, k, hk', w, hw, hd, δ, ?_, ?_⟩
  · rw [hq, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hδ
    exact hδ
  · have hs : e ≤ p ^ n * s := by change e ≤ H; omega
    exact ht' B hU s i m hs hsi hcard hk.le hz hpw

end FoxDerivatives

end B0188
