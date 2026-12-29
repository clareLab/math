module

public import B0188.ProP.SectionPolynomial

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MonoidAlgebra LinearMap Module

universe u v w z

variable {G : Type v} [Group G] [TopologicalSpace G] {Q : Type z} [Group Q]
  {f : G →* Q} {t : Q →* G} {he : Function.RightInverse t f}
  {R : Type u} [Field R] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [CompactSpace f.ker] {p : ℕ} [Fact p.Prime] {X : Type w}
  {hp : (p : R) ∈ (⊥ : Ideal R)} {hG : IsProPGroup p G} {b : FreeProPBasis p f.ker X}

namespace FoxDerivatives

variable (D : FoxDerivatives f t he hp hG b)

set_option maxHeartbeats 800000 in
theorem exists_primitive_relation [CharP R p] (V : OpenNormalSubgroup G) (J : Finset X) :
    ∃ n : ℕ, ∀ U : OpenNormalSubgroup G,
    subgroupIntersection f.ker U = subgroupIntersection f.ker V →
    ∀ (W : OpenNormalSubgroup G) (h : W ≤ U) (S : SectionQuotient f t W)
      [Fintype (GroupQuotient W)] [Fintype S.proj.range],
    (∀ x ∈ J, ∀ y z : completedGroupAlgebra G R, quotientEvaluation R W y =
      quotientEvaluation R W z → quotientEvaluation R U (D.deriv x y) =
        quotientEvaluation R U (D.deriv x z)) →
    ∀ {a c l : ℕ} (M : Mat (completedGroupAlgebra G R) a c)
      (L : (Fin l → R) →ₗ[R] Fin c → R) (j : Q) (g : S.proj.range),
    QuotientGroup.mk' W.toSubgroup (t j) = g.val →
    ∀ H : ℕ,
    let N := M.map (quotientEvaluation R W)
    let B := MonoidAlgebra R (GroupQuotient U)
    let Y := range (modelMap (leftRepresentation (quotientElement R h) R) N)
    let r := (regularMatrix N).rank
    let o := Fintype.card (GroupQuotient W)
    let q := Fintype.card S.proj.range
    r * q < o * (H * l) →
    let z := groupElement R (t j) - 1
    ∃ (e k : ℕ) (_ : k + 1 + e = H) (w : Fin (k + 1) → Fin l → R), w 0 ≠ 0 ∧
      (∃ d : Fin H → Fin l → R,
        modelMap (translationRepresentation R S.proj.rangeRestrict) N
          (sectionCoefficients L S.proj.range g H d) = 0 ∧
        ∀ i, sectionPolynomial L z d i = sectionPolynomial L z w i * z ^ e) ∧
      ∃ T : Submodule R ((Fin a → B) ⧸ Y), (o * (H * l) - r * q) * finrank R T ≤
        (r * finrank R B - o * finrank R Y) * (H * l) ∧
        ∀ s : ℕ, e ≤ p ^ n * s → ∀ x ∈ J, ∀ v : B,
          Y.mkQ (fun i => quotientEvaluation R U (D.deriv x
            (∑ r, M i r * sectionPolynomial L z w r)) *
              (quotientEvaluation R U (z ^ (p ^ n * s)) * v)) ∈ T := by
  obtain ⟨n, hn⟩ := D.exists_normalization V J
  refine ⟨n, ?_⟩
  intro U hu W h S _ _ hc a c l M L j g hj H N B Y r₀ o q hr z
  choose r hr' using S.exists_section
  let P := sectionCoefficients L S.proj.range g H
  have hf : finrank R (Fin H → Fin l → R) = H * l := by
    rw [finrank_pi_fintype, finrank_pi, Fintype.card_fin]
    simp
  rw [← hf] at hr
  obtain ⟨d, hd, hz, T, ht, hT⟩ := D.exists_derivative_relation h S M P r hr' J hc hr
  obtain ⟨e, k, hk, w, hw, heq⟩ := exists_sectionPolynomial_factor L z d hd
  rw [hf] at ht
  refine ⟨e, k, hk, w, hw, ⟨d, hz, heq⟩, T, ht, fun s hs => ?_⟩
  let y := fun i => ∑ u, M i u * ∑ q, P d u q • groupElement R (t (r q))
  let y' := fun i => ∑ u, M i u * sectionPolynomial L z w u
  have hy (i : Fin a) : quotientEvaluation R W (y i) =
      quotientEvaluation R W (y' i * z ^ e) := by
    unfold y y'
    rw [Finset.sum_mul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mul_assoc, ← heq, map_mul, map_mul (quotientEvaluation R W) (M i u)
      (sectionPolynomial L z d u)]
    exact congrArg (fun a => quotientEvaluation R W (M i u) * a)
      (quotientEvaluation_sectionPolynomial L S r hr' g j hj d u)
  exact hn U hu W hc j e s hs y y' hy {v | Y.mkQ v ∈ T} hT

end FoxDerivatives

end B0188
