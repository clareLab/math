module

public import B0188.ProP.QuotientColumnRank
public import B0188.ProP.PrimitiveRelation

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MonoidAlgebra

universe u v w z

variable {G : Type v} [Group G] [TopologicalSpace G] {Q : Type z} [Group Q]
  {f : G →* Q} {t : Q →* G} {he : Function.RightInverse t f}
  {R : Type u} [Field R] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [CompactSpace f.ker] {p : ℕ} [Fact p.Prime] {X : Type w}
  {hp : (p : R) ∈ (⊥ : Ideal R)} {hG : IsProPGroup p G} {b : FreeProPBasis p f.ker X}

local notation "A" => completedGroupAlgebra G R

open LinearMap Module

namespace FoxDerivatives

variable (D : FoxDerivatives f t he hp hG b)

set_option maxHeartbeats 800000 in
theorem exists_primitive_rank_bound [CharP R p] (V : OpenNormalSubgroup G) (J : Finset X) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ U : OpenNormalSubgroup G,
    subgroupIntersection f.ker U = subgroupIntersection f.ker V →
    ∀ (W : OpenNormalSubgroup G) (_ : W ≤ U) (S : SectionQuotient f t W)
      [Fintype (GroupQuotient W)] [Fintype S.proj.range] [Fintype (GroupQuotient U)],
    (∀ x ∈ J, ∀ y z : A, quotientEvaluation R W y = quotientEvaluation R W z →
      quotientEvaluation R U (D.deriv x y) = quotientEvaluation R U (D.deriv x z)) →
    ∀ {a c l : ℕ} (M : Mat A a c)
      (L : (Fin l → R) →ₗ[R] Fin c → R) (j : Q) (g : S.proj.range),
    QuotientGroup.mk' W.toSubgroup (t j) = g.val →
    ∀ H : ℕ,
    let N := M.map (quotientEvaluation R W)
    let r := (regularMatrix N).rank
    let o := Fintype.card (GroupQuotient W)
    let q := Fintype.card S.proj.range
    let dU := (regularMatrix (M.map (quotientEvaluation R U))).rank
    r * q < o * (H * l) →
    let z := groupElement R (t j) - 1
    ∃ (e k : ℕ) (_ : k + 1 + e = H) (w : Fin (k + 1) → Fin l → R), w 0 ≠ 0 ∧
      (∃ d : Fin H → Fin l → R,
        modelMap (translationRepresentation R S.proj.rangeRestrict) N
          (sectionCoefficients L S.proj.range g H d) = 0 ∧
        ∀ i, sectionPolynomial L z d i = sectionPolynomial L z w i * z ^ e) ∧
      ∃ δ : ℕ, (o * (H * l) - r * q) * δ ≤
        (r * Fintype.card (GroupQuotient U) - o * dU) * (H * l) ∧
      ∀ (B : OpenNormalSubgroup G) [Fintype (GroupQuotient B)] (hb : U ≤ B)
        (s i m : ℕ), e ≤ p ^ n * s → s + i + 1 = p ^ m →
        Fintype.card (GroupQuotient U) = p ^ m * Fintype.card (GroupQuotient B) →
        let τ := QuotientGroup.mk' U.toSubgroup (t (j ^ (p ^ n)))
        (quotientHom hb).ker ≤ Subgroup.zpowers τ → τ ∈ Subgroup.center (GroupQuotient U) →
        τ ^ (p ^ m) = 1 →
        ∀ x ∈ J, let C := M.map (quotientEvaluation R B)
        let y := fun a' => D.deriv x (∑ u, M a' u * sectionPolynomial L z w u)
        (i + 1) * (regularMatrix (adjoinColumn C (fun u => quotientEvaluation R B (y u)))).rank +
          s * (regularMatrix C).rank ≤ δ + dU := by
  obtain ⟨n₀, hn⟩ := D.exists_primitive_relation V J
  refine ⟨n₀, ?_⟩
  intro n hn' U hu W h S _ _ _ hc a c l M L j g hj H N r o q dU hr z
  have hh := hn U hu W h S hc M L j g hj H hr
  dsimp only at hh
  rw [modelMap_quotientElement] at hh
  obtain ⟨e, k, hk, w, hw, hd, T, ht, hT⟩ := hh
  refine ⟨e, k, hk, w, hw, hd, finrank R T, ?_, ?_⟩
  · rw [finrank_matrixColumns, (MonoidAlgebra.coeffLinearEquiv R).finrank_eq,
      finrank_finsupp_self] at ht
    exact ht
  · intro B _ hb s i m hs hm hcard τ hker hcent hpow x hx C y
    obtain ⟨d, hd⟩ := pow_dvd_pow p hn'
    rw [hd, Nat.mul_assoc] at hs
    have ht' := hT (d * s) hs x hx
    rw [← Nat.mul_assoc, ← hd] at ht'
    exact rank_quotient_adjoinColumn hb j n s i m hm hcard M y hker hcent hpow T ht'

end FoxDerivatives

end B0188
