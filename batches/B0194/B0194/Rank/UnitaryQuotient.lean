module

public import B0194.Rank.AnalyticDivisionRank

@[expose] public noncomputable section

namespace B0194

open Filter Topology MonoidAlgebra

universe u

variable {G I : Type u} [Group G] {l : Filter I} [l.NeBot]
  (P : FiniteQuotientFamily G I) (h : P.Growing l)
  (ha : ∀ m n (A : Mat (MonoidAlgebra ℂ G) m n), (augRank A : ℝ) ≤ vnRank A)

theorem augRank_toComplex (k : Subfield ℂ) {m n : ℕ} (A : Mat (MonoidAlgebra k G) m n) :
    augRank (A.map (toComplexHom k G)) = augRank A := by
  have he (x : MonoidAlgebra k G) :
      augmentation (toComplexHom k G x) = k.subtype (augmentation x) := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero, augmentation_zero, augmentation_zero, map_zero]
    | add x y hx hy => rw [map_add, augmentation_add, augmentation_add, hx, hy, map_add]
    | single g a =>
      rw [toComplexHom, mapRingHom_single, augmentation_single, augmentation_single]
  have hh : (A.map (toComplexHom k G)).map augmentation =
      (A.map augmentation).map k.subtype := Matrix.ext fun i j => he (A i j)
  rw [augRank, hh, rank_map_subfield]
  rfl

include h ha in
theorem FiniteQuotientFamily.complex_dominatesModelLimits :
    DominatesModelLimits ℂ G (fun _ _ A => vnRank A) := by
  have ht (m n) (A : Mat (MonoidAlgebra ℂ G) m n) :
      Tendsto (fun i => regularRank (A.map (mapDomain (P.π i)))) l (𝓝 (vnRank A)) := by
    obtain ⟨B, rfl⟩ := SylvesterRank.lift_matrix _ (toComplexHom_surjective G) A
    have hh (a b) (M : Mat (MonoidAlgebra (⊤ : Subfield ℂ) G) a b) :
        (augRank M : ℝ) ≤ tau ⊤ M := by
      rw [← augRank_toComplex ⊤ M]
      exact ha _ _ _
    exact P.regularRank_tendsto_of_augmentation hh h B
  obtain ⟨D, _, φ, hf, he⟩ := P.exists_hughesFree_of_vnRank_limit h ht
  have hu := dominatesModelLimits_of_twisted_limit φ
    (fun m n A => (ha m n A).trans_eq (he m n A))
    (fun _ ω d σ hs => hf.tendsto_twistedModel φ (P.locallyIndicable h) ω d σ hs)
  intro J ω d σ hs m n A L hL
  exact (hu J ω d σ hs m n A L hL).trans_eq (he m n A).symm

include h ha in
theorem FiniteQuotientFamily.unitary_quotient_bound {Q : Type*} [Group Q] (q : G →* Q)
    (hq : Function.Surjective q) (hs : HasUnitaryRankApproximations Q)
    {m n : ℕ} (A : Mat (MonoidAlgebra ℂ G) m n) :
    vnRank (A.map (mapDomain q)) ≤ vnRank A :=
  hs.quotient_bound q hq (P.complex_dominatesModelLimits h ha) A

end B0194
