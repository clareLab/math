module

public import B0194.Rank.CyclicModel
public import B0194.Rank.CyclicComparison
public import B0194.Rank.RankAverage
public import B0194.Rank.ModelCriterion
public import B0194.Rank.DivisionEquivalence

@[expose] public noncomputable section

namespace B0194

open Filter Topology

universe u

variable {G E : Type*} [Group G] [DivisionRing E]
  {r s : SylvesterRank (MonoidAlgebra E G)}
  {H : Subgroup G} {χ : H →* Multiplicative ℤ}

theorem CyclicInvariant.average (hr : CyclicInvariant r χ) (hs : CyclicInvariant s χ) :
    CyclicInvariant (r.average s) χ := by
  intro C _ _ b T m n A l t e f
  simp only [SylvesterRank.average, hr C b T m n A l t e f, hs C b T m n A l t e f]
  ring

theorem exists_nonintegral_cyclic_average
    (hr : ∀ K : Subgroup G, K.FG → ∀ ψ : K →* Multiplicative ℤ, Function.Surjective ψ →
      CyclicInvariant r ψ)
    (hs : ∀ K : Subgroup G, K.FG → ∀ ψ : K →* Multiplicative ℤ, Function.Surjective ψ →
      CyclicInvariant s ψ)
    (hd : ¬ ∀ m n (A : Mat (MonoidAlgebra E G) m n), r.rank A = s.rank A) :
    (∀ K : Subgroup G, K.FG → ∀ ψ : K →* Multiplicative ℤ, Function.Surjective ψ →
      CyclicInvariant (r.average s) ψ) ∧
    ∃ (m n : ℕ) (A : Mat (MonoidAlgebra E G) m n), ∀ z : ℤ, (r.average s).rank A ≠ z := by
  refine ⟨fun K hk ψ hp => (hr K hk ψ hp).average (hs K hk ψ hp), ?_⟩
  by_contra! h
  exact hd fun _ _ A => (r.eq_of_integral_average s h A).1

theorem exists_nonintegral_of_not_matrixModels (hn : ¬ Statements.MatrixModels.{u}) :
    ∃ (k G : Type u) (_ : Field k) (_ : Group G), LocallyIndicable G ∧
      ∃ s : SylvesterRank (MonoidAlgebra k G),
        (∀ K : Subgroup G, K.FG → ∀ ψ : K →* Multiplicative ℤ, Function.Surjective ψ →
          CyclicInvariant s ψ) ∧
        ∃ (m n : ℕ) (A : Mat (MonoidAlgebra k G) m n), ∀ z : ℤ, s.rank A ≠ z := by
  by_contra hx
  apply hn
  intro k L D _ _ _ φ hl hf
  suffices ht : ∀ (I : Type u) (ω : Ultrafilter I) (d : I → ℕ)
      (σ : ∀ i, L → Mat k (d i) (d i)), IsMatrixModel ω d σ →
      (∀ i g, IsUnit (σ i g)) → ∀ m n (A : Mat (MonoidAlgebra k L) m n),
        Tendsto (fun i => (rowRank (twistedModel φ (σ i) A) : ℝ) / d i) ω
          (𝓝 (rowRank (A.map φ) : ℝ)) from ⟨ht, augmentation_iff_of_invertible φ ht⟩
  intro I ω d σ hs _ m n A
  obtain ⟨q, hq, hc⟩ := hf.exists_cyclic_model_limit φ ω d σ hs
  let p := (divisionRank D).comap φ
  have he : ∀ i j (X : Mat (MonoidAlgebra k L) i j), q.rank X = p.rank X := by
    by_contra hd
    exact hx ⟨k, L, inferInstance, inferInstance, hl, q.average p,
      exists_nonintegral_cyclic_average hc (fun _ hg ψ hp => hf.cyclicInvariant φ ψ hg hp) hd⟩
  have hh := hq m n A
  rw [he, show p.rank A = rowRank (A.map φ) from (divisionRank D).rank_eq_rowRank _] at hh
  exact hh

end B0194
