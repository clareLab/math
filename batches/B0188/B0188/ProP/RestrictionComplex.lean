module

public import B0188.ProP.CosetPresentation
public import B0188.ProP.FoxTransition
public import B0188.ProP.InjectiveGroupAlgebra
public import B0188.LinearAlgebra.InnerInverse
public import B0188.ProP.ResidualFreeExtension

@[expose] public section

open B0176 B0183

namespace B0188

open MonoidAlgebra

universe u v

def RestrictionComplex : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G], IsProPGroup p G →
    TopologicallyGeneratedByFiniteSet G → TorsionFreeGroup G →
    ∀ (H : Subgroup G) [CompactSpace H], IsOpen (H : Set G) → FreeByPadicIntegers p H →
    ∀ (e : Fin H.index ≃ G ⧸ H) (k : Type u) [Field k] [CharP k p]
      (U : OpenNormalSubgroup G), U.toSubgroup ≤ H → (∀ x : G, x ^ p ∈ U → x ∈ H) →
    ∀ {a c : ℕ} (T : Mat (completedGroupAlgebra G k) a c)
      (N : Mat (completedGroupAlgebra H k) (a * H.index) (c * H.index))
      (J : Mat (completedGroupAlgebra H k) (c * H.index) (a * H.index)),
      IsCosetRestriction H e T N → N * J * N = N →
      let S := MonoidAlgebra k (GroupQuotient U)
      ∃ (ι : Type (max u v)) (F : ι → AugmentedComplex.{max u v, max u v} S) (i : ι) (n : ℕ),
        (∀ l, ∃ (m : ι) (f : AugmentedComplex.Transition (F m) (F l)), f.Vanishes) ∧
        (∀ j, Module.Injective S ((F i).X (j + 1))) ∧ (∀ j ≥ n, ∀ x, (F i).d j x = 0) ∧
        Nonempty (LinearMap.range (T.map (quotientEvaluation k U)).vecMulLinear ≃ₗ[S] (F i).X 0)

theorem cosetBasis_of_restrictionComplex (hd : RestrictionComplex.{u, v}) :
    CosetBasis.{u, v} := by
  intro p _ G _ _ _ _ _ hg hf hx H _ ho hb e k _ _ ha a c A B hB P hq hi hm U hu hp
  obtain ⟨Q, hQ⟩ := hq
  let ch := (IsProPGroup.separatingChain_of_finite_generation hg hf).some
  let j := e.symm (QuotientGroup.mk (1 : G))
  obtain ⟨T, E, ht, he⟩ := exists_cosetMatrix_of_column H ho e ch j P
  obtain ⟨M, hM⟩ := exists_mul_of_greatest_cosetColumn H ho e ch A B T E j P Q
    ha hB ht he hQ rfl hm
  subst E
  obtain ⟨L, N, J, I, hn, hI, hz, hJ⟩ := exists_coset_presentation H ho e ch j P M hi ht he
  have hh : N * J * N = N := by
    rw [hJ, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hz, Matrix.mul_zero, sub_zero]
  obtain ⟨ι, F, i, n, hF, hin, hbd, ⟨l⟩⟩ := hd p G hg hf hx H ho hb e k U hu hp L N J hn hh
  obtain ⟨D, hD⟩ := AugmentedComplex.exists_innerInverse F hF i hin n hbd _ l
  let V := subgroupIntersection H U
  let φ := quotientEvaluation k V
  let _ := Fintype.ofFinite (GroupQuotient U)
  let _ := Fintype.ofFinite (GroupQuotient V)
  have heq : M.map φ * I.map φ = 1 := by
    rw [← Matrix.map_mul, hI, Matrix.map_one _ (map_zero φ) (map_one φ)]
  obtain ⟨m, Y, W, hle, hw, _⟩ := exists_cosetBasis_of_innerInverse _ _
    (cosetMap_bijective H U e hu) (hg.isPGroup_quotient U) (M.map φ) (I.map φ) heq
    (L.map (quotientEvaluation k U)) (J.map φ)
    (by rw [← hn U hu, ← Matrix.map_mul, hz, Matrix.map_zero _ (map_zero φ)])
    (by rw [← hn U hu, ← Matrix.map_mul, hJ, Matrix.map_sub _ (map_sub φ),
      Matrix.map_mul, Matrix.map_one _ (map_zero φ) (map_one φ)]) D hD
  obtain ⟨Z, hZ⟩ := exists_map_quotientEvaluation U Y
  obtain ⟨R, hr⟩ := exists_cosetRestriction H ho e Z ch
  refine ⟨m, T * Z, M * R, hle.le, ?_, W, ?_⟩
  · rw [← Matrix.mul_assoc]
    exact ht.mul H e hr
  · rw [Matrix.map_mul, hr U hu, hZ]
    exact hw

theorem virtualApproximation_of_restrictionComplex (h : RestrictionComplex.{u, v}) :
    Statements.VirtualApproximation.{u, v} :=
  virtualApproximation_of_cosetBasis residualFreeByPadicRank (cosetBasis_of_restrictionComplex h)

end B0188
