module

public import B0176.Series.DegreewiseRank

@[expose] public section

noncomputable section

namespace B0176.Series

open Matrix

universe u v w

variable {B : Type u} [CommRing B] {X : Type w} {m r n : ℕ}

def includeMatrix (A : Mat (degreewiseFinite B X) m n) : Mat (Series B X) m n :=
  A.map (degreewiseFinite B X).subtype

theorem includeMatrix_injective :
    Function.Injective (includeMatrix (B := B) (X := X) (m := m) (n := n)) :=
  Matrix.map_injective Subtype.val_injective

theorem includeMatrix_mul (U : Mat (degreewiseFinite B X) m r)
    (V : Mat (degreewiseFinite B X) r n) :
    includeMatrix (U * V) = includeMatrix U * includeMatrix V := Matrix.map_mul

theorem includeMatrix_zero :
    includeMatrix (0 : Mat (degreewiseFinite B X) m n) = 0 := rfl

def ofDegreewiseFinite (A : Mat (Series B X) m n) (h : ∀ i j, A i j ∈ degreewiseFinite B X) :
    Mat (degreewiseFinite B X) m n :=
  Matrix.of fun i j => ⟨A i j, h i j⟩

theorem includeMatrix_ofDegreewiseFinite (A : Mat (Series B X) m n)
    (h : ∀ i j, A i j ∈ degreewiseFinite B X) :
    includeMatrix (ofDegreewiseFinite A h) = A := rfl

variable [IsDomain B] [IsPrincipalIdealRing B]

theorem innerRank_includeMatrix (A : Mat (degreewiseFinite B X) m n) :
    innerRank (includeMatrix A) = innerRank A := by
  refine le_antisymm (innerRank_map_le (degreewiseFinite B X).subtype A) ?_
  let K := FractionRing B
  let φ := algebraMap B K
  obtain ⟨l, U, V, hl, hA, hU⟩ := exists_degreewise_factorization (K := K) (includeMatrix A)
    (fun i j => (A i j).property)
  have he : (includeMatrix A).map (map φ) = U.map (map φ) * V.map (map φ) := by
    rw [hA]
    exact Matrix.map_mul (f := mapRingHom φ)
  have hl' : l ≤ innerRank (includeMatrix A) := by rwa [innerRank_map_eq] at hl
  have hr : l ≤ innerRank (U.map (map φ) * V.map (map φ)) := by
    rw [← he]
    exact hl
  obtain ⟨F, hF⟩ := detectsConstants_of_injective _ (injective_of_minimal _ _ hr)
  have hD : DetectsConstants U F := DetectsConstants.of_map φ (IsFractionRing.injective B K) hF
  have hV : ∀ i j, V i j ∈ degreewiseFinite B X := by
    intro i j
    refine hD.mem_degreewiseFinite hU (f := fun k => V k j) (fun p => ?_) i
    have h : (U *ᵥ fun k => V k j) p = includeMatrix A p j := by
      rw [hA]
      rfl
    rw [h]
    exact (A p j).property
  refine (innerRank_le_of_eq_mul (ofDegreewiseFinite U hU) (ofDegreewiseFinite V hV) ?_).trans hl'
  apply includeMatrix_injective
  rw [includeMatrix_mul, includeMatrix_ofDegreewiseFinite, includeMatrix_ofDegreewiseFinite, hA]

theorem isSylvesterDomain_degreewiseFinite : IsSylvesterDomain (degreewiseFinite B X) := by
  refine ⟨⟨0, 1, fun h => ?_⟩, fun {a b c} A D hAD => ?_⟩
  · have h1 := congrArg (fun f : degreewiseFinite B X => f.val.coeff []) h
    change (0 : Series B X).coeff [] = (1 : Series B X).coeff [] at h1
    simp [coeff_one] at h1
  · rw [← innerRank_includeMatrix, ← innerRank_includeMatrix D]
    apply isSylvesterDomain_principal.2
    rw [← includeMatrix_mul, hAD, includeMatrix_zero]

theorem innerRank_mapDegreewiseFinite {K : Type v} [Field K] [Algebra B K] [IsFractionRing B K]
    (A : Mat (degreewiseFinite B X) m n) :
    innerRank A = innerRank (A.map (mapDegreewiseFinite (algebraMap B K))) := by
  rw [← innerRank_includeMatrix, ← innerRank_includeMatrix (A.map _)]
  exact (innerRank_map_eq (K := K) (includeMatrix A)).symm

end B0176.Series
