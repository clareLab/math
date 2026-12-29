module

public import B0176.Series.InvariantSubspace
public import B0176.Series.PrincipalSeries
public import Mathlib.FieldTheory.Galois.Infinite

@[expose] public section

noncomputable section

namespace B0176.Series

open Matrix

universe u v w

variable {k : Type u} [Field k] {K : Type v} [Field K] {X : Type w} {a b : ℕ}

theorem innerRank_of_fixedField {φ : k →+* K} (hφ : FixedField φ) (A : Mat (Series k X) a b) :
    innerRank A = innerRank (A.map (map φ)) := by
  refine le_antisymm ?_ (innerRank_map_le (mapRingHom φ) A)
  let B := A.map (map φ)
  let r := innerRank B
  let M : Set (Fin a → Series k X) := {y | InFactor B r (fun i => map φ (y i))}
  let T : Set (Fin a → Series k X) :=
    {y | coeffVec y [] = 0 ∧ ∀ x, (fun i => rightQuotient x (y i)) ∈ M}
  have hmul : ∀ {y}, y ∈ T → ∀ c : k, (fun i => y i * C c) ∈ T := by
    intro y hy c
    refine ⟨funext fun i => ?_, fun x => ?_⟩
    · change (y i * C c).coeff [] = 0
      rw [coeff_mul_C, show (y i).coeff [] = 0 from congrFun hy.1 i, zero_mul]
    · obtain ⟨P, hp, f, hf⟩ := hy.2 x
      refine ⟨P, hp, fun j => f j * C (φ c), ?_⟩
      rw [mulVec_mul_C, ← hf]
      funext i
      ext w
      simp only [coeff_map, coeff_rightQuotient, coeff_mul_C, map_mul]
  have hrel : ∀ {l : ℕ} (u : Fin l → Fin a → Series k X), (∀ j, u j ∈ M) → r < l →
      ∃ c ≠ (0 : Fin l → k), (fun i => ∑ j, u j i * C (c j)) ∈ T := by
    intro l u hu hl
    let Y : Mat (Series k X) a l := Matrix.of fun i j => u j i
    obtain ⟨d, hd, he⟩ := exists_descended_relation φ hφ (A := A) (Y := Y) rfl hu hl
    let z := Y *ᵥ fun j => C (d j)
    have hz : (fun i => map φ (z i)) = Y.map (map φ) *ᵥ fun j => C ((φ ∘ d) j) := by
      unfold z
      rw [map_mulVec]
      simp only [map_C, Function.comp_apply]
    refine ⟨d, hd, ?_, fun x => ?_⟩
    · have h0 := he.constant_zero
      rw [← hz] at h0
      funext i
      apply φ.injective
      exact (congrFun h0 i).trans (map_zero φ).symm
    · have hx := he.rightQuotient_mem x
      rw [← hz] at hx
      exact hx
  obtain ⟨l, U, hl, hgen⟩ := exists_generators_of_relations (M := M) (T := T)
    hmul (fun h => h) hrel
  obtain ⟨P, hp⟩ := exists_leftFactor (A := B) rfl
  have hh : ∀ t, (fun i => A i t) ∈ M := by
    intro t
    refine ⟨P, hp, ?_⟩
    obtain ⟨Q, hQ⟩ := hp
    exact ⟨fun j => Q j t, funext fun i => congrFun (congrFun hQ i) t⟩
  choose f hf using fun t => hgen _ (hh t)
  exact (innerRank_le_of_eq_mul U (Matrix.of fun j t => f t j)
    (Matrix.ext fun i t => congrFun (hf t) i)).trans hl

theorem innerRank_galois [Algebra k K] [IsGalois k K] (A : Mat (Series k X) a b) :
    innerRank A = innerRank (A.map (map (algebraMap k K))) := by
  apply innerRank_of_fixedField
  intro x hx
  refine (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr fun σ => ?_
  exact hx σ.toRingEquiv.toRingHom σ.commutes

theorem innerRank_degreewise_galois [Algebra k K] [IsGalois k K]
    (A : Mat (degreewiseFinite k X) a b) :
    innerRank A = innerRank (A.map (mapDegreewiseFinite (algebraMap k K))) := by
  rw [← innerRank_includeMatrix A, ← innerRank_includeMatrix (A.map _)]
  exact innerRank_galois (K := K) (includeMatrix A)

end B0176.Series
