module

public import B0176.Series.Restriction

@[expose] public section

noncomputable section

namespace B0176.Series

open Matrix

universe u w

variable {K : Type u} [Field K] {X : Type w} {a b r l : ℕ} {A : Mat (Series K X) a b}
  {J₀ : Finset X}

def projectedColumns (A : Mat (Series K X) a b) (r : ℕ) : Set (Fin a → Series K X) :=
  {y | ∀ J : Finset X, InFactor (A.map (restrict J)) r (fun i => restrict J (y i))}

theorem mem_projectedColumns (hr : ∀ J : Finset X, J₀ ⊆ J → innerRank (A.map (restrict J)) = r)
    (t : Fin b) : (fun i => A i t) ∈ projectedColumns A r := by
  classical
  intro J
  obtain ⟨P, hp⟩ := exists_leftFactor (hr (J₀ ∪ J) Finset.subset_union_left)
  have he : InFactor (A.map (restrict (J₀ ∪ J))) r (fun i => restrict (J₀ ∪ J) (A i t)) := by
    refine ⟨P, hp, ?_⟩
    obtain ⟨Q, hQ⟩ := hp
    exact ⟨fun j => Q j t, funext fun i => congrFun (congrFun hQ i) t⟩
  have hj : J ⊆ J₀ ∪ J := Finset.subset_union_right
  have h := he.pullback_map (inclusion hj)
  simpa only [map_restrict_inclusion, pullback_restrict] using h

theorem exists_projected_relation
    (hr : ∀ J : Finset X, J₀ ⊆ J → innerRank (A.map (restrict J)) = r)
    (Y : Mat (Series K X) a l) (hy : ∀ j, (fun i => Y i j) ∈ projectedColumns A r)
    (hl : r < l) :
    ∃ d ≠ (0 : Fin l → K), ∀ J : Finset X,
      FactorRelation (A.map (restrict J)) r (Y.map (restrict J)) d := by
  classical
  let S := {J : Finset X // J₀ ⊆ J}
  let E := fun J : S => factorRelations (hr J.val J.property) (Y.map (restrict J.val))
  have hm : ∀ J J' : S, J.val ⊆ J'.val → E J' ≤ E J := by
    intro J J' h d hd
    change FactorRelation (A.map (restrict J'.val)) r (Y.map (restrict J'.val)) d at hd
    have h' := hd.pullback_map (inclusion h)
    rw [map_restrict_inclusion, map_restrict_inclusion] at h'
    exact h'
  have hex : ∃ n, ∃ J : S, Module.finrank K (E J) = n :=
    ⟨_, ⟨J₀, Finset.Subset.refl _⟩, rfl⟩
  obtain ⟨J, hJ⟩ := Nat.find_spec hex
  obtain ⟨d, hd, he⟩ := exists_factorRelation (hr J.val J.property)
    (Y.map (restrict J.val)) (fun j => hy j J.val) hl
  refine ⟨d, hd, fun I => ?_⟩
  let J' : S := ⟨J.val ∪ I, J.property.trans Finset.subset_union_left⟩
  have hstab : E J' = E J := Submodule.eq_of_le_of_finrank_le
    (hm J J' Finset.subset_union_left) (by rw [hJ]; exact Nat.find_min' hex ⟨J', rfl⟩)
  have he' : FactorRelation (A.map (restrict J'.val)) r (Y.map (restrict J'.val)) d := by
    change d ∈ E J'
    rw [hstab]
    exact he
  have hi : I ⊆ J'.val := Finset.subset_union_right
  have hh := he'.pullback_map (inclusion hi)
  rwa [map_restrict_inclusion, map_restrict_inclusion] at hh

def rightQuotientSet (A : Mat (Series K X) a b) (r : ℕ) : Set (Fin a → Series K X) :=
  {y | coeffVec y [] = 0 ∧ ∀ x, (fun i => rightQuotient x (y i)) ∈ projectedColumns A r}

theorem rightQuotientSet_mul {y : Fin a → Series K X} (hy : y ∈ rightQuotientSet A r) (c : K) :
    (fun i => y i * C c) ∈ rightQuotientSet A r := by
  refine ⟨funext fun i => ?_, fun x J => ?_⟩
  · change (y i * C c).coeff [] = 0
    rw [coeff_mul_C, show (y i).coeff [] = 0 from congrFun hy.1 i, zero_mul]
  · obtain ⟨P, hp, f, hf⟩ := hy.2 x J
    refine ⟨P, hp, fun j => f j * C c, ?_⟩
    rw [mulVec_mul_C, ← hf]
    funext i
    ext w
    change (y i * C c).coeff (w.map Subtype.val ++ [x]) =
      (restrict J (rightQuotient x (y i)) * C c).coeff w
    rw [coeff_mul_C, coeff_mul_C]
    rfl

theorem exists_rightQuotient_relation
    (hr : ∀ J : Finset X, J₀ ⊆ J → innerRank (A.map (restrict J)) = r)
    (y : Fin l → Fin a → Series K X) (hy : ∀ j, y j ∈ projectedColumns A r) (hl : r < l) :
    ∃ d ≠ (0 : Fin l → K), (fun i => ∑ j, y j i * C (d j)) ∈ rightQuotientSet A r := by
  classical
  let Y : Mat (Series K X) a l := Matrix.of fun i j => y j i
  obtain ⟨d, hd, he⟩ := exists_projected_relation hr Y hy hl
  let z := Y *ᵥ fun j => C (d j)
  have heq : ∀ J : Finset X, (fun i => restrict J (z i)) =
      Y.map (restrict J) *ᵥ fun j => C (d j) := by
    intro J
    have h := pullback_mulVec (K := K) (Subtype.val : J → X) Y (fun j => C (d j))
    simp only [pullback_C] at h
    exact h
  refine ⟨d, hd, ?_, fun x J => ?_⟩
  · have h := (he J₀).constant_zero
    rw [← heq] at h
    exact h
  · let J' := insert x J
    let x' : J' := ⟨x, Finset.mem_insert_self _ _⟩
    have h := (he J').rightQuotient_mem x'
    rw [← heq] at h
    have hin : J ⊆ J' := Finset.subset_insert _ _
    have h' := h.pullback_map (inclusion hin)
    rw [map_restrict_inclusion] at h'
    have hc : (fun i => pullback (inclusion hin) (rightQuotient x' (restrict J' (z i)))) =
        fun i => restrict J (rightQuotient x (z i)) := by
      funext i
      ext w
      change (z i).coeff ((w.map (inclusion hin) ++ [x']).map Subtype.val) =
        (z i).coeff (w.map Subtype.val ++ [x])
      rw [List.map_append, List.map_map]
      rfl
    rw [hc] at h'
    exact h'

end B0176.Series
