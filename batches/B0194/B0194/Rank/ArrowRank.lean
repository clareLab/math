module

public import B0194.Rank.TriangularRank

@[expose] public noncomputable section

namespace B0194

open PP Matrix

universe u

variable {R S : Type u} [Ring R] [Ring S] {κ μ : Type} [Fintype κ] [Fintype μ]

namespace PP

theorem length_scalars (f : R →+* S) (p : SylvesterRank R) (q : SylvesterRank S)
    (h : ∀ m n (A : Mat R m n), q.rank (A.map f) = p.rank A)
    {P : Formula R κ} (hp : Definable P) :
    Definable (fun M x => P (scalars f M) x) ∧
      length q (fun M x => P (scalars f M) x) = length p P := by
  obtain ⟨ι, ν, _, _, A, B, rfl⟩ := hp
  have he : (fun M (x : Tuple M κ) => system A B (scalars f M) x) =
      system (A.map f) (B.map f) := rfl
  rw [he, length_system, length_system]
  refine ⟨definable_system _ _, ?_⟩
  have hl : fromCols (A.map f) (B.map f) = (fromCols A B).map f := by
    ext i (j | j) <;> rfl
  have hr {α β : Type} [Fintype α] [Fintype β] (C : Matrix α β R) :
      q.rankOf (C.map f) = p.rankOf C :=
    h _ _ (C.submatrix (Fintype.equivFin α).symm (Fintype.equivFin β).symm)
  rw [SylvesterRank.ppLength, SylvesterRank.ppLength, hl, hr, hr]

theorem rankOf_le_of_maps (p : SylvesterRank R) (A : Matrix μ κ R)
    {P : Formula R κ} {Q : Formula R μ} (hp : Definable P) (hq : Definable Q)
    (h : ∀ M x, P M x → Q M (act A x)) :
    p.rankOf A ≤ Fintype.card κ - length p P + length p Q := by
  have ht := admissible_linearRelation p A
  have hs := ht.pp.restrict hp
  obtain ⟨hi, hk, he⟩ := split_image p hs
  have hl := length_mono p hi hq (by
    rintro M y ⟨x, hx, hp'⟩
    exact (show act A x = y from hx) ▸ h M x hp')
  have hk' := length_mono p hk (definable_nullSpace p A) (fun _ _ h' => h'.1)
  rw [TriangularSystem.length_nullSpace] at hk'
  have hd : P ≤ domain (restrict (linearRelation A) P) := fun _ _ hx => ⟨_, rfl, hx⟩
  obtain ⟨hd', hv, he'⟩ := split_domain p hs
  linarith [length_mono p hp hd' hd, (length_bounds p hv).1]

end PP

end B0194
