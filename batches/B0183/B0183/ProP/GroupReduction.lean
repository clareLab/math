module

public import B0183.ProP.QuotientReduction

@[expose] public section

noncomputable section

namespace B0183

open MonoidAlgebra IsLocalRing

universe u v

variable {R : Type u} [CommRing R] [IsLocalRing R] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {s : R} (hs : ∀ a ∈ maximalIdeal R, s ∣ a)

include hs in
theorem mapCoefficients_surjective (hs' : s ∈ maximalIdeal R) (c : SeparatingChain G) :
    Function.Surjective (mapCoefficients G (residue R)) := by
  classical
  intro x
  let U := c.subgroup
  let M := fun n => {z : MonoidAlgebra R (GroupQuotient (U n)) //
    mapRingHom _ (residue R) z = x.val (U n)}
  have step (n : ℕ) (z : M n) : ∃ w : M (n + 1),
      quotientAlgebraMap R (c.decreasing (Nat.le_succ n)) w.val = z.val := by
    obtain ⟨w, hw, he⟩ := lift_compatible_residue hs hs' (c.decreasing (Nat.le_succ n))
      (x.val (U (n + 1))) z.val ((x.property _ _ _).trans z.property.symm)
    exact ⟨⟨w, hw⟩, he⟩
  choose next hn using step
  obtain ⟨z, hz⟩ := finite_residue_surjective _ (x.val (U 0))
  let y : ∀ n, M n := Nat.rec (motive := M) ⟨z, hz⟩ next
  have he : ∀ {i j : ℕ} (h : i ≤ j),
      quotientAlgebraMap R (c.decreasing h) (y j).val = (y i).val := by
    intro i j h
    induction j, h using Nat.le_induction with
    | base => exact quotientAlgebraMap_self _ _
    | succ j h ih =>
      have h1 : quotientAlgebraMap R (c.decreasing (Nat.le_succ j)) (y (j + 1)).val =
          (y j).val := hn j (y j)
      rw [← quotientAlgebraMap_comp (c.decreasing (Nat.le_succ j)) (c.decreasing h), h1, ih]
  choose n hle using c.cofinal
  let Y := fun V => quotientAlgebraMap R (hle V) (y (n V)).val
  have hy (V : OpenNormalSubgroup G) (m : ℕ) (hm : n V ≤ m) :
      Y V = quotientAlgebraMap R ((c.decreasing hm).trans (hle V)) (y m).val := by
    rw [← quotientAlgebraMap_comp (c.decreasing hm) (hle V), he hm]
  have hY (V W : OpenNormalSubgroup G) (h : V ≤ W) : quotientAlgebraMap R h (Y V) = Y W := by
    rw [hy V _ (le_max_left (n V) (n W)), hy W _ (le_max_right (n V) (n W)),
      quotientAlgebraMap_comp]
  refine ⟨⟨Y, hY⟩, Subtype.ext (funext fun V => ?_)⟩
  change mapRingHom _ (residue R) (quotientAlgebraMap R (hle V) (y (n V)).val) = x.val V
  rw [← quotientAlgebraMap_mapRingHom, (y (n V)).property, x.property]

end B0183
