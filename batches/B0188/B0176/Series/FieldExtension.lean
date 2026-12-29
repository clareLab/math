module

public import B0176.Series.DegreewiseDimension
public import B0176.Series.Ultraproduct

@[expose] public section

noncomputable section

namespace B0176

open Filter

universe u v w

def FieldExtensionRank : Prop :=
  ∀ (k : Type u) [Field k] (K : Type v) [Field K] (f : k →+* K) (X : Type w)
    {a b : ℕ} (A : Mat (Series k X) a b), innerRank A ≤ innerRank (A.map (Series.map f))

namespace Series

variable {B : Type u} [CommRing B] [IsDomain B] [IsPrincipalIdealRing B] {K : Type v} [Field K]
  [Algebra B K] [IsFractionRing B K] {X : Type w}

open scoped Classical in
theorem degreewiseProperties_of (h : FiniteSubalphabetRank K X) :
    PrincipalSeriesProperties K (degreewiseFinite B X) Subtype.val
      ((if IsField B then 0 else 1) + (if Nonempty X then 1 else 0)) := by
  refine ⟨isSylvesterDomain_degreewiseFinite, hasFreeRightKernels_degreewiseFinite,
    hasFreeRightKernels_degreewiseFinite_op, hasWeakGlobalDimension_degreewiseFinite B X,
    fun A => ?_⟩
  rw [← innerRank_includeMatrix A]
  exact innerRankByFiniteSubalphabets_of (includeMatrix A) h

theorem finiteSubalphabetRank_of_finite_alphabet [Finite X] : FiniteSubalphabetRank K X := by
  classical
  intro a b A
  let _ := Fintype.ofFinite X
  let J := (Finset.univ : Finset X)
  have hi : Function.Injective (restrictRingHom J : Series K X →+* Series K J) := by
    intro f g h
    ext w
    let t : List J := w.map fun x => ⟨x, Finset.mem_univ _⟩
    have he : t.map Subtype.val = w := by
      unfold t
      rw [List.map_map]
      exact List.map_id _
    have h1 := congrArg (fun s : Series K J => s.coeff t) h
    change f.coeff (t.map Subtype.val) = g.coeff (t.map Subtype.val) at h1
    rwa [he] at h1
  let e := RingEquiv.ofBijective (restrictRingHom J) ⟨hi, restrict_surjective J⟩
  exact ⟨J, innerRank_map_eq_of_leftInverse (restrictRingHom J) e.symm.toRingHom
    (fun s => e.symm_apply_apply s) A⟩

end Series

theorem seriesBaseChange_of (h : FieldExtensionRank.{u, v, w}) :
    Statements.SeriesBaseChange.{u, v, w} := by
  intro k _ K _ f X a b
  have he : ∀ A : Mat (Series k X) a b, innerRank A = innerRank (A.map (Series.map f)) :=
    fun A => le_antisymm (h k K f X A) (innerRank_map_le (Series.mapRingHom f) A)
  refine ⟨he, fun A => ?_⟩
  rw [← Series.innerRank_includeMatrix A, ← Series.innerRank_includeMatrix (A.map _)]
  exact he _

theorem principalSeries_of (h : ∀ (K : Type v) [Field K] (X : Type w),
    FiniteSubalphabetRank K X) : Statements.PrincipalSeries.{u, v, w} := by
  intro B _ _ _ K _ _ _ X _
  exact ⟨Series.principalSeriesProperties_of (h K X), Series.degreewiseProperties_of (h K X),
    fun A => Series.innerRank_mapDegreewiseFinite A⟩

theorem principalSeries_of_fieldExtensionRank (h : FieldExtensionRank.{v, max v w, w}) :
    Statements.PrincipalSeries.{u, v, w} :=
  principalSeries_of fun _ _ _ => Series.finiteSubalphabetRank_of_baseChange (seriesBaseChange_of h)

end B0176
