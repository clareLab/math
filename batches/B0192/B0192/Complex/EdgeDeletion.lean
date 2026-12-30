module

public import B0192.Complex.Paths
public import B0192.CrossedProduct.HNNLetter

@[expose] public section

namespace B0192.PolygonalComplex

universe u

variable {X : PolygonalComplex.{u}} {x y : X.V} {S : Set X.D} {e : X.E}

def edgeSubgroup (X : PolygonalComplex.{u}) (S : Set X.D) (e : X.E) :=
  (complementarySubgroup e).map (X.projection S)

theorem word_mem_of_avoids (p : X.Path x y) (hp : e ∉ p.edges) :
    p.word ∈ complementarySubgroup e := by
  induction p with
  | nil => exact Subgroup.one_mem _
  | edge i => exact Subgroup.subset_closure ⟨i, fun he => hp (Eq.symm he), rfl⟩
  | reverse _ ih => exact Subgroup.inv_mem _ (ih hp)
  | append _ _ ih ik =>
    exact Subgroup.mul_mem _ (ih fun h => hp (.inl h)) (ik fun h => hp (.inr h))

theorem edge_mem (S : Set X.D) {i : X.E} (hi : i ≠ e) :
    X.projection S (FreeGroup.of i) ∈ X.edgeSubgroup S e :=
  ⟨_, Subgroup.subset_closure ⟨i, hi, rfl⟩, rfl⟩

theorem isHNN_of_avoids (h : ∀ a ∈ S, e ∉ (X.boundary a).edges) :
    IsHNN (X.edgeSubgroup S e).subtype (X.projection S (FreeGroup.of e))
      (fun _ _ => False) := by
  let q := X.projection S
  let A := X.edgeSubgroup S e
  let f : complementarySubgroup e →* A :=
    (q.comp (complementarySubgroup e).subtype).codRestrict A (fun x => ⟨_, x.2, rfl⟩)
  have he (z : complementarySubgroup e) : (f z).val = q z.val := rfl
  constructor
  · simp
  · intro P h1 hl ht hi g
    obtain ⟨w, rfl⟩ := X.projection_surjective S g
    change P (q w)
    induction w using (isHNN_freeGroup e).induction with
    | _h1 => rwa [map_one]
    | _hl g a ih => rw [map_mul]; exact hl _ (f a) ih
    | _ht g ih => rw [map_mul]; exact ht _ ih
    | _hi g ih => rw [map_mul, map_inv]; exact hi _ ih
  intro G _ p s _
  obtain ⟨u, hu, hs⟩ := (isHNN_freeGroup e).lift G (p.comp f) s (by simp)
  have hk (d) (hd : d ∈ S) : u (X.boundary d).word = 1 := by
    let a : complementarySubgroup e := ⟨_, word_mem_of_avoids (X.boundary d) (h d hd)⟩
    have ha : f a = 1 := Subtype.ext (projection_boundary hd)
    exact (hu a).trans ((congrArg p ha).trans (map_one _))
  obtain ⟨r, hr⟩ := projection_lift u hk
  refine ⟨r, ?_, (hr _).trans hs⟩
  rintro ⟨_, z, hz, rfl⟩
  exact (hr z).trans (hu ⟨z, hz⟩)

theorem exists_equiv_delete_disk (X : PolygonalComplex.{u}) (S : Set X.D) (d : X.D) :
    Nonempty ((X.Presentation S ⧸
      Subgroup.normalClosure {X.projection S (X.boundary d).word}) ≃*
        X.Presentation (insert d S)) := by
  let N := Subgroup.normalClosure {X.projection S (X.boundary d).word}
  let q := QuotientGroup.mk' N
  obtain ⟨r, hr⟩ := projection_factor (X := X) (Set.subset_insert d S)
  have hk : N ≤ r.ker := by
    apply Subgroup.normalClosure_le_normal
    rw [Set.singleton_subset_iff, SetLike.mem_coe, MonoidHom.mem_ker, hr]
    exact projection_boundary (Set.mem_insert _ _)
  let f := QuotientGroup.lift N r hk
  obtain ⟨b, hb⟩ := projection_lift (S := insert d S) (q.comp (X.projection S)) (by
    rintro a (rfl | ha)
    · exact (QuotientGroup.eq_one_iff _).mpr
        (Subgroup.subset_normalClosure (Set.mem_singleton _))
    rw [MonoidHom.comp_apply, projection_boundary ha, map_one])
  have hf (w) : f (q (X.projection S w)) = X.projection (insert d S) w := hr w
  refine ⟨MulEquiv.ofBijective f ⟨Function.LeftInverse.injective (g := b) ?_, ?_⟩⟩
  · intro a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨z, rfl⟩ := X.projection_surjective S y
    change b (f (q (X.projection S z))) = _
    rw [hf, hb]
    rfl
  intro a
  obtain ⟨w, rfl⟩ := X.projection_surjective (insert d S) a
  exact ⟨_, hf w⟩

end B0192.PolygonalComplex
