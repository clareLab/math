module

public import B0188.Statements.Auxiliary
public import B0188.ProP.MatrixUnits

@[expose] public section

open B0176 B0183

namespace B0188

open MonoidAlgebra

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a b : ℕ}

theorem TorsionFreeGroup.exists_openNormalSubgroup (ht : TorsionFreeGroup G)
    (ch : SeparatingChain G) (H : Subgroup G) (ho : IsOpen (H : Set G))
    (n : ℕ) (hn : 0 < n) :
    ∃ U : OpenNormalSubgroup G, U.toSubgroup ≤ H ∧ ∀ x : G, x ^ n ∈ U → x ∈ H := by
  let T := (fun x : G => x ^ n) '' (H : Set G)ᶜ
  have hc : IsClosed T := (ho.isClosed_compl.isCompact.image (continuous_id.pow n)).isClosed
  have hm : (1 : G) ∈ Tᶜ := by
    rintro ⟨x, hx, he⟩
    exact hx ((ht x n hn he).symm ▸ H.one_mem)
  obtain ⟨i, hi⟩ := ch.exists_subset _ ((ho.inter hc.isOpen_compl).mem_nhds ⟨H.one_mem, hm⟩)
  refine ⟨ch.subgroup i, fun _ hg => (hi hg).1, fun x hx => ?_⟩
  by_contra h
  exact (hi hx).2 ⟨x, h, rfl⟩

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [CharP k p] in
theorem exists_map_quotientEvaluation (U : OpenNormalSubgroup G)
    (Y : Mat (MonoidAlgebra k (GroupQuotient U)) b a) :
    ∃ X : Mat (completedGroupAlgebra G k) b a, X.map (quotientEvaluation k U) = Y := by
  have hs : Function.Surjective (quotientEvaluation k U) := by
    intro z
    let f := quotientEvaluation k U
    change z ∈ f.range
    rw [← sum_coeff_single z, Finsupp.sum]
    refine Subalgebra.sum_mem _ fun x _ => ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective U.toSubgroup x
    refine ⟨z.coeff (QuotientGroup.mk' U.toSubgroup g) • groupElement k g, ?_⟩
    change (quotientEvaluation k U) (_ • groupElement k g) = _
    rw [map_smul]
    change _ • single (QuotientGroup.mk' U.toSubgroup g) (1 : k) = _
    rw [smul_single, smul_eq_mul, mul_one]
  choose Z hz using fun i j => hs (Y i j)
  exact ⟨Matrix.of Z, Matrix.ext hz⟩

theorem exists_mul_one_of_quotient (hg : IsProPGroup p G)
    (A : Mat (completedGroupAlgebra G k) a b)
    (U : OpenNormalSubgroup G) (Y : Mat (MonoidAlgebra k (GroupQuotient U)) b a)
    (hy : A.map (quotientEvaluation k U) * Y = 1) :
    ∃ X : Mat (completedGroupAlgebra G k) b a, A * X = 1 := by
  obtain ⟨B, he⟩ := exists_map_quotientEvaluation U Y
  have h : (A * B).map (quotientEvaluation k U) = 1 := by rw [Matrix.map_mul, he, hy]
  let W : OpenNormalSubgroup G := ⟨⟨⊤, isOpen_univ⟩, inferInstanceAs (⊤ : Subgroup G).Normal⟩
  have hw (V : OpenNormalSubgroup G) : V ≤ W := fun _ _ => Subgroup.mem_top _
  have : Subsingleton (GroupQuotient W) := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective W.toSubgroup x
    obtain ⟨l, rfl⟩ := QuotientGroup.mk'_surjective W.toSubgroup y
    exact QuotientGroup.eq.mpr (Subgroup.mem_top _)
  let _ := Fintype.ofFinite (GroupQuotient W)
  have hm (V : OpenNormalSubgroup G) : ((A * B).map (quotientEvaluation k V)).map
      (mapDomainAlgHom k k (quotientHom (hw V))) = (A * B).map (quotientEvaluation k W) :=
    Matrix.ext fun i j => ((A * B) i j).property V W (hw V)
  have hu : IsUnit (A * B) := by
    apply isUnit_of_quotientEvaluation
    intro V
    let _ := Fintype.ofFinite (GroupQuotient V)
    apply isUnit_of_map_rightInverse (hg.isPGroup_quotient V) (quotientHom (hw V)) _ 1
    rw [Matrix.mul_one, hm, ← hm U, h, Matrix.map_one _ (map_zero _) (map_one _)]
  obtain ⟨e, he⟩ := hu
  exact ⟨B * e.inv, by rw [← Matrix.mul_assoc, ← he, Units.val_inv]⟩

end B0188
