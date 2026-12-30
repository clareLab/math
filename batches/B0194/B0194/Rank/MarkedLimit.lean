module

public import B0194.Rank.MarkedLowerBound
public import B0194.Rank.RankLimit

@[expose] public noncomputable section

namespace B0194

open Filter Topology
open scoped Classical

variable {F G I : Type*} [Group F] [Group G] {Q : I → Type*} [∀ i, Group (Q i)]
  {l : Filter I} {q : F →* G} {p : ∀ i, F →* Q i}

theorem mapDomainRingHom_surjective {k : Type*} [Ring k] (hq : Function.Surjective q) :
    Function.Surjective (MonoidAlgebra.mapDomainRingHom k q) := by
  intro x
  obtain ⟨y, hy⟩ := Finsupp.mapDomain_surjective hq x.coeff
  exact ⟨MonoidAlgebra.ofCoeff y, MonoidAlgebra.coeff_injective hy⟩

namespace MarkedConvergence

theorem map_zero (h : MarkedConvergence q p l) (x : MonoidAlgebra ℂ F)
    (hx : MonoidAlgebra.mapDomain q x = 0) :
    ∀ᶠ i in l, MonoidAlgebra.mapDomain (p i) x = 0 := by
  have he : ∀ᶠ i in l, ∀ g ∈ x.coeff.support,
      (MonoidAlgebra.mapDomain (p i) x).coeff (p i g) =
        (MonoidAlgebra.mapDomain q x).coeff (q g) :=
    (eventually_all_finset _).mpr fun g _ => h.coeff x g
  filter_upwards [he] with i hi
  apply MonoidAlgebra.coeff_injective
  ext y
  by_cases hy : y ∈ x.coeff.support.image (p i)
  · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hy
    rw [hi g hg, hx]
    rfl
  · exact Finsupp.mapDomain_of_notMem_image_support fun hmem => hy
      (Finset.mem_image.mpr hmem)

theorem map_eq (h : MarkedConvergence q p l) {x y : MonoidAlgebra ℂ F}
    (he : MonoidAlgebra.mapDomain q x = MonoidAlgebra.mapDomain q y) :
    ∀ᶠ i in l, MonoidAlgebra.mapDomain (p i) x = MonoidAlgebra.mapDomain (p i) y := by
  have hz : MonoidAlgebra.mapDomainRingHom ℂ q (x - y) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact he
  filter_upwards [h.map_zero _ hz] with i hi
  change MonoidAlgebra.mapDomainRingHom ℂ (p i) (x - y) = 0 at hi
  rw [map_sub, sub_eq_zero] at hi
  exact hi

theorem matrix_eq (h : MarkedConvergence q p l) {m n : ℕ} {A B : Mat (MonoidAlgebra ℂ F) m n}
    (he : A.map (MonoidAlgebra.mapDomain q) = B.map (MonoidAlgebra.mapDomain q)) :
    ∀ᶠ i in l, A.map (MonoidAlgebra.mapDomain (p i)) = B.map (MonoidAlgebra.mapDomain (p i)) := by
  have he' : ∀ᶠ i in l, ∀ j k, MonoidAlgebra.mapDomain (p i) (A j k) =
      MonoidAlgebra.mapDomain (p i) (B j k) := eventually_all.mpr fun j =>
    eventually_all.mpr fun k => h.map_eq (congrArg (fun M => M j k) he)
  exact he'.mono fun _ hi => Matrix.ext hi

theorem exists_rank {ω : Ultrafilter I} (h : MarkedConvergence q p (ω : Filter I))
    (hq : Function.Surjective q) :
    ∃ r : SylvesterRank (MonoidAlgebra ℂ G),
      (∀ m n (A : Mat (MonoidAlgebra ℂ G) m n), vnRank A ≤ r.rank A) ∧
      ∀ m n (A : Mat (MonoidAlgebra ℂ F) m n),
        Tendsto (fun i => vnRank (A.map (MonoidAlgebra.mapDomain (p i)))) ω
          (𝓝 (r.rank (A.map (MonoidAlgebra.mapDomain q)))) := by
  let s := fun i => (vnRankSylvester (Q i)).comap (MonoidAlgebra.mapDomainRingHom ℂ (p i))
  obtain ⟨t, ht⟩ := SylvesterRank.exists_limit ω s
  let φ := MonoidAlgebra.mapDomainRingHom ℂ q
  have hf : Function.Surjective φ := mapDomainRingHom_surjective hq
  have he (m n : ℕ) (A B : Mat (MonoidAlgebra ℂ F) m n) (hab : A.map φ = B.map φ) :
      t.rank A = t.rank B := by
    refine tendsto_nhds_unique ((ht m n A).congr' ?_) (ht m n B)
    filter_upwards [h.matrix_eq (A := A) (B := B) hab] with i hi
    exact congrArg vnRank hi
  obtain ⟨r, hr⟩ := SylvesterRank.exists_of_surjective φ hf t he
  refine ⟨r, ?_, ?_⟩
  · intro m n A
    obtain ⟨B, rfl⟩ := SylvesterRank.lift_matrix φ hf A
    rw [hr]
    by_contra! hlt
    obtain ⟨a, ha, hb⟩ := exists_between hlt
    obtain ⟨i, hi, hi'⟩ := ((h.rank_lower_bound hq B hb).and
      ((ht m n B).eventually (gt_mem_nhds ha))).exists
    exact (not_lt_of_ge hi.le) hi'
  · intro m n A
    change Tendsto _ _ (𝓝 (r.rank (A.map φ)))
    rw [hr]
    exact ht m n A

theorem tendsto_of_maximal (h : MarkedConvergence q p l) (hq : Function.Surjective q)
    (hm : IsMaximalRank (fun m n (A : Mat (MonoidAlgebra ℂ G) m n) => vnRank A))
    {m n : ℕ} (A : Mat (MonoidAlgebra ℂ F) m n) :
    Tendsto (fun i => vnRank (A.map (MonoidAlgebra.mapDomain (p i)))) l
      (𝓝 (vnRank (A.map (MonoidAlgebra.mapDomain q)))) := by
  rw [Filter.tendsto_iff_ultrafilter]
  intro ω hω
  have h' : MarkedConvergence q p (ω : Filter I) := fun g => (h g).filter_mono hω
  obtain ⟨r, hd, hr⟩ := h'.exists_rank hq
  have ht := hr m n A
  rw [hm r hd] at ht
  exact ht

end MarkedConvergence

end B0194
