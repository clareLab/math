module

public import B0194.Rank.DominatingRank
public import B0194.Rank.IndicableRank

@[expose] public noncomputable section

namespace B0194

open SylvesterRank

universe u v w

variable {G : Type u} [Group G] {E : Type v} [DivisionRing E] {D : Type w} [DivisionRing D]

theorem IsHughesFree.isMaximalRank {φ : MonoidAlgebra E G →+* D}
    (hf : IsHughesFree E G D φ) (hl : LocallyIndicable G) :
    IsMaximalRank (fun m n (A : Mat (MonoidAlgebra E G) m n) => (rowRank (A.map φ) : ℝ)) := by
  intro s hs m n A
  let d := divisionRank D
  have hc := cyclicInvariant_all φ d (divisionRank_faithful D) (divisionRank_isUnit D)
    (fun H hn hg => by
      obtain ⟨χ, hp⟩ := hl H hn hg
      exact ⟨χ, hp, hf.cyclicInvariant φ χ hg hp⟩)
  obtain ⟨U, _, ψ, p, hp, hz, hu⟩ := s.exists_realization
  have hle (i j) (B : Mat (MonoidAlgebra E G) i j) :
      d.rank (B.map φ) ≤ p.rank (B.map ψ) := by
    rw [d.rank_eq_rowRank, hp]
    exact hs i j B
  let r := d.prodAverage p
  let f := φ.prod ψ
  have hz' := d.prodAverage_faithful p (divisionRank_faithful D) (fun n => hz n n)
  have hu' := d.prodAverage_isUnit p (divisionRank_isUnit D) hu
  have hr : ∀ x : divisionClosure f.range, x ≠ 0 → IsUnit x := by
    intro x hx
    have hn : x.val ≠ 0 := fun h => hx (Subtype.ext h)
    obtain ⟨a, ha⟩ := exists_rationalSum_of_mem_divisionClosure f x.property hn
    have hi := divisionRankComparison E D _ G hl φ hc U ψ p
      (fun i => hz i i) hu hle a x.val rfl ha hn
    obtain ⟨y, hxy, hyx⟩ := isUnit_iff_exists.mp hi
    exact isUnit_iff_exists.mpr ⟨⟨y, inv_mem_divisionClosure _ x.property hxy hyx⟩,
      Subtype.ext hxy, Subtype.ext hyx⟩
  have he := (r.integral_iff_isUnit f.range
    (fun x hx => congrArg (fun M => M 0 0) (hz' 1 (Matrix.of fun _ _ => x) hx))
    (fun x hx => isUnit_of_scalar_matrix _ (hu' 1 _ (by rwa [Nat.cast_one])))).mpr hr
  have ha (i j) (B : Mat (MonoidAlgebra E G) i j) :
      ∃ z : ℤ, ((d.comap φ).rank B + s.rank B) / 2 = z := by
    rw [← hp]
    exact he i j (B.map f) fun a b => ⟨B a b, rfl⟩
  rw [← ((d.comap φ).eq_of_integral_average s ha A).1, comap_rank, d.rank_eq_rowRank]

theorem LocallyIndicable.isMaximalRank (hl : LocallyIndicable G) (k : Subfield ℂ) :
    IsMaximalRank (tauFun k G) := by
  obtain ⟨D, _, φ, hf, he⟩ := hl.exists_hughesFree_subfield k
  rw [show tauFun k G = fun m n (A : Mat (MonoidAlgebra k G) m n) =>
    (rowRank (A.map φ) : ℝ) from funext fun m => funext fun n => funext (he m n)]
  exact hf.isMaximalRank hl

theorem maximalRank_of_coamenable_indicable (H : Subgroup G) (hh : IsCoamenable H)
    (hl : LocallyIndicable H) (k : Subfield ℂ) : IsMaximalRank (tauFun k G) :=
  isMaximalRank_of_relativelyMaximal H k (relativelyMaximal_of_isCoamenable H hh k)
    (hl.isMaximalRank k)

theorem VirtuallyLocallyIndicable.isMaximalRank (hl : VirtuallyLocallyIndicable G)
    (k : Subfield ℂ) : IsMaximalRank (tauFun k G) := by
  obtain ⟨H, _, hh⟩ := hl
  exact maximalRank_of_coamenable_indicable H (isCoamenable_of_finiteIndex H) hh k

end B0194
