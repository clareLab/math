module

public import B0194.Rank.RelativeIntegrality
public import B0194.Rank.RelativeCyclicRank
public import B0194.Rank.DominatingRank

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra SylvesterRank

universe u v w

variable {E : Type v} [DivisionRing E] {D : Type w} [DivisionRing D]
  {Q : Type*} [Group Q]

def RelativeDivisionRankComparison (E : Type v) [DivisionRing E] (D : Type w) [DivisionRing D]
    (Q : Type*) [Group Q] (o : Ordinal.{0}) : Prop :=
  ∀ (G : Type u) [Group G] (f : G →* Q) (φ : MonoidAlgebra E G →+* D),
    (∀ K : Subgroup G, ∀ χ : K →* Multiplicative ℤ, CyclicInvariant ((divisionRank D).comap φ) χ) →
    ∀ (U : Type (max u v + 1)) [Ring U] (ψ : MonoidAlgebra E G →+* U) (p : SylvesterRank U),
    (∀ n (A : Mat U n n), p.rank A = 0 → A = 0) →
    (∀ n (A : Mat U n n), p.rank A = n → IsUnit A) →
    (∀ m n (A : Mat (MonoidAlgebra E G) m n),
      (divisionRank D).rank (A.map φ) ≤ p.rank (A.map ψ)) →
    (∀ m n (A : Mat (MonoidAlgebra E f.ker) m n),
      p.rank ((A.map (mapDomain f.ker.subtype)).map ψ) =
        (divisionRank D).rank ((A.map (mapDomain f.ker.subtype)).map φ)) →
    ∀ a x, Weight.degree a = o → RationalSum (φ.prod ψ) a x → x ≠ 0 → IsUnit x

theorem LocallyIndicable.exists_support_character {G : Type*} [Group G]
    (hl : LocallyIndicable Q) (f : G →* Q) {S : Set G} (hs : S.Finite)
    (hn : ¬ Subgroup.closure S ≤ f.ker) :
    let H := Subgroup.closure S
    ∃ χ : H →* Multiplicative ℤ, (∀ t : H, f t = 1 → χ t = 1) ∧
      ∃ t ∈ H.subtype ⁻¹' S, χ t ≠ 1 := by
  let H := Subgroup.closure S
  obtain ⟨χ, hp, hk⟩ := hl.exists_relative_character f H
    ((Subgroup.fg_iff _).mpr ⟨S, rfl, hs⟩) hn
  refine ⟨χ, hk, ?_⟩
  by_contra! h
  have he : H ≤ χ.ker.map H.subtype := by
    unfold H
    rw [Subgroup.closure_le]
    intro t ht
    let u : H := ⟨t, Subgroup.subset_closure ht⟩
    exact ⟨u, h u ht, rfl⟩
  obtain ⟨t, ht⟩ := hp (Multiplicative.ofAdd 1)
  obtain ⟨u, hu, he'⟩ := he t.property
  have hh : χ t = 1 := (show u = t from Subtype.ext he') ▸ (show χ u = 1 from hu)
  rw [ht] at hh
  exact one_ne_zero (show (1 : ℤ) = 0 from congrArg Multiplicative.toAdd hh)

theorem isUnit_of_relative_domination {a : Weight}
    (hi : ∀ o < Weight.degree a, RelativeDivisionRankComparison.{u} E D Q o)
    {G : Type u} [Group G] (hl : LocallyIndicable Q) (f : G →* Q)
    (φ : MonoidAlgebra E G →+* D)
    (hc : ∀ K : Subgroup G, ∀ χ : K →* Multiplicative ℤ,
      CyclicInvariant ((divisionRank D).comap φ) χ)
    {U : Type (max u v + 1)} [Ring U] (ψ : MonoidAlgebra E G →+* U) (p : SylvesterRank U)
    (hz : ∀ n (A : Mat U n n), p.rank A = 0 → A = 0)
    (hu : ∀ n (A : Mat U n n), p.rank A = n → IsUnit A)
    (hle : ∀ m n (A : Mat (MonoidAlgebra E G) m n),
      (divisionRank D).rank (A.map φ) ≤ p.rank (A.map ψ))
    (hk : ∀ m n (A : Mat (MonoidAlgebra E f.ker) m n),
      p.rank ((A.map (mapDomain f.ker.subtype)).map ψ) =
        (divisionRank D).rank ((A.map (mapDomain f.ker.subtype)).map φ))
    {S : Set G} {x : D × U} (h : RationalExpression (φ.prod ψ) true 1 S a x)
    (hn : x ≠ 0) : IsUnit x := by
  by_cases hx : x.1 ≠ 0
  · exact h.isUnit_of_fst_ne_zero p hu hle hx
  push Not at hx
  have hn' : x.2 ≠ 0 := fun he => hn (Prod.ext hx he)
  let H := Subgroup.closure S
  let d := divisionRank D
  by_cases he : H ≤ f.ker
  · have hm := h.mem_subgroupDivisionClosure (K := f.ker)
      (fun _ ht => he (Subgroup.subset_closure ht)) f.ker.one_mem
    have hr (m n) (A : Mat (MonoidAlgebra E f.ker) m n) :
        ∃ z : ℤ, ((d.prodAverage p).comap (φ.prod ψ)).rank
          (A.map (mapDomain f.ker.subtype)) = z := by
      let B := A.map (mapDomain f.ker.subtype)
      refine ⟨rowRank (B.map φ), ?_⟩
      change ((divisionRank D).rank (B.map φ) + p.rank (B.map ψ)) / 2 = _
      have hB : p.rank (B.map ψ) = (divisionRank D).rank (B.map φ) := hk m n A
      rw [hB, SylvesterRank.rank_eq_rowRank, Int.cast_natCast]
      ring
    exact isUnit_of_subgroupDivisionClosure (φ := φ.prod ψ) (d.prodAverage p)
      (d.prodAverage_faithful p (divisionRank_faithful D) hz)
      (d.prodAverage_isUnit p (divisionRank_isUnit D) hu)
      (r := (d.prodAverage p).comap (φ.prod ψ)) (fun _ _ _ => rfl) hr hm hn
  obtain ⟨χ, hker, hχ⟩ := hl.exists_support_character f h.finite he
  let i := mapDomainRingHom E H.subtype
  let g := f.comp H.subtype
  obtain ⟨r, hr, hres, hrc⟩ := exists_relative_cyclicRank ψ p χ g.ker.subtype
    (fun t => hker _ t.property)
  obtain ⟨V, _, ρ, q, hq, hz', hu'⟩ := r.exists_realization
  have hle' (m n) (A : Mat (MonoidAlgebra E H) m n) :
      p.rank (A.map (ψ.comp i)) ≤ q.rank (A.map ρ) := (hr m n A).trans_eq (hq m n A).symm
  obtain ⟨y, hy, ey⟩ := h.transfer ρ p q hu' hle' Subgroup.subset_closure H.one_mem
  have hy' : y ≠ 0 := by
    intro hzero
    have hs := scalarRank_le_of_mem_graph p q hle' hy
    rw [hzero, scalarRank_zero] at hs
    have ha : p.scalarRank x.2 = 0 := le_antisymm hs (p.rank_nonneg _)
    exact hn' (congrArg (fun M => M 0 0) (hz 1 (Matrix.of fun _ _ => x.2) ha))
  have hd (m n) (A : Mat (MonoidAlgebra E H) m n) :
      d.rank (A.map (φ.comp i)) ≤ q.rank (A.map ρ) :=
    (hle m n (A.map i)).trans (hle' m n A)
  have hk' (m n) (A : Mat (MonoidAlgebra E g.ker) m n) :
      q.rank ((A.map (mapDomain g.ker.subtype)).map ρ) =
        d.rank ((A.map (mapDomain g.ker.subtype)).map (φ.comp i)) := by
    let j : g.ker →* f.ker :=
      (H.subtype.comp g.ker.subtype).codRestrict f.ker fun t => t.property
    have he : (A.map (mapDomain g.ker.subtype)).map i =
        (A.map (mapDomain j)).map (mapDomain f.ker.subtype) := by
      refine Matrix.ext fun a b => ?_
      simp only [Matrix.map_apply, i, mapDomainRingHom_apply]
      induction A a b using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => simp only [mapDomain_add, hx, hy]
      | single t c => simp only [mapDomain_single]; rfl
    rw [hq, hres]
    change p.rank (((A.map (mapDomain g.ker.subtype)).map i).map ψ) =
      d.rank (((A.map (mapDomain g.ker.subtype)).map i).map φ)
    rw [he]
    exact hk m n _
  have hc' := cyclicInvariant_restriction φ hc H
  have hw : CyclicInvariant (q.comap ρ) (χ.comp (⊤ : Subgroup H).subtype) := by
    intro C _ _ b T m n A l s e f
    rw [comap_rank, comap_rank, hq, hq]
    exact hrc ⊤ C b T m n A l s e f
  have hv := ey.isUnit_of_character (d.prodAverage q)
    (d.prodAverage_faithful q (divisionRank_faithful D) (fun n => hz' n n))
    (d.prodAverage_isUnit q (divisionRank_isUnit D) hu') χ
    ((hc' _ _).prodAverage hw)
    (fun b z hb => hi _ hb H g (φ.comp i) hc' V ρ q
      (fun n => hz' n n) hu' hd hk' b z rfl) hχ
    (fun he' => hy' (congrArg Prod.snd he'))
  exact ((hv.map (RingHom.fst D V)).ne_zero hx).elim

theorem relativeDivisionRankComparison (E : Type v) [DivisionRing E] (D : Type w)
    [DivisionRing D] (hl : LocallyIndicable Q) (o : Ordinal.{0}) :
    RelativeDivisionRankComparison.{u} E D Q o := by
  induction o using WellFoundedLT.induction with
  | ind o ih =>
    rintro G _ f φ hc U _ ψ p hz hu hle hk a x rfl ⟨g, S, he⟩ hx
    obtain ⟨T, ht⟩ := he.normalize
    have hv : IsUnit (homogeneousUnit (φ.prod ψ) (g⁻¹, 1)) := Group.isUnit _ |>.map _
    have hw := isUnit_of_relative_domination ih hl f φ hc ψ p hz hu hle hk ht
      (fun he => hx (hv.mul_left_eq_zero.mp he))
    have hj : IsUnit (homogeneousUnit (φ.prod ψ) (g, 1)) := Group.isUnit _ |>.map _
    have hm := hw.mul hj
    rwa [mul_assoc, ← map_mul, show (g⁻¹, (1 : Eˣ)) * (g, 1) = 1 by ext <;> simp,
      map_one, mul_one] at hm

end B0194
