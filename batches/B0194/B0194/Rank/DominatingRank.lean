module

public import B0194.Rank.CharacterDescent
public import B0194.Rank.CyclicDomination
public import B0194.Rank.RankRealization

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra SylvesterRank

universe u v w

variable {E : Type v} [DivisionRing E] {D : Type w} [DivisionRing D]

def DivisionRankComparison (E : Type v) [DivisionRing E] (D : Type w) [DivisionRing D]
    (o : Ordinal.{0}) : Prop :=
  ∀ (G : Type u) [Group G] (_ : LocallyIndicable G)
    (φ : MonoidAlgebra E G →+* D),
    (∀ K : Subgroup G, ∀ χ : K →* Multiplicative ℤ, CyclicInvariant ((divisionRank D).comap φ) χ) →
    ∀ (U : Type (max u v + 1)) [Ring U] (ψ : MonoidAlgebra E G →+* U) (p : SylvesterRank U),
    (∀ n (A : Mat U n n), p.rank A = 0 → A = 0) →
    (∀ n (A : Mat U n n), p.rank A = n → IsUnit A) →
    (∀ m n (A : Mat (MonoidAlgebra E G) m n),
      (divisionRank D).rank (A.map φ) ≤ p.rank (A.map ψ)) →
    ∀ a x, Weight.degree a = o → RationalSum (φ.prod ψ) a x → x ≠ 0 → IsUnit x

theorem CyclicInvariant.prodAverage {G : Type u} [Group G]
    {U V : Type*} [Ring U] [Ring V] {p : SylvesterRank U} {q : SylvesterRank V}
    {φ : MonoidAlgebra E G →+* U} {ψ : MonoidAlgebra E G →+* V}
    {H : Subgroup G} {χ : H →* Multiplicative ℤ}
    (h : CyclicInvariant (p.comap φ) χ) (h' : CyclicInvariant (q.comap ψ) χ) :
    CyclicInvariant ((p.prodAverage q).comap (φ.prod ψ)) χ := by
  intro C _ _ b T m n A l s e f
  exact h.average h' C b T m n A l s e f

theorem DivisionRankComparison.isUnit {a : Weight}
    (hi : ∀ o < Weight.degree a, DivisionRankComparison.{u} E D o)
    {G : Type u} [Group G] (hl : LocallyIndicable G) (φ : MonoidAlgebra E G →+* D)
    (hc : ∀ K : Subgroup G, ∀ χ : K →* Multiplicative ℤ,
      CyclicInvariant ((divisionRank D).comap φ) χ)
    {U : Type (max u v + 1)} [Ring U] (ψ : MonoidAlgebra E G →+* U) (p : SylvesterRank U)
    (hz : ∀ n (A : Mat U n n), p.rank A = 0 → A = 0)
    (hu : ∀ n (A : Mat U n n), p.rank A = n → IsUnit A)
    (hle : ∀ m n (A : Mat (MonoidAlgebra E G) m n),
      (divisionRank D).rank (A.map φ) ≤ p.rank (A.map ψ))
    (χ : G →* Multiplicative ℤ)
    (hw : CyclicInvariant (p.comap ψ) (χ.comp (⊤ : Subgroup G).subtype))
    {S : Set G} {x : D × U} (h : RationalExpression (φ.prod ψ) true 1 S a x)
    (hs : ∃ t ∈ S, χ t ≠ 1) (hn : x ≠ 0) : IsUnit x := by
  let d := divisionRank D
  exact h.isUnit_of_character (d.prodAverage p)
    (d.prodAverage_faithful p (divisionRank_faithful D) hz)
    (d.prodAverage_isUnit p (divisionRank_isUnit D) hu) χ
    ((hc _ _).prodAverage hw)
    (fun b z hb => hi _ hb G hl φ hc U ψ p hz hu hle b z rfl) hs hn

theorem isUnit_of_dominating_rank {a : Weight}
    (hi : ∀ o < Weight.degree a, DivisionRankComparison.{u} E D o)
    {G : Type u} [Group G] (hl : LocallyIndicable G) (φ : MonoidAlgebra E G →+* D)
    (hc : ∀ K : Subgroup G, ∀ χ : K →* Multiplicative ℤ,
      CyclicInvariant ((divisionRank D).comap φ) χ)
    {U : Type (max u v + 1)} [Ring U] (ψ : MonoidAlgebra E G →+* U) (p : SylvesterRank U)
    (hz : ∀ n (A : Mat U n n), p.rank A = 0 → A = 0)
    (hu : ∀ n (A : Mat U n n), p.rank A = n → IsUnit A)
    (hle : ∀ m n (A : Mat (MonoidAlgebra E G) m n),
      (divisionRank D).rank (A.map φ) ≤ p.rank (A.map ψ))
    {S : Set G} {x : D × U} (h : RationalExpression (φ.prod ψ) true 1 S a x)
    (hn : x ≠ 0) : IsUnit x := by
  by_cases hx : x.1 ≠ 0
  · exact h.isUnit_of_fst_ne_zero p hu hle hx
  push Not at hx
  have hn' : x.2 ≠ 0 := fun he => hn (Prod.ext hx he)
  let H := Subgroup.closure S
  by_cases he : H = ⊥
  · have hs : S ⊆ (⊥ : Subgroup G) := fun _ ht => he.le (Subgroup.subset_closure ht)
    obtain ⟨t, ht⟩ := h.scalar hs rfl
    have ht' : t ≠ 0 := by
      intro hzero
      apply hn
      simp [ht, hzero]
    exact ht.symm ▸ (isUnit_iff_exists.mpr ⟨single (1 : G) t⁻¹,
      by rw [single_mul_single, mul_inv_cancel₀ ht', one_mul, ← MonoidAlgebra.one_def],
      by rw [single_mul_single, inv_mul_cancel₀ ht', one_mul, ← MonoidAlgebra.one_def]⟩).map
        (φ.prod ψ)
  obtain ⟨χ, hχ⟩ := exists_character_ne_one hl h.finite he
  let i := mapDomainRingHom E H.subtype
  obtain ⟨r, hr, hrc⟩ := exists_dominating_cyclicRank ψ p χ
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
      (divisionRank D).rank (A.map (φ.comp i)) ≤ q.rank (A.map ρ) :=
    (hle m n (A.map i)).trans (hle' m n A)
  have hc' := cyclicInvariant_restriction φ hc H
  have hw : CyclicInvariant (q.comap ρ) (χ.comp (⊤ : Subgroup H).subtype) := by
    intro C _ _ b T m n A l s e f
    rw [comap_rank, comap_rank, hq, hq]
    exact hrc ⊤ C b T m n A l s e f
  have hv := DivisionRankComparison.isUnit hi
    (locallyIndicable_of_injective H.subtype H.subtype_injective hl)
    (φ.comp i) hc' ρ q (fun n => hz' n n) hu' hd χ hw ey hχ
    (fun he' => hy' (congrArg Prod.snd he'))
  exact ((hv.map (RingHom.fst D V)).ne_zero hx).elim

theorem divisionRankComparison (E : Type v) [DivisionRing E] (D : Type w) [DivisionRing D]
    (o : Ordinal.{0}) : DivisionRankComparison.{u} E D o := by
  induction o using WellFoundedLT.induction with
  | ind o ih =>
    rintro G _ hl φ hc U _ ψ p hz hu hle a x rfl ⟨g, S, he⟩ hx
    obtain ⟨T, ht⟩ := he.normalize
    have hv : IsUnit (homogeneousUnit (φ.prod ψ) (g⁻¹, 1)) := Group.isUnit _ |>.map _
    have hw := isUnit_of_dominating_rank ih hl φ hc ψ p hz hu hle ht
      (fun he => hx (hv.mul_left_eq_zero.mp he))
    have hj : IsUnit (homogeneousUnit (φ.prod ψ) (g, 1)) := Group.isUnit _ |>.map _
    have hm := hw.mul hj
    rwa [mul_assoc, ← map_mul, show (g⁻¹, (1 : Eˣ)) * (g, 1) = 1 by ext <;> simp,
      map_one, mul_one] at hm

end B0194
