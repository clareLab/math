module

public import B0194.Rank.FreeQuotient

@[expose] public noncomputable section

namespace B0194.HasFreeSeries

open MonoidAlgebra

universe u

variable {G H : Type u} [Group G] [Group H] {i : H →* G} (h : HasFreeSeries i)

include h

theorem injective : Function.Injective i := by
  induction h with
  | id => exact Function.injective_id
  | step q _ _ ih => exact q.ker.subtype_injective.comp ih

theorem twists {d : ℕ} (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ)
    (ht : Twists (π.comp i)) : Twists π := by
  induction h with
  | id => exact ht
  | step q _ _ ih => exact twists_of_free_quotient q π (ih (π.comp q.ker.subtype) ht)

theorem denominator_iff {d : ℕ} (hd : 0 < d) : RankDenominator G d ↔ RankDenominator H d := by
  induction h with
  | id => exact Iff.rfl
  | step q _ _ ih => exact (rankDenominator_free_quotient_iff q hd).trans ih

theorem rank_eq (p : SylvesterRank (MonoidAlgebra ℂ G))
    (hd : ∀ m n (A : Mat (MonoidAlgebra ℂ G) m n), vnRank A ≤ p.rank A)
    (he : ∀ m n (A : Mat (MonoidAlgebra ℂ H) m n), p.rank (A.map (mapDomain i)) = vnRank A) :
    ∀ m n (A : Mat (MonoidAlgebra ℂ G) m n), p.rank A = vnRank A := by
  induction h with
  | id =>
    intro m n A
    simpa only [mapDomain_id_matrix] using he m n A
  | step q j _ ih =>
    let r := p.comap (mapDomainRingHom ℂ q.ker.subtype)
    have hr : AgreesOnSubgroup p q.ker := by
      apply ih r
      · intro m n A
        rw [← vnRank_map_hom q.ker.subtype_injective A]
        exact hd _ _ _
      intro m n A
      have hm : (A.map (mapDomain j)).map (mapDomain q.ker.subtype) =
          A.map (mapDomain (q.ker.subtype.comp j)) := by
        refine Matrix.ext fun a b => ?_
        simp only [Matrix.map_apply]
        induction A a b using MonoidAlgebra.induction_linear with
        | zero => simp
        | add x y hx hy => simp only [mapDomain_add, hx, hy]
        | single g c => rw [mapDomain_single, mapDomain_single, mapDomain_single]; rfl
      exact (congrArg (fun M => p.rank M) hm).trans (he m n A)
    exact fun m n A => le_antisymm (rank_le_of_free_quotient q p hr A) (hd m n A)

end B0194.HasFreeSeries
