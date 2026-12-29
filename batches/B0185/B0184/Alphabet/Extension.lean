module

public import B0184.Alphabet.Construction

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

namespace Alphabet

variable {k : ℕ} {a ε : ℝ}

theorem card_record {Ω R : Type} [Fintype Ω] [Fintype R] (μ : Ω → ℝ) (F : Ω → R) :
    supportCard μ (fun i => code (F i)) ≤ Fintype.card R := by
  refine (card_le_card (t := univ.image (code (α := R))) ?_).trans
    (card_image_le.trans (card_univ.le))
  intro i hi
  obtain ⟨j, _, rfl⟩ := mem_image.mp hi
  exact mem_image_of_mem _ (mem_univ _)

theorem exists_geometric (hk : 2 ≤ k) (ha : 256 ^ k ≤ odds ε) (he : 0 < ε) (h1 : ε < 1) :
    ∃ r : Extension (erasure ε), r.cardC ≤ k + 2 ∧ r.cardD ≤ k + 2 ∧
      log k - 11 ≤ r.ingletonDeficit / ε := by
  let μ := geometricWeight (k := k) ε (odds ε)
  let r := Extension.ofRecords (erasure ε) μ (geometric_isLaw hk ha he h1) X Y
    (fun z => z.2.2.1) (fun z => z.2.2.2) (geometric_marginal hk ha he)
  have hc : Fintype.card (Letter k) = k + 2 := by simp [Letter]
  refine ⟨r, (card_record μ (fun z => z.2.2.1)).trans hc.le,
    (card_record μ (fun z => z.2.2.2)).trans hc.le, ?_⟩
  rw [le_div_iff₀' he, Extension.ingletonDeficit]
  unfold r
  rw [Extension.ofRecords_costT]
  exact deficit_geometric hk ha he

theorem exists_zero (he : 0 < ε) (h1 : ε < 1) :
    ∃ r : Extension (erasure ε), r.cardC ≤ 2 ∧ r.cardD ≤ 2 ∧ r.ingletonDeficit = 0 := by
  have hP := isLaw_erasure he.le h1.le
  let r := Extension.ofRecords (erasure ε) _ hP Prod.fst Prod.snd Prod.fst
    (fun _ => false) (law_pair_self _)
  have hc : Fintype.card Bool = 2 := by simp
  refine ⟨r, (card_record _ Prod.fst).trans hc.le,
    (card_record _ (fun _ => false)).trans hc.le, ?_⟩
  rw [Extension.ingletonDeficit]
  unfold r
  rw [Extension.ofRecords_costT]
  exact sub_eq_zero.mpr (costTOf_copy_const (φ := id) hP.1 Prod.fst Prod.snd
    Function.injective_id false).symm

end Alphabet

end B0184
