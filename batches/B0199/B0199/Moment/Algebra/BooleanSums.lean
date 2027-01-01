module

public import B0199.Moment.Algebra.Boolean

public section

namespace B0199.Moment.Algebra

open Finset Polynomial

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ} {Z : Module.End ℚ_[p] (SpaceP p n)}
  {T : AddSubgroup (SpaceP p n)} {S : Type} [Fintype S] [DecidableEq S]

theorem topPairing_eq_sum (β : LinearMap.BilinForm ℚ_[p] (SpaceP p n))
    (Z : Module.End ℚ_[p] (SpaceP p n)) (m : ℕ) (X Y : Cube S → SpaceP p n) :
    topPairing β Z m X Y = ∑ K : Finset S, ∑ K' ∈ (univ : Finset (Finset S)) with K ∪ K' = univ,
      levelPairing β Z (m + 1) (mobius X K) (mobius Y K') := by
  have e := mobius_product (fun K K' => levelPairing β Z (m + 1) (mobius X K) (mobius Y K'))
    (univ : Finset S)
  rw [powerset_univ] at e
  rw [← e, topPairing, mobius, filter_true_of_mem (fun ε _ => subset_univ _), card_univ]
  refine sum_congr rfl fun ε _ => ?_
  congr 1
  rw [cube_eq_sum_mobius X ε, cube_eq_sum_mobius Y ε, levelPairing_sum_left]
  refine sum_congr rfl fun K _ => ?_
  rw [levelPairing_sum_right]

theorem card_compl_add (K : Finset S) : K.card + (univ \ K).card = Fintype.card S := by
  rw [card_sdiff_of_subset (subset_univ K), card_univ]
  have := card_le_univ K
  omega

set_option linter.deprecated false in
theorem booleanExpansion : BooleanExpansion := by
  intro p _ n Z T β S _ _ m hZ hT hβ hβT hm hcard X Y hX hY
  constructor
  · intro hXh hYh
    rw [topPairing]
    refine sum_eq_zero fun ε _ => ?_
    rw [pairing_vanish hZ hT hβ hβT (a := m - 1) (c := m - 1) (by omega) (hXh ε) (hYh ε),
      smul_zero]
  · intro hnX hXh hnY
    rw [topPairing_eq_sum, betaS, sqPair]
    refine sum_congr rfl fun K _ => ?_
    have hKc := card_compl_add K
    rw [sum_eq_single (univ \ K)]
    · by_cases hk : m - 1 ≤ K.card
      · have hx : (lamInv Z ^ K.card) (mobius X K) ∈ T := (mem_lamPowSet hZ _ _).mp (hnX K)
        have hy : (lamInv Z ^ (univ \ K).card) (mobius Y (univ \ K)) ∈ T :=
          (mem_lamPowSet hZ _ _).mp (hnY _)
        rw [highPart, if_pos hk, residueB, residueB,
          residuePairing_toResidue hZ hT hβ hβT hx hy]
        conv_lhs => rw [← lam_pow_apply hZ K.card (mobius X K),
          ← lam_pow_apply hZ (univ \ K).card (mobius Y (univ \ K))]
        rw [show m + 1 = K.card + (univ \ K).card + 1 by omega,
          levelPairing_split hZ hT hβ hβT _ _ hx hy]
      · rw [highPart, if_neg hk, residuePairing_zero_left hZ hT hβT, smul_zero]
        exact pairing_vanish hZ hT hβ hβT (a := m - 1) (c := (univ \ K).card) (by omega)
          (mobius_mem hXh K) (hnY _)
    · intro K' hK' hne
      rw [mem_filter] at hK'
      have hsub : univ \ K ⊂ K' := by
        refine ssubset_of_subset_of_ne ?_ (Ne.symm hne)
        intro x hx
        rw [mem_sdiff] at hx
        have := hK'.2 ▸ mem_univ x
        rw [mem_union] at this
        exact this.resolve_left hx.2
      have hlt := card_lt_card hsub
      exact pairing_vanish hZ hT hβ hβT (a := K.card) (c := K'.card) (by omega) (hnX K)
        (hnY K')
    · intro h
      exfalso
      apply h
      rw [mem_filter]
      exact ⟨mem_univ _, union_sdiff_of_subset (subset_univ K)⟩

end B0199.Moment.Algebra
