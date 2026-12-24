module

public import B0093.DecisionTrees
public import Mathlib.Data.Nat.ModEq

@[expose] public section

namespace B0093

open Finset DecisionTree

variable {I S : Type} [DecidableEq I]

def cardMod (d q : ℕ) (E : Finset I) : Fin (d - q + 1) :=
  ⟨E.card % (d - q + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem certificate {d q : ℕ} {c : Finset I → S} {p : S → Finset I → Finset I → DecisionTree I}
    (hp : DecidesWithComplement d q c p) {H W : Finset I} (hHW : Disjoint H W) (hW : W.card = d) :
    W.card ≤ (W \ (p (c H) W H).queried (charVec H)).card +
        (p (c H) W H).numQueries (charVec H) ∧
      ∀ X ⊆ W \ (p (c H) W H).queried (charVec H), c (H ∪ X) = c H → X = ∅ := by
  set T := p (c H) W H with hT
  set P := T.queried (charVec H)
  have hHd : H \ W = H := sdiff_eq_self_of_disjoint hHW
  refine ⟨?_, ?_⟩
  · have h1 := card_sdiff_add_card_inter W P
    have h2 : (W ∩ P).card ≤ P.card := card_le_card inter_subset_right
    have h3 : P.card ≤ T.numQueries (charVec H) := card_queried_le T (charVec H)
    omega
  · intro X hX hc
    have hXW : X ⊆ W := hX.trans sdiff_subset
    have hEd : (H ∪ X) \ W = H := by
      rw [union_sdiff_distrib, hHd, sdiff_eq_empty_iff_subset.mpr hXW, union_empty]
    have hrun := (hp W hW (H ∪ X)).1
    rw [hEd, hc, ← hT] at hrun
    have hrunH := (hp W hW H).1
    rw [hHd, ← hT] at hrunH
    have hagree : ∀ x ∈ T.queried (charVec H), charVec H x = charVec (H ∪ X) x := by
      intro x hx
      have hxX : x ∉ X := fun h => (mem_sdiff.mp (hX h)).2 hx
      simp [charVec, hxX]
    have := (T.eval_eq_of_agree hagree).1
    rw [hrun, hrunH] at this
    have hdis : Disjoint (H ∪ X) W := by simpa [hHW] using this.symm
    have hXd : Disjoint X W := disjoint_of_subset_left subset_union_right hdis
    exact disjoint_self_iff_empty X |>.mp (disjoint_of_subset_right hXW hXd)

theorem separatingSubsets_of_decides {d q : ℕ} {c : Finset I → S}
    {p : S → Finset I → Finset I → DecisionTree I} (hp : DecidesWithComplement d q c p) :
    SeparatingSubsets d q c := by
  intro H W hHW hW
  obtain ⟨h1, h2⟩ := certificate hp hHW hW
  refine ⟨_, sdiff_subset, ?_, h2⟩
  have := (hp W hW H).2
  rw [sdiff_eq_self_of_disjoint hHW] at this
  omega

open Classical in
noncomputable def separatingQuery {d q : ℕ} (c : Finset I → S) (h : SeparatingSubsets d q c) :
    S → Finset I → Finset I → DecisionTree I := fun s W H =>
  if hHW : Disjoint H W ∧ W.card = d then
    if s = c H then search (W \ Classical.choose (h H W hHW.1 hHW.2)).toList else leaf false
  else leaf false

theorem decides_separatingQuery {d q : ℕ} (c : Finset I → S) (h : SeparatingSubsets d q c) :
    DecidesWithComplement d q c (separatingQuery c h) := by
  classical
  intro W hW E
  have hHW : Disjoint (E \ W) W ∧ W.card = d := ⟨sdiff_disjoint, hW⟩
  obtain ⟨hVW, hVc, hV⟩ := Classical.choose_spec (h (E \ W) W hHW.1 hHW.2)
  set V := Classical.choose (h (E \ W) W hHW.1 hHW.2)
  have hEsplit : E \ W ∪ E ∩ W = E := sdiff_union_inter E W
  unfold separatingQuery
  rw [dite_eq_left hHW]
  by_cases hc : c E = c (E \ W)
  · rw [ite_eq_left hc]
    refine ⟨?_, ?_⟩
    · rw [eval_search]
      congr 1
      apply propext
      constructor
      · intro hall
        have hX : E ∩ W ⊆ V := by
          intro x hx
          by_contra hxV
          have hxP : x ∈ (W \ V).toList := mem_toList.mpr (mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hxV⟩)
          have := hall x hxP
          simp [charVec, (mem_inter.mp hx).1] at this
        have h0 := hV (E ∩ W) hX (by rw [hEsplit, hc])
        exact disjoint_iff_inter_eq_empty.mpr h0
      · intro hdis x hx
        have hxW : x ∈ W := (mem_sdiff.mp (mem_toList.mp hx)).1
        have hxE : x ∉ E := fun hxE => disjoint_left.mp hdis hxE hxW
        simp [charVec, hxE]
    · refine (numQueries_search_le _ _).trans ?_
      rw [length_toList, card_sdiff_of_subset hVW]
      omega
  · rw [ite_eq_right hc]
    refine ⟨?_, by simp [numQueries]⟩
    simp only [eval]
    symm
    rw [decide_eq_false_iff_not]
    intro hdis
    apply hc
    rw [sdiff_eq_self_of_disjoint hdis]

theorem complementCharacterisation (d q : ℕ) (c : Finset I → S) :
    (∃ p, DecidesWithComplement d q c p) ↔ SeparatingSubsets d q c :=
  ⟨fun ⟨_, hp⟩ => separatingSubsets_of_decides hp,
    fun h => ⟨separatingQuery c h, decides_separatingQuery c h⟩⟩

noncomputable def cardModQuery (d q : ℕ) :
    Fin (d - q + 1) → Finset I → Finset I → DecisionTree I :=
  fun s W H => if s = cardMod d q H then search (W.toList.take q) else leaf false

theorem decides_cardModQuery (d q : ℕ) :
    DecidesWithComplement d q (cardMod (I := I) d q) (cardModQuery d q) := by
  intro W hW E
  have hcard : (E \ W).card + (E ∩ W).card = E.card := card_sdiff_add_card_inter E W
  unfold cardModQuery
  by_cases hr : cardMod d q E = cardMod d q (E \ W)
  · rw [ite_eq_left hr]
    have hmod : (E \ W).card % (d - q + 1) = E.card % (d - q + 1) := by
      have := congrArg Fin.val hr
      simp only [cardMod] at this
      exact this.symm
    refine ⟨?_, ?_⟩
    · rw [eval_search]
      congr 1
      apply propext
      constructor
      · intro hall
        set R := (W.toList.take q).toFinset
        have hRW : R ⊆ W := by
          intro x hx
          exact mem_toList.mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))
        have hRc : R.card = min q d := by
          rw [List.toFinset_card_of_nodup ((nodup_toList W).sublist (List.take_sublist _ _)),
            List.length_take, length_toList, hW]
        have hsub : E ∩ W ⊆ W \ R := by
          intro x hx
          refine mem_sdiff.mpr ⟨(mem_inter.mp hx).2, fun hxR => ?_⟩
          have := hall x (List.mem_toFinset.mp hxR)
          simp [charVec, (mem_inter.mp hx).1] at this
        have hle : (E ∩ W).card ≤ d - q := by
          have := card_le_card hsub
          rw [card_sdiff_of_subset hRW, hRc, hW] at this
          omega
        have hdvd : (E ∩ W).card % (d - q + 1) = 0 := by
          have h1 : (E \ W).card + (E ∩ W).card ≡ (E \ W).card + 0 [MOD d - q + 1] := by
            rw [add_zero, hcard]
            exact hmod.symm
          exact Nat.ModEq.add_left_cancel' _ h1
        have h0 : (E ∩ W).card = 0 := by
          rw [Nat.mod_eq_of_lt (by omega)] at hdvd
          exact hdvd
        exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h0)
      · intro hdis x hx
        have hxW : x ∈ W := mem_toList.mp (List.mem_of_mem_take hx)
        have hxE : x ∉ E := fun hxE => disjoint_left.mp hdis hxE hxW
        simp [charVec, hxE]
    · refine (numQueries_search_le _ _).trans ?_
      simp
  · rw [ite_eq_right hr]
    refine ⟨?_, by simp [numQueries]⟩
    simp only [eval]
    symm
    rw [decide_eq_false_iff_not]
    intro hdis
    apply hr
    rw [sdiff_eq_self_of_disjoint hdis]

end B0093
