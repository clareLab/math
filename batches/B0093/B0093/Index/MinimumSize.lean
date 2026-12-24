module

public import B0093.Index.Characterisation
public import B0093.Index.Ramsey

@[expose] public section

namespace B0093

open Finset DecisionTree

variable {I S : Type} [DecidableEq I]

def DependsOnCard (c : Finset I → S) (U : Finset I) (L : ℕ) (f : ℕ → S) : Prop :=
  ∀ A ⊆ U, A.card ≤ L → c A = f A.card

open Classical in
noncomputable def colourOfCard (c : Finset I → S) (U : Finset I) (r : ℕ) : S :=
  if h : ∃ X ⊆ U, X.card = r then c (Classical.choose h) else c ∅

omit [DecidableEq I] in
theorem dependsOnCard_colourOfCard (c : Finset I → S) (U : Finset I) (L : ℕ)
    (h : UniformUpTo c L U) : DependsOnCard c U L (colourOfCard c U) := by
  intro A hA hL
  obtain ⟨σ, hσ⟩ := h A.card hL
  have hex : ∃ X ⊆ U, X.card = A.card := ⟨A, hA, rfl⟩
  unfold colourOfCard
  rw [dite_eq_left hex]
  obtain ⟨h1, h2⟩ := Classical.choose_spec hex
  rw [hσ A hA rfl, hσ _ h1 h2]

theorem ne_of_dependsOnCard {d q : ℕ} {c : Finset I → S}
    {p : S → Finset I → Finset I → DecisionTree I} (hp : DecidesWithComplement d q c p)
    {U : Finset I} {L : ℕ} {f : ℕ → S}
    (hf : DependsOnCard c U L f) {i j : ℕ} (hij : i < j) (hjL : j ≤ L) (hjd : j ≤ i + (d - q))
    (hU : i + d ≤ U.card) : f j ≠ f i := by
  obtain ⟨H, hHU, hHc⟩ := exists_subset_card_eq (s := U) (n := i) (by omega)
  have hUH : d ≤ (U \ H).card := by rw [card_sdiff_of_subset hHU]; omega
  obtain ⟨W, hWUH, hWc⟩ := exists_subset_card_eq (s := U \ H) (n := d) hUH
  have hHW : Disjoint H W := disjoint_of_subset_right hWUH disjoint_sdiff
  obtain ⟨h1, h2⟩ := certificate hp hHW hWc
  set V := W \ (p (c H) W H).queried (charVec H)
  have hq := (hp W hWc H).2
  rw [sdiff_eq_self_of_disjoint hHW] at hq
  have hV : j - i ≤ V.card := by omega
  obtain ⟨X, hXV, hXc⟩ := exists_subset_card_eq (s := V) (n := j - i) hV
  have hXW : X ⊆ W := hXV.trans sdiff_subset
  have hXU : X ⊆ U := hXW.trans (hWUH.trans sdiff_subset)
  have hHX : Disjoint H X := disjoint_of_subset_right hXW hHW
  have hcard : (H ∪ X).card = j := by rw [card_union_of_disjoint hHX, hHc, hXc]; omega
  intro heq
  have hc : c (H ∪ X) = c H := by
    rw [hf _ (union_subset hHU hXU) (by omega), hf _ hHU (by omega), hcard, hHc, heq]
  have := h2 X hXV hc
  rw [this, card_empty] at hXc
  omega

theorem injective_of_dependsOnCard {d q : ℕ} {c : Finset I → S}
    {p : S → Finset I → Finset I → DecisionTree I} (hp : DecidesWithComplement d q c p)
    {U : Finset I} {L : ℕ} {f : ℕ → S} (hf : DependsOnCard c U L f) (i : ℕ)
    (hU : i + (d - q) + d ≤ U.card) (hL : i + (d - q) ≤ L) :
    Function.Injective fun j : Fin (d - q + 1) => f (i + j.val) := by
  intro j1 j2 h
  simp only at h
  by_contra hne
  have hne' : j1.val ≠ j2.val := fun h' => hne (Fin.ext h')
  have hj1 := j1.isLt
  have hj2 := j2.isLt
  rcases Nat.lt_or_gt_of_ne hne' with hlt | hlt
  · exact ne_of_dependsOnCard hp hf (i := i + j1.val) (j := i + j2.val) (by omega) (by omega)
      (by omega) (by omega) h.symm
  · exact ne_of_dependsOnCard hp hf (i := i + j2.val) (j := i + j1.val) (by omega) (by omega)
      (by omega) (by omega) h

theorem bijective_periodic_of_dependsOnCard [Fintype S] {d q : ℕ} {c : Finset I → S}
    {p : S → Finset I → Finset I → DecisionTree I} (hp : DecidesWithComplement d q c p)
    (hS : Fintype.card S = d - q + 1) {U : Finset I} {L : ℕ} {f : ℕ → S}
    (hf : DependsOnCard c U L f) (i : ℕ) (hU : i + (d - q) + d ≤ U.card)
    (hL : i + (d - q) + 1 ≤ L) :
    Function.Bijective (fun j : Fin (d - q + 1) => f (i + j.val)) ∧
      f (i + (d - q + 1)) = f i := by
  have hinj := injective_of_dependsOnCard hp hf i hU (by omega)
  have hbij : Function.Bijective (fun j : Fin (d - q + 1) => f (i + j.val)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hinj, by rw [Fintype.card_fin, hS]⟩
  refine ⟨hbij, ?_⟩
  obtain ⟨j, hj⟩ := hbij.2 (f (i + (d - q + 1)))
  simp only at hj
  by_cases hj0 : j.val = 0
  · rw [← hj, hj0, add_zero]
  · have hjlt := j.isLt
    exact absurd hj.symm (ne_of_dependsOnCard hp hf (i := i + j.val) (j := i + (d - q + 1))
      (by omega) (by omega) (by omega) (by omega))

theorem minimumIndexSize [Fintype I] (d q : ℕ)
    (hN : iteratedRamseyBound (d - q + 1) (d - q) (d - q + d) ≤ Fintype.card I) :
    IsLeast {k | ∃ (c : Finset I → Fin k) (p : Fin k → Finset I → Finset I → DecisionTree I),
      DecidesWithComplement d q c p} (d - q + 1) := by
  refine ⟨⟨cardMod d q, cardModQuery d q, decides_cardModQuery d q⟩, ?_⟩
  rintro k ⟨c, p, hp⟩
  by_contra hk
  rw [not_le] at hk
  obtain ⟨V, -, hVc, hV⟩ := iterated_ramsey_extraction (d - q + 1)
    (by rw [Fintype.card_fin]; omega) c (d - q + d) (d - q) univ (by rw [card_univ]; exact hN)
  have hf := dependsOnCard_colourOfCard c V (d - q) hV
  have hinj := injective_of_dependsOnCard hp hf 0 (by omega) (by omega)
  have := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fin, Fintype.card_fin] at this
  omega

theorem minimumIndexStructure [Fintype I] [Fintype S] (d q n : ℕ) (c : Finset I → S)
    (p : S → Finset I → Finset I → DecisionTree I) (hp : DecidesWithComplement d q c p)
    (hS : Fintype.card S = d - q + 1) (hqd : q ≤ d)
    (hN : iteratedRamseyBound (d - q + 1) (n + (d - q + 1)) (n + (d - q) + d) ≤
      Fintype.card I) :
    ∃ (U : Finset I) (f : ℕ → S), U.card = n + (d - q) + d ∧
      (∀ A ⊆ U, A.card ≤ n + (d - q + 1) → c A = f A.card) ∧
      (∀ i ≤ n, Function.Bijective (fun j : Fin (d - q + 1) => f (i + j.val)) ∧
        f (i + (d - q + 1)) = f i) ∧
      ∀ H ⊆ U, H.card ≤ n → ∀ W ⊆ U, Disjoint H W → W.card = d →
        (p (c H) W H).numQueries (charVec H) = q := by
  obtain ⟨U, -, hUc, hU⟩ := iterated_ramsey_extraction (d - q + 1) hS.le c (n + (d - q) + d)
    (n + (d - q + 1)) univ (by rw [card_univ]; exact hN)
  have hf := dependsOnCard_colourOfCard c U _ hU
  refine ⟨U, colourOfCard c U, hUc, hf,
    fun i hi => bijective_periodic_of_dependsOnCard hp hS hf i (by omega) (by omega), ?_⟩
  intro H hHU hHn W hWU hHW hWc
  have hle := (hp W hWc H).2
  rw [sdiff_eq_self_of_disjoint hHW] at hle
  by_contra hne
  have hlt : (p (c H) W H).numQueries (charVec H) < q := lt_of_le_of_ne hle hne
  obtain ⟨h1, h2⟩ := certificate hp hHW hWc
  set V := W \ (p (c H) W H).queried (charVec H)
  obtain ⟨X, hXV, hXc⟩ := exists_subset_card_eq (s := V) (n := d - q + 1) (by omega)
  have hXW : X ⊆ W := hXV.trans sdiff_subset
  have hHX : Disjoint H X := disjoint_of_subset_right hXW hHW
  have hcard : (H ∪ X).card = H.card + (d - q + 1) := by
    rw [card_union_of_disjoint hHX, hXc]
  have hper := (bijective_periodic_of_dependsOnCard hp hS hf H.card (by omega) (by omega)).2
  have hc : c (H ∪ X) = c H := by
    rw [hf _ (union_subset hHU (hXW.trans hWU)) (by omega), hf _ hHU (by omega), hcard, hper]
  have := h2 X hXV hc
  rw [this, card_empty] at hXc
  omega

end B0093
