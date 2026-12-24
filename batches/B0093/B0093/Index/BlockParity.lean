module

public import B0093.Index.ProbeLimits
public import Mathlib.Logic.Embedding.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace B0093

open Finset DecisionTree

variable {I : Type} [DecidableEq I] [Fintype I]

def blockOf {b r : ℕ} (ι : I ↪ Fin b × Fin (r + 1)) (x : I) : Fin b := (ι x).1

def blockSet {b r : ℕ} (ι : I ↪ Fin b × Fin (r + 1)) (x : I) : Finset I :=
  univ.filter fun y => blockOf ι y = blockOf ι x

def blockParity {b r : ℕ} (ι : I ↪ Fin b × Fin (r + 1)) (E : Finset I) : Fin b → Bool :=
  fun j => decide ((E.filter fun y => blockOf ι y = j).card % 2 = 1)

omit [DecidableEq I] in
theorem card_blockSet_le {b r : ℕ} (ι : I ↪ Fin b × Fin (r + 1)) (x : I) :
    (blockSet ι x).card ≤ r + 1 := by
  have h := card_le_card_of_injOn (s := blockSet ι x) (t := (univ : Finset (Fin (r + 1))))
    (fun y => (ι y).2) (fun _ _ => by simp) (by
      intro y hy y' hy' heq
      have h1 := (mem_filter.mp (show y ∈ blockSet ι x from hy)).2
      have h2 := (mem_filter.mp (show y' ∈ blockSet ι x from hy')).2
      apply ι.injective
      exact Prod.ext (h1.trans h2.symm) heq)
  simpa using h

noncomputable def parityQuery {b r : ℕ} (ι : I ↪ Fin b × Fin (r + 1)) :
    (Fin b → Bool) → Finset I → DecisionTree I := fun s W =>
  if h : W.Nonempty then
    readAll ((W ∪ blockSet ι h.choose).erase h.choose).toList fun R =>
      decide (Disjoint R W) &&
        decide ((R ∩ blockSet ι h.choose).card % 2 = 1) == s (blockOf ι h.choose)
  else leaf true

theorem parityQuery_spec {b r : ℕ} (ι : I ↪ Fin b × Fin (r + 1)) (W E : Finset I)
    (hW : W.Nonempty) :
    (parityQuery ι (blockParity ι E) W).eval (charVec E) = decide (Disjoint E W) ∧
      (parityQuery ι (blockParity ι E) W).queried (charVec E) =
        (W ∪ blockSet ι hW.choose).erase hW.choose ∧
      (parityQuery ι (blockParity ι E) W).numQueries (charVec E) =
        ((W ∪ blockSet ι hW.choose).erase hW.choose).card := by
  unfold parityQuery
  rw [dite_eq_left hW]
  have hiW : hW.choose ∈ W := hW.choose_spec
  set i := hW.choose
  have hiB : i ∈ blockSet ι i := by simp [blockSet]
  set B := blockSet ι i
  refine ⟨?_, ?_, ?_⟩
  · rw [eval_readAll, toList_toFinset]
    set R := ((W ∪ B).erase i).filter fun q => charVec E q = true
    have hR : R = (E ∩ (W ∪ B)).erase i := by
      ext x
      simp only [R, charVec, mem_filter, mem_erase, mem_inter, mem_union, decide_eq_true_eq]
      tauto
    have hRW : Disjoint R W ↔ Disjoint E (W.erase i) := by
      rw [hR]
      constructor
      · intro h
        rw [disjoint_left] at h ⊢
        intro x hxE hxW
        exact h (mem_erase.mpr ⟨(mem_erase.mp hxW).1, mem_inter.mpr ⟨hxE, mem_union_left _
          (mem_erase.mp hxW).2⟩⟩) (mem_erase.mp hxW).2
      · intro h
        rw [disjoint_left] at h ⊢
        intro x hxR hxW
        obtain ⟨hxi, hx⟩ := mem_erase.mp hxR
        exact h (mem_inter.mp hx).1 (mem_erase.mpr ⟨hxi, hxW⟩)
    have hRB : R ∩ B = (E ∩ B).erase i := by
      rw [hR]
      ext x
      simp only [mem_inter, mem_erase, mem_union]
      tauto
    have hpar : blockParity ι E (blockOf ι i) = decide ((E ∩ B).card % 2 = 1) := by
      have hEB : E.filter (fun y => blockOf ι y = blockOf ι i) = E ∩ B := by
        ext x
        simp [B, blockSet]
      unfold blockParity
      rw [hEB]
    rw [hRB, hpar]
    have hdis : Disjoint E W ↔ Disjoint E (W.erase i) ∧ i ∉ E := by
      constructor
      · intro h
        exact ⟨disjoint_of_subset_right (erase_subset _ _) h,
          fun hiE => disjoint_left.mp h hiE hiW⟩
      · rintro ⟨h1, h2⟩
        rw [disjoint_left] at h1 ⊢
        intro x hxE hxW
        by_cases hxi : x = i
        · exact h2 (hxi ▸ hxE)
        · exact h1 hxE (mem_erase.mpr ⟨hxi, hxW⟩)
    by_cases hiE : i ∈ E
    · have hm : i ∈ E ∩ B := mem_inter.mpr ⟨hiE, hiB⟩
      have hc := card_erase_of_mem hm
      have hpos := card_pos.mpr ⟨i, hm⟩
      have hne : decide (((E ∩ B).erase i).card % 2 = 1) ≠ decide ((E ∩ B).card % 2 = 1) := by
        rw [hc]
        intro h
        have := decide_eq_decide.mp h
        omega
      have hdisF : ¬Disjoint E W := fun h => (hdis.mp h).2 hiE
      simp only [hdisF, decide_false]
      cases h1 : decide (Disjoint R W) <;> simp [hne]
    · have hm : i ∉ E ∩ B := fun h => hiE (mem_inter.mp h).1
      rw [erase_eq_of_notMem hm]
      simp only [beq_self_eq_true, Bool.and_true]
      rw [decide_eq_decide, hRW, hdis]
      simp [hiE]
  · rw [queried_readAll, toList_toFinset]
  · rw [numQueries_readAll, length_toList]

theorem blockParityScheme (d b r : ℕ) (hd : 0 < d) (hN : Fintype.card I ≤ b * (r + 1)) :
    ∃ (c : Finset I → (Fin b → Bool)) (p : (Fin b → Bool) → Finset I → DecisionTree I),
      DecidesWithProbes d (d - 1) r c p ∧ DecidesWithIndex d (d - 1 + r) c p := by
  have hemb : Nonempty (I ↪ Fin b × Fin (r + 1)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hN)
  obtain ⟨ι⟩ := hemb
  have key : ∀ W : Finset I, W.card = d → ∀ E : Finset I,
      (parityQuery ι (blockParity ι E) W).eval (charVec E) = decide (Disjoint E W) ∧
      (W ∩ (parityQuery ι (blockParity ι E) W).queried (charVec E)).card ≤ d - 1 ∧
      ((parityQuery ι (blockParity ι E) W).queried (charVec E) \ W).card ≤ r ∧
      (parityQuery ι (blockParity ι E) W).numQueries (charVec E) ≤ d - 1 + r := by
    intro W hW E
    have hWne : W.Nonempty := card_pos.mp (by omega)
    obtain ⟨h1, h2, h3⟩ := parityQuery_spec ι W E hWne
    set i := hWne.choose
    have hiW : i ∈ W := hWne.choose_spec
    set B := blockSet ι i
    have hiB : i ∈ B := by simp [B, blockSet]
    have hBc : B.card ≤ r + 1 := card_blockSet_le ι i
    have hin : W ∩ (W ∪ B).erase i = W.erase i := by
      ext x
      simp only [mem_inter, mem_erase, mem_union]
      tauto
    have hout : (W ∪ B).erase i \ W ⊆ B.erase i := by
      intro x hx
      simp only [mem_sdiff, mem_erase, mem_union] at hx ⊢
      tauto
    have hBe : (B.erase i).card ≤ r := by rw [card_erase_of_mem hiB]; omega
    have hWe : (W.erase i).card = d - 1 := by rw [card_erase_of_mem hiW, hW]
    refine ⟨h1, ?_, ?_, ?_⟩
    · rw [h2, hin, hWe]
    · rw [h2]
      exact (card_le_card hout).trans hBe
    · rw [h3, erase_union_distrib]
      exact (card_union_le _ _).trans (by omega)
  refine ⟨blockParity ι, parityQuery ι, fun W hW E => ?_, fun W hW E => ?_⟩
  · obtain ⟨h1, h2, h3, -⟩ := key W hW E
    exact ⟨h1, h2, h3⟩
  · obtain ⟨h1, -, -, h4⟩ := key W hW E
    exact ⟨h1, h4⟩

theorem singlePositionCriterion (b r : ℕ) :
    (∃ (c : Finset I → (Fin b → Bool)) (p : (Fin b → Bool) → Finset I → DecisionTree I),
      DecidesWithProbes 1 0 r c p) ↔ Fintype.card I ≤ b * (r + 1) := by
  constructor
  · rintro ⟨c, p, hp⟩
    by_contra h
    rw [not_le] at h
    have := probeLimitedIndexSize_bound 1 0 r (b + 1) c p hp one_pos (by nlinarith)
    simp only [pow_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.add_one_sub_one, one_pow, mul_one] at this
    rw [pow_succ] at this
    have hpos : 0 < 2 ^ b := by positivity
    omega
  · intro h
    obtain ⟨c, p, hp, -⟩ := blockParityScheme 1 b r one_pos h
    exact ⟨c, p, hp⟩

end B0093
