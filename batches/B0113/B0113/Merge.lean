module

public import B0113.Incidence
public import B0113.MajorityVote

@[expose] public section

namespace B0113

open Finset

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {w : ℕ}

def VotesWithin (α : Word Ω → Fin w ↪ Ω) (V B : Finset Ω) : Prop :=
  ∀ x j, α x j ∈ V ∧ α x j ∈ B

def FarFamily {K : Type} (α : K → Word Ω → Fin w ↪ Ω) (V : K → Finset Ω) (B : Finset Ω)
    (k Q : ℕ) : Prop :=
  ∀ S : Finset Ω, S.card ≤ Q → ∃ z : Word Ω, ∀ a x j, α a x j ∈ S →
    k ≤ ((V a \ B).filter fun i => x i ≠ z i).card

omit [Fintype Ω] in
theorem voteErr_le_of_light {α : Word Ω → Fin w ↪ Ω} {V B S U' T : Finset Ω} {k : ℕ}
    {x z : Word Ω} {b : Bool} (hα : VotesWithin α V B) (hS : V ∩ S ⊆ U')
    (hk : (V ∩ U').card ≤ k) (hz : ∀ i ∈ V, i ∉ B → i ∉ U' → i ∉ T → x i = z i)
    (hb : ∀ i ∈ V, i ∈ B → i ∉ S → i ∉ T → x i = b)
    (hfar : (∃ j, α x j ∈ S) → k ≤ ((V \ B).filter fun i => x i ≠ z i).card) :
    voteErr α x b ≤ (V ∩ T).card := by
  let W := (univ.filter fun j => x (α x j) ≠ b).map (α x)
  have hW : W.card = voteErr α x b := card_map _
  have hWmem : ∀ i ∈ W, i ∈ V ∧ i ∈ B ∧ x i ≠ b := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
    exact ⟨(hα x j).1, (hα x j).2, (mem_filter.mp hj).2⟩
  rw [← hW]
  by_cases hs : ∃ j, α x j ∈ S
  · have hD := hfar hs
    have hdisj : Disjoint W ((V \ B).filter fun i => x i ≠ z i) := by
      rw [disjoint_left]
      intro i hi hi'
      exact (mem_sdiff.mp (mem_filter.mp hi').1).2 (hWmem i hi).2.1
    have hsub : W ∪ ((V \ B).filter fun i => x i ≠ z i) ⊆ V ∩ U' ∪ V ∩ T := by
      intro i hi
      rcases mem_union.mp hi with hi | hi
      · obtain ⟨hiV, hiB, hib⟩ := hWmem i hi
        by_cases hiS : i ∈ S
        · exact mem_union_left _ (mem_inter.mpr ⟨hiV, hS (mem_inter.mpr ⟨hiV, hiS⟩)⟩)
        · refine mem_union_right _ (mem_inter.mpr ⟨hiV, ?_⟩)
          by_contra hiT
          exact hib (hb i hiV hiB hiS hiT)
      · obtain ⟨hiVB, hiz⟩ := mem_filter.mp hi
        obtain ⟨hiV, hiB⟩ := mem_sdiff.mp hiVB
        by_cases hiU : i ∈ U'
        · exact mem_union_left _ (mem_inter.mpr ⟨hiV, hiU⟩)
        · refine mem_union_right _ (mem_inter.mpr ⟨hiV, ?_⟩)
          by_contra hiT
          exact hiz (hz i hiV hiB hiU hiT)
    have := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_union_of_disjoint hdisj] at this
    omega
  · push Not at hs
    refine card_le_card fun i hi => ?_
    obtain ⟨hiV, hiB, hib⟩ := hWmem i hi
    obtain ⟨j, -, rfl⟩ := mem_map.mp hi
    refine mem_inter.mpr ⟨hiV, ?_⟩
    by_contra hiT
    exact hib (hb _ hiV hiB (hs j) hiT)

omit [Fintype Ω] in
theorem chargedErrorBound_merge {K : Type} [Fintype K] [DecidableEq K]
    {α : K → Word Ω → Fin w ↪ Ω} {V : K → Finset Ω} {U B : Finset Ω} {t m Q : ℕ}
    (hVU : ∀ a, V a ⊆ U) (hα : ∀ a, VotesWithin (α a) (V a) B) (ht : 1 ≤ t)
    (hm : 32 * t ≤ m) (hsp : SparseFamily V t (Q + 1)) (hfar : FarFamily α V B (8 * t) Q)
    (hfull : ∀ a, VoteErrorBound (V a) B m (α a)) : ChargedErrorBound U B m Q α := by
  intro S hS b
  have hDS : (U ∩ S).card ≤ Q := (card_le_card inter_subset_right).trans hS
  obtain ⟨C, P, -, hout, hPV, hPdisj, hsum⟩ :=
    exists_disjoint_cores hsp ht (S := U ∩ S) (by omega) hm
  obtain ⟨z, hz⟩ := hfar (U ∩ S) hDS
  choose ya hyaB hya using fun a => hfull a ((U ∩ S) ∪ (V a \ P a)) b
  let y : Word Ω := fun i => if i ∈ B then b else
    if h : ∃ a ∈ C, i ∈ P a then ya h.choose i else z i
  have hyP : ∀ a ∈ C, ∀ i ∈ P a, i ∉ B → y i = ya a i := by
    intro a ha i hi hiB
    have hex : ∃ a ∈ C, i ∈ P a := ⟨a, ha, hi⟩
    simp only [y, hiB, ↓reduceIte]
    rw [dite_eq_left hex]
    have hc := hex.choose_spec
    have : hex.choose = a := by
      by_contra h'
      exact disjoint_left.mp (hPdisj _ hc.1 a ha h') hc.2 hi
    rw [this]
  let p : K → ℕ := fun a => if a ∈ C then (V a ∩ (U ∩ S)).card + (V a \ P a).card - m else 0
  have hp : ∑ a, p a = ∑ a ∈ C, ((V a ∩ (U ∩ S)).card + (V a \ P a).card - m) := by
    rw [← sum_filter]
    congr 1
    ext a
    simp
  have hVT : ∀ (T' : Finset Ω) a, (V a ∩ T').card ≤ (U ∩ T').card := fun _ a =>
    card_le_card fun i hi =>
    mem_inter.mpr ⟨hVU a (mem_inter.mp hi).1, (mem_inter.mp hi).2⟩
  refine ⟨y, fun i hi => by simp [y, hi], p, by rw [hp]; exact hsum, fun a x T hx => ?_⟩
  by_cases ha : a ∈ C
  · have hcond : ∀ i ∈ V a, i ∉ (U ∩ S) ∪ (V a \ P a) → i ∉ T → x i = ya a i := by
      intro i hiV hiR hiT
      have hiP : i ∈ P a := by
        by_contra h
        exact hiR (mem_union_right _ (mem_sdiff.mpr ⟨hiV, h⟩))
      have hiU := hVU a hiV
      have hiS : i ∉ S := fun h => hiR (mem_union_left _ (mem_inter.mpr ⟨hiU, h⟩))
      rw [hx i hiU hiS hiT]
      by_cases hiB : i ∈ B
      · simp [y, hiB, hyaB a i hiB]
      · exact hyP a ha i hiP hiB
    have h1 := hya a x T hcond
    have h2 : (V a ∩ ((U ∩ S) ∪ (V a \ P a))).card ≤
        (V a ∩ (U ∩ S)).card + (V a \ P a).card := by
      refine (card_le_card fun i hi => ?_).trans (card_union_le _ _)
      obtain ⟨hiV, hiR⟩ := mem_inter.mp hi
      rcases mem_union.mp hiR with h | h
      · exact mem_union_left _ (mem_inter.mpr ⟨hiV, h⟩)
      · exact mem_union_right _ h
    have h3 := hVT T a
    have hpa : p a = (V a ∩ (U ∩ S)).card + (V a \ P a).card - m := by simp [p, ha]
    omega
  · have hpa : p a = 0 := by simp [p, ha]
    have h1 := voteErr_le_of_light (hα a) (S := S) (U' := (U ∩ S) ∪ C.biUnion V) (T := T)
      (k := 8 * t) (x := x) (z := z) (b := b)
      (fun i hi => mem_union_left _ (mem_inter.mpr ⟨hVU a (mem_inter.mp hi).1,
        (mem_inter.mp hi).2⟩))
      (hout a ha).le
      (fun i hiV hiB hiU' hiT => by
        have hiU := hVU a hiV
        have hiS : i ∉ S := fun h => hiU' (mem_union_left _ (mem_inter.mpr ⟨hiU, h⟩))
        rw [hx i hiU hiS hiT]
        have hno : ¬ ∃ a' ∈ C, i ∈ P a' := by
          rintro ⟨a', ha', hia'⟩
          exact hiU' (mem_union_right _ (mem_biUnion.mpr ⟨a', ha', hPV a' ha' hia'⟩))
        simp only [y, hiB, ↓reduceIte]
        rw [dite_eq_right hno])
      (fun i hiV hiB hiS hiT => by
        rw [hx i (hVU a hiV) hiS hiT]
        simp [y, hiB])
      (fun ⟨j, hj⟩ => hz a x j (mem_inter.mpr ⟨hVU a (hα a x j).1, hj⟩))
    have h3 := hVT T a
    omega

end B0113
