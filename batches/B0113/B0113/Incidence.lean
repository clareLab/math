module

public import B0113.Basic
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

namespace B0113

open Finset

variable {Ω K : Type} [DecidableEq Ω] [DecidableEq K]

def SparseFamily (V : K → Finset Ω) (t L : ℕ) : Prop :=
  ∀ C : Finset K, C.card ≤ L → ∑ a ∈ C, (V a).card ≤ (C.biUnion V).card + t * (C.card - 1)

def exposed (V : K → Finset Ω) (S : Finset Ω) (C : Finset K) (a : K) : Finset Ω :=
  V a ∩ (S ∪ (C.erase a).biUnion V)

omit [DecidableEq K] in
theorem sum_card_eq_sum_count (C : Finset K) (X : K → Finset Ω) (Y : Finset Ω)
    (hX : ∀ a ∈ C, X a ⊆ Y) :
    ∑ a ∈ C, (X a).card = ∑ i ∈ Y, (C.filter fun a => i ∈ X a).card := by
  have h1 : ∀ a ∈ C, (X a).card = ∑ i ∈ Y, if i ∈ X a then 1 else 0 := by
    intro a ha
    rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (hX a ha)]
  rw [sum_congr rfl h1, sum_comm]
  exact sum_congr rfl fun i _ => (card_filter _ _).symm

theorem exposed_count_le (V : K → Finset Ω) (S : Finset Ω) (C : Finset K) (i : Ω)
    (hi : 1 ≤ (C.filter fun a => i ∈ V a).card) :
    (C.filter fun a => i ∈ exposed V S C a).card ≤
      (if i ∈ S then 1 else 0) + 2 * ((C.filter fun a => i ∈ V a).card - 1) := by
  have hsub : (C.filter fun a => i ∈ exposed V S C a) ⊆ C.filter fun a => i ∈ V a :=
    fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1, (mem_inter.mp (mem_filter.mp ha).2).1⟩
  have hle := card_le_card hsub
  by_cases h2 : 2 ≤ (C.filter fun a => i ∈ V a).card
  · split_ifs <;> omega
  · by_cases hS : i ∈ S
    · simp only [hS, ↓reduceIte]
      omega
    · have hzero : (C.filter fun a => i ∈ exposed V S C a) = ∅ := by
        rw [filter_eq_empty_iff]
        intro a ha hexp
        obtain ⟨hia, hrest⟩ := mem_inter.mp hexp
        rcases mem_union.mp hrest with h | h
        · exact hS h
        · obtain ⟨a', ha', hia'⟩ := mem_biUnion.mp h
          have hsub2 : ({a, a'} : Finset K) ⊆ C.filter fun a => i ∈ V a := by
            intro c hc
            rcases mem_insert.mp hc with rfl | hc
            · exact mem_filter.mpr ⟨ha, hia⟩
            · rw [mem_singleton.mp hc]
              exact mem_filter.mpr ⟨(mem_erase.mp ha').2, hia'⟩
          have := card_le_card hsub2
          rw [card_pair (mem_erase.mp ha').1.symm] at this
          omega
      rw [hzero, card_empty]
      exact Nat.zero_le _

theorem exposed_mass {V : K → Finset Ω} {t L : ℕ} (hV : SparseFamily V t L) (S : Finset Ω)
    {C : Finset K} (hC : C.card ≤ L) :
    ∑ a ∈ C, (exposed V S C a).card ≤ S.card + 2 * (t * (C.card - 1)) := by
  set Y := C.biUnion V
  have hVY : ∀ a ∈ C, V a ⊆ Y := fun a ha => subset_biUnion_of_mem V ha
  have h1 := sum_card_eq_sum_count C (exposed V S C) Y
    fun a ha => (inter_subset_left).trans (hVY a ha)
  have h2 := sum_card_eq_sum_count C V Y hVY
  have hpos : ∀ i ∈ Y, 1 ≤ (C.filter fun a => i ∈ V a).card := by
    intro i hi
    obtain ⟨a, ha, hia⟩ := mem_biUnion.mp hi
    exact card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hia⟩⟩
  have h3 : ∑ i ∈ Y, (C.filter fun a => i ∈ exposed V S C a).card ≤
      ∑ i ∈ Y, ((if i ∈ S then 1 else 0) + 2 * ((C.filter fun a => i ∈ V a).card - 1)) :=
    sum_le_sum fun i hi => exposed_count_le V S C i (hpos i hi)
  rw [sum_add_distrib, ← mul_sum] at h3
  have h4 : ∑ i ∈ Y, (if i ∈ S then 1 else 0) ≤ S.card := by
    rw [← card_filter]
    exact card_le_card fun i hi => (mem_filter.mp hi).2
  have h5 : ∑ i ∈ Y, ((C.filter fun a => i ∈ V a).card - 1) + ∑ i ∈ Y, 1 =
      ∑ i ∈ Y, (C.filter fun a => i ∈ V a).card := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i hi => by have := hpos i hi; omega
  have h5' : ∑ i ∈ Y, 1 = Y.card := (card_eq_sum_ones Y).symm
  have h6 := hV C hC
  have hY : Y.card = (C.biUnion V).card := rfl
  omega

theorem exposed_mono {V : K → Finset Ω} {S : Finset Ω} {C C' : Finset K} (h : C ⊆ C')
    (a : K) : exposed V S C a ⊆ exposed V S C' a := by
  intro i hi
  obtain ⟨hia, hrest⟩ := mem_inter.mp hi
  refine mem_inter.mpr ⟨hia, ?_⟩
  rcases mem_union.mp hrest with h' | h'
  · exact mem_union_left _ h'
  · obtain ⟨a', ha', hia'⟩ := mem_biUnion.mp h'
    exact mem_union_right _ (mem_biUnion.mpr ⟨a', erase_subset_erase a h ha', hia'⟩)

theorem exposed_close [Fintype K] {V : K → Finset Ω} {t L : ℕ} (hV : SparseFamily V t L)
    {S : Finset Ω} (hS : S.card < 6 * t * L) :
    ∃ C : Finset K, C.card < L ∧ (∀ a ∈ C, 8 * t ≤ (exposed V S C a).card) ∧
      ∀ a ∉ C, (V a ∩ (S ∪ C.biUnion V)).card < 8 * t := by
  classical
  let F := (univ : Finset (Finset K)).filter fun C =>
    C.card ≤ L ∧ ∀ a ∈ C, 8 * t ≤ (exposed V S C a).card
  have hF : F.Nonempty := ⟨∅, by simp [F]⟩
  obtain ⟨C, hCF, hmax⟩ := exists_max_image F card hF
  obtain ⟨hCL, hCe⟩ := (mem_filter.mp hCF).2
  have hlt : C.card < L := by
    have hm := exposed_mass hV S hCL
    have hlow : C.card * (8 * t) ≤ ∑ a ∈ C, (exposed V S C a).card := by
      rw [← smul_eq_mul, ← sum_const]
      exact sum_le_sum hCe
    have e1 : t * (C.card - 1) ≤ t * C.card := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have e2 : 6 * (t * C.card) < 6 * (t * L) := by
      have : C.card * (8 * t) = 8 * (t * C.card) := by ring
      have : 6 * t * L = 6 * (t * L) := by ring
      omega
    have e3 : t * C.card < t * L := by omega
    exact Nat.lt_of_mul_lt_mul_left e3
  refine ⟨C, hlt, hCe, fun a ha => ?_⟩
  by_contra! hge
  have hins : insert a C ∈ F := by
    refine mem_filter.mpr ⟨mem_univ _, by rw [card_insert_of_notMem ha]; omega, fun a' ha' => ?_⟩
    rcases mem_insert.mp ha' with rfl | ha'
    · have e : exposed V S (insert a' C) a' = V a' ∩ (S ∪ C.biUnion V) := by
        unfold exposed
        rw [erase_insert ha]
      rw [e]
      exact hge
    · exact (hCe a' ha').trans (card_le_card (exposed_mono (subset_insert a C) a'))
  have := hmax _ hins
  rw [card_insert_of_notMem ha] at this
  omega

theorem exists_disjoint_parts {V : K → Finset Ω} {t L : ℕ} (hV : SparseFamily V t L) :
    ∀ C : Finset K, C.card ≤ L → ∃ P : K → Finset Ω,
      (∀ a ∈ C, P a ⊆ V a ∧ (V a).card ≤ (P a).card + 2 * t) ∧
        ∀ a ∈ C, ∀ a' ∈ C, a ≠ a' → Disjoint (P a) (P a') := by
  intro C
  induction C using Finset.strongInduction with
  | H C ih =>
    intro hC
    rcases C.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => ∅, by simp, by simp⟩
    have hm := exposed_mass hV ∅ hC
    obtain ⟨a, ha, hsmall⟩ : ∃ a ∈ C, (exposed V ∅ C a).card ≤ 2 * t := by
      by_contra! hall
      have : ∑ a ∈ C, (2 * t + 1) ≤ ∑ a ∈ C, (exposed V ∅ C a).card :=
        sum_le_sum fun a ha => hall a ha
      rw [sum_const, smul_eq_mul] at this
      rw [card_empty] at hm
      have : t * (C.card - 1) ≤ t * C.card := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have : C.card * (2 * t + 1) = 2 * (t * C.card) + C.card := by ring
      have := hne.card_pos
      omega
    obtain ⟨P', hP', hdisj'⟩ := ih (C.erase a) (erase_ssubset ha)
      ((card_le_card (erase_subset a C)).trans hC)
    let X := (C.erase a).biUnion V
    refine ⟨Function.update P' a (V a \ X), fun a' ha' => ?_, fun a1 ha1 a2 ha2 hne12 => ?_⟩
    · by_cases h : a' = a
      · subst h
        simp only [Function.update_self]
        refine ⟨sdiff_subset, ?_⟩
        have e : exposed V ∅ C a' = V a' ∩ X := by simp [exposed, X]
        rw [e] at hsmall
        have := card_sdiff_add_card_inter (V a') X
        omega
      · rw [Function.update_of_ne h]
        exact hP' a' (mem_erase.mpr ⟨h, ha'⟩)
    · have key : ∀ b ∈ C, b ≠ a → Disjoint (V a \ X) (P' b) := by
        intro b hb hba
        refine disjoint_of_subset_right (hP' b (mem_erase.mpr ⟨hba, hb⟩)).1 ?_
        rw [disjoint_left]
        intro i hi hib
        exact (mem_sdiff.mp hi).2 (mem_biUnion.mpr ⟨b, mem_erase.mpr ⟨hba, hb⟩, hib⟩)
      by_cases h1 : a1 = a
      · subst h1
        rw [Function.update_self, Function.update_of_ne (Ne.symm hne12)]
        exact key a2 ha2 (Ne.symm hne12)
      · by_cases h2 : a2 = a
        · subst h2
          rw [Function.update_self, Function.update_of_ne hne12]
          exact (key a1 ha1 hne12).symm
        · rw [Function.update_of_ne h1, Function.update_of_ne h2]
          exact hdisj' a1 (mem_erase.mpr ⟨h1, ha1⟩) a2 (mem_erase.mpr ⟨h2, ha2⟩) hne12

theorem sum_charge_le {V : K → Finset Ω} {t L m : ℕ} (hV : SparseFamily V t L) {S : Finset Ω}
    {C : Finset K} (hC : C.card ≤ L) (hC2 : 2 ≤ C.card) (hm : 32 * t ≤ m)
    (he : ∀ a ∈ C, 8 * t ≤ (exposed V S C a).card) {P : K → Finset Ω}
    (hP : ∀ a ∈ C, P a ⊆ V a ∧ (V a).card ≤ (P a).card + 2 * t) :
    ∑ a ∈ C, ((V a ∩ S).card + (V a \ P a).card - m) ≤ S.card - m := by
  have hmass := exposed_mass hV S hC
  have hcharge : ∀ a ∈ C, (V a ∩ S).card + (V a \ P a).card ≤ (exposed V S C a).card + 2 * t := by
    intro a ha
    have h1 : (V a ∩ S).card ≤ (exposed V S C a).card :=
      card_le_card fun i hi => mem_inter.mpr ⟨(mem_inter.mp hi).1,
        mem_union_left _ (mem_inter.mp hi).2⟩
    have h2 : (V a \ P a).card + (P a).card = (V a).card := card_sdiff_add_card_eq_card (hP a ha).1
    have := (hP a ha).2
    omega
  by_cases hall : ∀ a ∈ C, (V a ∩ S).card + (V a \ P a).card - m = 0
  · rw [sum_eq_zero hall]
    exact Nat.zero_le _
  push Not at hall
  obtain ⟨a0, ha0, hpos⟩ := hall
  have hrest : ∀ a ∈ C.erase a0,
      (V a ∩ S).card + (V a \ P a).card - m + 8 * t ≤ (exposed V S C a).card := by
    intro a ha
    have ha' := (mem_erase.mp ha).2
    have := hcharge a ha'
    have := he a ha'
    omega
  have hsum := sum_le_sum hrest
  rw [sum_add_distrib, sum_const, smul_eq_mul, card_erase_of_mem ha0] at hsum
  have e1 : (V a0 ∩ S).card + (V a0 \ P a0).card - m +
      ∑ a ∈ C.erase a0, ((V a ∩ S).card + (V a \ P a).card - m) =
      ∑ a ∈ C, ((V a ∩ S).card + (V a \ P a).card - m) :=
    add_sum_erase C (fun a => (V a ∩ S).card + (V a \ P a).card - m) ha0
  have e2 : (exposed V S C a0).card + ∑ a ∈ C.erase a0, (exposed V S C a).card =
      ∑ a ∈ C, (exposed V S C a).card := add_sum_erase C (fun a => (exposed V S C a).card) ha0
  have h0 := hcharge a0 ha0
  have hk : t ≤ t * (C.card - 1) := Nat.le_mul_of_pos_right t (by omega)
  have : (C.card - 1) * (8 * t) = 8 * (t * (C.card - 1)) := by ring
  omega

theorem exists_disjoint_cores [Fintype K] {V : K → Finset Ω} {t L m : ℕ} (hV : SparseFamily V t L)
    (ht : 1 ≤ t) {S : Finset Ω} (hS : S.card < L) (hm : 32 * t ≤ m) :
    ∃ (C : Finset K) (P : K → Finset Ω), C.card < L ∧
      (∀ a ∉ C, (V a ∩ (S ∪ C.biUnion V)).card < 8 * t) ∧ (∀ a ∈ C, P a ⊆ V a) ∧
        (∀ a ∈ C, ∀ a' ∈ C, a ≠ a' → Disjoint (P a) (P a')) ∧
          ∑ a ∈ C, ((V a ∩ S).card + (V a \ P a).card - m) ≤ S.card - m := by
  have hL : L ≤ 6 * t * L := Nat.le_mul_of_pos_left L (by omega)
  obtain ⟨C, hCL, hCe, hout⟩ := exposed_close hV (S := S) (by omega)
  by_cases hC2 : 2 ≤ C.card
  · obtain ⟨P, hP, hdisj⟩ := exists_disjoint_parts hV C hCL.le
    exact ⟨C, P, hCL, hout, fun a ha => (hP a ha).1, hdisj,
      sum_charge_le hV hCL.le hC2 hm hCe hP⟩
  · have hC1 : C.card ≤ 1 := by omega
    refine ⟨C, V, hCL, hout, fun _ _ => subset_rfl, fun a ha a' ha' hne =>
      absurd (card_le_one.mp hC1 a ha a' ha') hne, ?_⟩
    rcases C.eq_empty_or_nonempty with rfl | hne
    · simp
    · obtain ⟨a, rfl⟩ := card_eq_one.mp (le_antisymm hC1 hne.card_pos)
      rw [sum_singleton, sdiff_self, bot_eq_empty, card_empty, add_zero]
      have := card_le_card (inter_subset_right : V a ∩ S ⊆ S)
      omega

end B0113
