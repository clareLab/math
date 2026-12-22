module

public import B0006.Precise
public import B0006.Representatives
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace B0006
open Finset Statements

structure Partition (β : Type) where
  blockOf : Nat → β
  block : β → Finset Nat
  mem : ∀ i b, i ∈ block b ↔ blockOf i = b

def fanout (r M : Nat) := 1 + M + M * 2^r

abbrev branches (k M : Nat) := fanout (k+1) M

namespace Partition

variable {β : Type} [DecidableEq β] (d : Partition β)

def support (t : Term) := t.image (fun l => d.blockOf l.1)

theorem support_le (t : Term) : (d.support t).card ≤ t.card := card_image_le

def Agrees (a : Assignment) (S : Finset β) (t : Term) : Prop :=
  ∀ l ∈ t, d.blockOf l.1 ∈ S → a l.1 = l.2

def Witness (k M : Nat) (D : Finset Term) (a : Assignment) (P R : Finset β) : Prop :=
  ∃ base : Finset β, base.card ≤ k ∧ base ⊆ P ∪ R ∧
    ∀ used : Finset β, used.card ≤ M →
      ∃ t ∈ D, Consistent t ∧ d.Agrees a (base ∩ P) t ∧
        ∀ b ∈ d.support t, b ∈ used → b ∈ base

variable {d} {D E : Finset Term} {k M : Nat} {a : Assignment} {P R : Finset β}

theorem Witness.mono (h : d.Witness k M D a P R) (sub : D ⊆ E) : d.Witness k M E a P R := by
  obtain ⟨base, cap, inside, pick⟩ := h
  refine ⟨base, cap, inside, fun used le => ?_⟩
  obtain ⟨t, ht, ok⟩ := pick used le
  exact ⟨t, sub ht, ok⟩

theorem witness_of_term {t : Term} (ht : t ∈ D) (hw : t.card ≤ k) (clean : Consistent t)
    (same : d.Agrees a P t) (inside : d.support t ⊆ P ∪ R) : d.Witness k M D a P R :=
  ⟨d.support t, (d.support_le _).trans hw, inside, fun _ _ =>
    ⟨t, ht, clean, fun l h hi => same l h (mem_inter.mp hi).2, fun _ h _ => h⟩⟩

variable (d)

def Covers (k M : Nat) (D : Finset Term) (F G : Finset β) (H : Finset (Finset β)) : Prop :=
  ∀ (a : Assignment) (P R : Finset β), F ⊆ P → G ⊆ P →
    (∀ U ∈ H, U ⊆ P ∨ ∃ b ∈ U, b ∈ R ∧ b ∉ P) →
    (∀ t ∈ D, d.Agrees a F t) → Holds a D → d.Witness k M D a P R

theorem covers_base {F : Finset β} (width : ∀ t ∈ D, t.card ≤ k)
    (clean : ∀ t ∈ D, Consistent t) (short : ∀ t ∈ D, (d.support t \ F).card ≤ 1) :
    d.Covers k M D F ∅ {D.biUnion fun t => d.support t \ F} := by
  intro a P R keep _ hU agree hD
  rcases hU _ (mem_singleton_self _) with all | ⟨b, hb, privateBlock, outside⟩
  · obtain ⟨t, ht, ok⟩ := hD
    refine witness_of_term ht (width t ht) (clean t ht) (fun l hl _ => ok l hl) ?_
    intro x hx
    by_cases h : x ∈ F
    · exact mem_union_left _ (keep h)
    · exact mem_union_left _ (all (mem_biUnion.mpr ⟨t, ht, mem_sdiff.mpr ⟨hx, h⟩⟩))
  · obtain ⟨t, ht, tail⟩ := mem_biUnion.mp hb
    have one (x : β) (hx : x ∈ d.support t) (h : x ∉ F) : x = b :=
      card_le_one.mp (short t ht) x (mem_sdiff.mpr ⟨hx, h⟩) b tail
    refine witness_of_term ht (width t ht) (clean t ht) ?_ ?_
    · intro l hl hp
      apply agree t ht l hl
      by_contra miss
      exact outside (one _ (mem_image_of_mem _ hl) miss ▸ hp)
    · intro x hx
      by_cases h : x ∈ F
      · exact mem_union_left _ (keep h)
      · rw [one x hx h]
        exact mem_union_right _ privateBlock

abbrev Pattern (β : Type) := Σ _ : β, Finset Nat

def restrictTo (D : Finset Term) (j : Pattern β) : Finset Term :=
  D.filter fun t => j.1 ∈ d.support t ∧
    ∀ l ∈ t, d.blockOf l.1 = j.1 → decide (l.1 ∈ j.2) = l.2

theorem exists_covers {r : Nat} (small : ∀ b, (d.block b).card ≤ r) (M j : Nat)
    (F : Finset β) (D : Finset Term) (width : ∀ t ∈ D, t.card ≤ k)
    (clean : ∀ t ∈ D, Consistent t) (depth : F.card + j ≤ k)
    (remaining : ∀ t ∈ D, (d.support t \ F).card ≤ j+1) :
    ∃ G H, G.card + H.card ≤ (fanout r M)^j ∧ d.Covers k M D F G H := by
  classical
  induction j generalizing F D with
  | zero =>
    exact ⟨_, _, by simp, d.covers_base width clean remaining⟩
  | succ j ih =>
    by_cases flexible : ∀ used : Finset β, used.card ≤ M →
        ∃ t ∈ D, ∀ b ∈ d.support t, b ∈ used → b ∈ F
    · refine ⟨∅, ∅, by simp, ?_⟩
      intro a P R keep _ _ agree _
      refine ⟨F, by omega, keep.trans subset_union_left, fun used le => ?_⟩
      obtain ⟨t, ht, avoid⟩ := flexible used le
      exact ⟨t, ht, clean t ht, fun l hl hi => agree t ht l hl (mem_inter.mp hi).1, avoid⟩
    push Not at flexible
    obtain ⟨T, cap, hit⟩ := flexible
    let J : Finset (Pattern β) := (T \ F).sigma fun b => (d.block b).powerset
    have count : J.card ≤ M * 2^r := by
      unfold J
      rw [card_sigma]
      refine le_trans (sum_le_card_nsmul _ _ (2^r) ?_) ?_
      · intro b _
        rw [card_powerset]
        exact Nat.pow_le_pow_right (by decide) (small _)
      · simpa using Nat.mul_le_mul_right (2^r) ((card_le_card sdiff_subset).trans cap)
    let F' (u : J) := insert u.val.1 F
    let D' (u : J) := d.restrictTo D u.val
    have descend (u : J) : ∃ G H, G.card + H.card ≤ (fanout r M)^j ∧
        d.Covers k M (D' u) (F' u) G H := by
      apply ih
      · exact fun t ht => width t (mem_filter.mp ht).1
      · exact fun t ht => clean t (mem_filter.mp ht).1
      · have := card_insert_le u.val.1 F
        unfold F'
        omega
      · intro t ht
        obtain ⟨old, has, _⟩ := mem_filter.mp ht
        have := remaining t old
        have present := (mem_sdiff.mp (mem_sigma.mp u.property).1).2
        unfold F'
        rw [sdiff_insert, card_erase_of_mem (mem_sdiff.mpr ⟨has, present⟩)]
        omega
    choose G H ok using descend
    let G₀ := T ∪ univ.biUnion G
    let H₀ := univ.biUnion H
    refine ⟨G₀, H₀, ?_, ?_⟩
    · have h₁ := (card_union_le T (univ.biUnion G)).trans
        (Nat.add_le_add_left card_biUnion_le _)
      have h₂ : H₀.card ≤ ∑ u, (H u).card := card_biUnion_le
      have total : (∑ u, (G u).card) + (∑ u, (H u).card) ≤
          (M * 2^r) * (fanout r M)^j := by
        rw [← sum_add_distrib]
        have h := sum_le_card_nsmul (univ : Finset J)
          (fun u => (G u).card + (H u).card) ((fanout r M)^j) (fun u _ => (ok u).1)
        simp at h
        exact h.trans (Nat.mul_le_mul_right _ count)
      have pos : 1 ≤ (fanout r M)^j := Nat.one_le_pow _ _ (by unfold fanout; omega)
      have h₃ := Nat.mul_le_mul_left M pos
      rw [pow_succ']
      unfold fanout at *
      rw [Nat.add_mul, Nat.add_mul]
      unfold G₀
      omega
    · intro a P R fixed root matchable agree hD
      obtain ⟨t, ht, sat⟩ := hD
      obtain ⟨b, hb, hT, fresh⟩ := hit t ht
      let S := (d.block b).filter (fun x => a x)
      let u : J := ⟨⟨b, S⟩, mem_sigma.mpr ⟨mem_sdiff.mpr ⟨hT, fresh⟩,
        mem_powerset.mpr (filter_subset _ _)⟩⟩
      have pattern (l : Literal) (e : d.blockOf l.1 = b) : decide (l.1 ∈ S) = a l.1 := by
        simp [S, (d.mem _ _).mpr e]
      have chosen : t ∈ D' u := by
        refine mem_filter.mpr ⟨ht, hb, ?_⟩
        intro l hl e
        exact (pattern l e).trans (sat l hl)
      apply Witness.mono ((ok u).2 a P R ?_ ?_ ?_ ?_ ⟨t, chosen, sat⟩) (filter_subset _ _)
      · exact insert_subset (root (mem_union_left _ hT)) fixed
      · exact fun x hx => root (mem_union_right _ (mem_biUnion.mpr ⟨u, mem_univ _, hx⟩))
      · exact fun U hu => matchable U (mem_biUnion.mpr ⟨u, mem_univ _, hu⟩)
      · intro z hz l hl hmem
        obtain ⟨old, _, hpat⟩ := mem_filter.mp hz
        rcases mem_insert.mp hmem with e | hf
        · exact (pattern l e).symm.trans (hpat l hl e)
        · exact agree z old l hl hf

end Partition
end B0006
