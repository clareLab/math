module

public import B0009.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

open B0009.Statements

namespace B0009
open Finset

abbrev SubstFn := Nat → Assignment → Bool

def Sat (read : SubstFn) (a : Assignment) (C : Finset Literal) : Prop :=
  ∃ l ∈ C, read l.1 a = l.2

def Implies (D : Family) (read : SubstFn) (G : BlockCNF) : Prop :=
  ∀ a, Models D a → ∀ C ∈ G, Sat read a C

def Precise (D : Family) (read : SubstFn) (G : BlockCNF) : Prop :=
  Implies D read G ∧ ∀ C ∈ G, ∀ l ∈ C,
    ¬ Implies D read (insert (C.erase l) (G.erase C))

def UniquelySatisfied (D : Family) (read : SubstFn) (C : Finset Literal) (l : Literal) : Prop :=
  ∃ a, Models D a ∧ read l.1 a = l.2 ∧ ∀ q ∈ C, q ≠ l → read q.1 a ≠ q.2

def blocks (G : BlockCNF) : Finset Nat := G.biUnion fun C => C.image Prod.fst

variable {D : Family} {read : SubstFn} {G : BlockCNF} {C : Finset Literal} {l : Literal}

theorem proper_iff (C : Finset Literal) :
    ProperClause C ↔ ∃ v : Assignment, ∀ l ∈ C, v l.1 ≠ l.2 := by
  rw [show ProperClause C = (∀ l ∈ C, opposite l ∉ C) from rfl, ← consistent_iff_no_opposite]
  constructor
  · rintro ⟨a, yes⟩
    exact ⟨fun i => !a i, fun l hl => by simp [yes l hl]⟩
  · rintro ⟨v, no⟩
    refine ⟨fun i => !v i, fun l hl => ?_⟩
    simp [Bool.eq_not_of_ne (no l hl)]

theorem proper_iff_disjoint (C : Finset Literal) :
    ProperClause C ↔ ∀ b, (b, true) ∈ C → (b, false) ∉ C := by
  refine ⟨fun h b => h (b, true), ?_⟩
  rintro h ⟨b, _|_⟩ hb
  · exact fun hn => h b hn hb
  · exact h b hb

theorem deletion_iff (h : Implies D read G) (hc : C ∈ G) (_hl : l ∈ C) :
    ¬ Implies D read (insert (C.erase l) (G.erase C)) ↔ UniquelySatisfied D read C l := by
  constructor
  · intro no
    unfold Implies at no
    push Not at no
    obtain ⟨a, ha, U, hu, fail⟩ := no
    rcases mem_insert.mp hu with rfl | other
    · have off (q : Literal) (hq : q ∈ C) (ne : q ≠ l) : read q.1 a ≠ q.2 :=
        fun e => fail ⟨q, mem_erase.mpr ⟨ne, hq⟩, e⟩
      obtain ⟨q, hq, on⟩ := h a ha C hc
      have e : q = l := by_contradiction fun ne => off q hq ne on
      exact ⟨a, ha, e ▸ on, off⟩
    · exact (fail (h a ha U (mem_erase.mp other).2)).elim
  · rintro ⟨a, ha, _, off⟩ strengthened
    obtain ⟨q, hq, on⟩ := strengthened a ha _ (mem_insert_self ..)
    exact off q (mem_erase.mp hq).2 (mem_erase.mp hq).1 on

theorem precise_iff :
    Precise D read G ↔ Implies D read G ∧ ∀ C ∈ G, ∀ l ∈ C, UniquelySatisfied D read C l := by
  refine and_congr_right (fun h => ?_)
  exact ⟨fun del C hc l hl => (deletion_iff h hc hl).mp (del C hc l hl),
    fun priv C hc l hl => (deletion_iff h hc hl).mpr (priv C hc l hl)⟩

theorem precise_iff_subclauses :
    Precise D read G ↔ Implies D read G ∧
      ∀ C ∈ G, ∀ U, U ⊂ C → ¬ ∀ a, Models D a → Sat read a U := by
  rw [precise_iff]
  refine and_congr_right fun h => ⟨?_, ?_⟩
  · intro priv C hc U hu implied
    obtain ⟨l, hl, fresh⟩ := exists_of_ssubset hu
    obtain ⟨a, ha, _, off⟩ := priv C hc l hl
    obtain ⟨q, hq, on⟩ := implied a ha
    exact off q (hu.1 hq) (fun e => fresh (e ▸ hq)) on
  · intro strict C hc l hl
    apply (deletion_iff h hc hl).mp
    exact fun strong => strict C hc _ (erase_ssubset hl) fun a ha =>
      strong a ha _ (mem_insert_self ..)

theorem Precise.pair (h : Precise D read G) (hc : C ∈ G) (hl : l ∈ C)
    (anti : opposite l ∈ C) : C = {l, opposite l} := by
  apply Subset.antisymm _ (insert_subset hl (singleton_subset_iff.mpr anti))
  intro q hq
  by_contra miss
  simp only [mem_insert, mem_singleton, not_or] at miss
  obtain ⟨a, _, _, off⟩ := (precise_iff.mp h).2 C hc q hq
  have wrong := off l hl (Ne.symm miss.1)
  exact off _ anti (Ne.symm miss.2) (Bool.eq_not_of_ne wrong)

def Flippable (D : Family) (read : SubstFn) (G : BlockCNF) (b : Nat) : Prop :=
  ∀ a, Models D a → ∃ x, Models D x ∧ ∀ j ∈ blocks G,
    read j x = if j = b then !read j a else read j a

theorem mem_blocks (hc : C ∈ G) (hl : l ∈ C) : l.1 ∈ blocks G :=
  mem_biUnion.mpr ⟨C, hc, mem_image_of_mem _ hl⟩

theorem Precise.flippable_pair (h : Precise D read G) (hc : C ∈ G) (hl : l ∈ C)
    (flip : Flippable D read G l.1) : C = {l, opposite l} := by
  apply h.pair hc hl
  obtain ⟨a, ha, on, off⟩ := (precise_iff.mp h).2 C hc l hl
  obtain ⟨x, hx, eq⟩ := flip a ha
  obtain ⟨q, hq, yes⟩ := h.1 x hx C hc
  rw [eq _ (mem_blocks hc hq)] at yes
  split at yes
  · rename_i e
    rw [e, on] at yes
    have same : q = opposite l := Prod.ext e yes.symm
    exact same ▸ hq
  · rename_i ne
    exact (off q hq (fun e => ne (congrArg Prod.fst e)) yes).elim

theorem Precise.essential (h : Precise D read G) (clean : ∀ C ∈ G, ProperClause C)
    (b : Nat) (hb : b ∈ blocks G) : ¬ Flippable D read G b := by
  obtain ⟨C, hc, inside⟩ := mem_biUnion.mp hb
  obtain ⟨l, hl, rfl⟩ := mem_image.mp inside
  intro flip
  exact clean C hc l hl (by rw [h.flippable_pair hc hl flip]; simp)

end B0009
