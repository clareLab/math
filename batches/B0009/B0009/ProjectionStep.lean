module

public import B0009.ProofSpace
public import Mathlib.Data.Fintype.Pi

@[expose] public section

open B0009.Statements

namespace B0009.Resolution
open Finset

def Uses (V : Finset Nat) (C : Clause) : Prop := ∀ l ∈ C, l.1 ∈ V
def Covered (G : BlockCNF) (C : Clause) : Prop := ∃ U ∈ G, U ⊆ C
def Covers (G H : BlockCNF) : Prop := ∀ C ∈ H, Covered G C
def Tracks (G H : BlockCNF) : Prop := Covers G H ∧ blocks G ⊆ blocks H

variable {G H T : BlockCNF} {A C : Clause} {J V : Finset Nat}
    {D : Family} {read : Readout}

theorem uses_iff : blocks G ⊆ V ↔ ∀ C ∈ G, Uses V C := by
  constructor
  · exact fun h _ hc _ hl => h (mem_blocks hc hl)
  · intro h i hi
    obtain ⟨C, hc, hm⟩ := mem_biUnion.mp hi
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hm
    exact h C hc l hl

theorem insert_vars (h : blocks G ⊆ V) (c : Uses V C) : blocks (insert C G) ⊆ V := by
  apply uses_iff.mpr
  intro U hu
  rcases mem_insert.mp hu with rfl | old
  · exact c
  · exact uses_iff.mp h _ old

theorem blocks_mono (sub : G ⊆ H) : blocks G ⊆ blocks H :=
  uses_iff.mpr (fun _ hc _ hl => mem_blocks (sub hc) hl)

theorem covered_mono (h : Covered G C) (sub : G ⊆ H) : Covered H C := by
  obtain ⟨U, hu, hc⟩ := h
  exact ⟨U, sub hu, hc⟩

theorem covers_subclause (h : Covers G (projection D read J))
    (clean : ProperClause C) (named : Uses J C) (entails : ∀ a, Models D a → Hit read a C) :
    Covered G C := by
  classical
  let choices := C.powerset.filter fun U => ∀ a, Models D a → Hit read a U
  obtain ⟨U, hu, small⟩ := choices.exists_min_image card
    ⟨C, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), entails⟩⟩
  obtain ⟨inc, yes⟩ := mem_filter.mp hu
  have sub := mem_powerset.mp inc
  have prime : Precise D read {U} := by
    refine precise_iff_subclauses.mpr ⟨?_, ?_⟩
    · intro a ha E he
      obtain rfl := mem_singleton.mp he
      exact yes a ha
    · intro E he T lt forced
      obtain rfl := mem_singleton.mp he
      exact (card_lt_card lt).not_ge (small T
        (mem_filter.mpr ⟨mem_powerset.mpr (lt.1.trans sub), forced⟩))
  obtain ⟨Q, hq, le⟩ := h U (mem_projection.mpr
    ⟨fun l hl => named l (sub hl), fun l hl he => clean l (sub hl) (sub he), prime⟩)
  exact ⟨Q, hq, le.trans sub⟩

theorem clause_count (clean : ∀ C ∈ G, ProperClause C) : G.card ≤ 3^(blocks G).card := by
  let code (C : G) (i : ↥(blocks G)) : Option Bool :=
    if (i.val, true) ∈ C.val then some true
    else if (i.val, false) ∈ C.val then some false else none
  have inside (C : G) (i : ↥(blocks G)) (b : Bool) :
      code C i = some b ↔ (i.val, b) ∈ C.val := by
    have h := (proper_iff_disjoint _).mp (clean C C.property) i
    unfold code
    split
    · rename_i ht
      cases b <;> simp [ht, h ht]
    · rename_i hn
      cases b <;> by_cases hf : (i.val, false) ∈ C.val <;> simp [hf, hn]
  have sub (C E : G) (eq : code C = code E) : C.val ⊆ E.val := by
    rintro ⟨i, b⟩ hi
    let j : ↥(blocks G) := ⟨i, mem_blocks C.property hi⟩
    exact (inside E j b).mp (by rw [← eq]; exact (inside C j b).mpr hi)
  have inj : Function.Injective code := fun _ _ e =>
    Subtype.ext (Subset.antisymm (sub _ _ e) (sub _ _ e.symm))
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective code inj

theorem relax_projection {E : Family} (h : Covers G (projection D read J))
    (relax : ∀ a, Models D a → Models E a) : Covers G (projection E read J) := by
  intro C hc
  obtain ⟨named, clean, _⟩ := mem_projection.mp hc
  exact covers_subclause h clean named fun a ha =>
    projection_precise.1 a (relax a ha) C hc

structure Need (G : BlockCNF) (A C : Clause) : Prop where
  clean : ProperClause (A ∪ C)
  reason : ∀ l ∈ A, l ∉ C → ∃ U ∈ G, opposite l ∈ U ∧ U ⊆ insert (opposite l) C

theorem need_of_download {E : Family}
    (h : Covers G (projection D read J)) (named : Uses J A)
    (add : ∀ a, Models D a → Hit read a A → Models E a)
    (hc : C ∈ projection E read J) (new : ¬Covered G C) : Need G A C := by
  obtain ⟨names, clean, _⟩ := mem_projection.mp hc
  have force (a : Assignment) (ha : Models D a) (yes : Hit read a A) : Hit read a C :=
    projection_precise.1 a (add a ha yes) C hc
  have old : ¬∀ a, Models D a → Hit read a C :=
    fun e => new (covers_subclause h clean names e)
  push Not at old
  obtain ⟨a, ha, off⟩ := old
  constructor
  · apply (proper_iff _).mpr
    refine ⟨fun i => read i a, ?_⟩
    intro l hl on
    rcases mem_union.mp hl with left | right
    · exact off (force a ha ⟨l, left, on⟩)
    · exact off ⟨l, right, on⟩
  · intro l hl absent
    have neat : ProperClause (insert (opposite l) C) := by
      intro q hq anti
      rcases mem_insert.mp hq with rfl | inC
      · have : opposite (opposite l) = l := by simp [opposite]
        have ne : l ≠ opposite l := by intro e; have := congrArg Prod.snd e; simp [opposite] at this
        rw [this] at anti
        exact absent ((mem_insert.mp anti).resolve_left ne)
      · rcases mem_insert.mp anti with eq | hit
        · have e : q = l := by simpa [opposite] using congrArg opposite eq
          exact absent (e ▸ inC)
        · exact clean q inC hit
    have use : Uses J (insert (opposite l) C) := by
      intro q hq
      rcases mem_insert.mp hq with rfl | hit
      · exact named l hl
      · exact names q hit
    have ent (x : Assignment) (hx : Models D x) : Hit read x (insert (opposite l) C) := by
      by_cases lit : read l.1 x = l.2
      · obtain ⟨q, hq, on⟩ := force x hx ⟨l, hl, lit⟩
        exact ⟨q, mem_insert_of_mem hq, on⟩
      · exact ⟨opposite l, mem_insert_self .., Bool.eq_not_of_ne lit⟩
    obtain ⟨U, hu, sub⟩ := covers_subclause h neat use ent
    refine ⟨U, hu, ?_, sub⟩
    by_contra miss
    exact new ⟨U, hu, fun q hq =>
      (mem_insert.mp (sub hq)).resolve_left (fun e => miss (e ▸ hq))⟩

theorem Need.support (h : Need G A C) (hc : C ∈ H) : Uses (blocks G ∪ blocks H) A := by
  intro l hl
  by_cases hit : l ∈ C
  · exact mem_union_right _ (mem_blocks hc hit)
  · obtain ⟨U, hu, ho, _⟩ := h.reason l hl hit
    exact mem_union_left _ (mem_blocks (l := opposite l) hu ho)

end B0009.Resolution
