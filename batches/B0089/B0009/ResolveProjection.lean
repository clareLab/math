module

public import B0009.ProjectionStep

@[expose] public section

open B0009.Statements

namespace B0009.Resolution
open Finset

variable {F G H T U : BlockCNF} {V : Finset Nat} {s : Nat} {A C R : Clause}

theorem erase_to (sub : H ⊆ G) (cap : (blocks G).card ≤ s) : Derive F s G H 0 0 := by
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    by_cases eq : H = G
    · subst H
      exact .idle cap
    obtain ⟨U, hu, away⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨sub, eq⟩)
    have less : H ⊆ G.erase U := by
      intro c hc
      exact mem_erase.mpr ⟨fun h => away (h ▸ hc), sub hc⟩
    have le := (card_le_card (blocks_mono (erase_subset U G))).trans cap
    have first : Derive F s G (G.erase U) 0 0 :=
      Trace.next (.idle cap) (.drop hu) le
    exact first.append (ih _ (erase_ssubset hu) less le)

theorem trim (cover : Covers G H) (cap : (blocks G).card ≤ s) :
    ∃ E, Derive F s G E 0 0 ∧ Tracks E H := by
  classical
  let E := G.filter (fun U => ∃ C ∈ H, U ⊆ C)
  refine ⟨E, erase_to (filter_subset _ _) cap, ?_, uses_iff.mpr ?_⟩
  · intro C hc
    obtain ⟨U, hu, sub⟩ := cover C hc
    exact ⟨U, mem_filter.mpr ⟨hu, C, hc, sub⟩, sub⟩
  · intro U hu l hl
    obtain ⟨C, hc, sub⟩ := (mem_filter.mp hu).2
    exact mem_blocks hc (sub hl)

theorem discharge (h : Need G A C) (cap : V.card ≤ s) (named : Uses V (A ∪ C))
    (store : G ⊆ T) (space : blocks T ⊆ V) (present : R ∈ T) (part : R ⊆ A ∪ C) :
    ∃ E n, Derive F s T E 0 n ∧ n ≤ (R \ C).card ∧ T ⊆ E ∧
      blocks E ⊆ V ∧ Covered E C := by
  suffices ∀ b : Nat, (R \ C).card ≤ b →
      ∃ E n, Derive F s T E 0 n ∧ n ≤ b ∧ T ⊆ E ∧ blocks E ⊆ V ∧ Covered E C from
    this _ le_rfl
  intro b
  induction b generalizing R T with
  | zero =>
    intro bound
    have sub : R ⊆ C := sdiff_eq_empty_iff_subset.mp
      (card_eq_zero.mp (Nat.eq_zero_of_le_zero bound))
    exact ⟨T, 0, .idle ((card_le_card space).trans cap), le_rfl, Subset.refl _, space, R, present,
      sub⟩
  | succ b ih =>
    intro bound
    by_cases sub : R ⊆ C
    · exact ⟨T, 0, .idle ((card_le_card space).trans cap), Nat.zero_le _, Subset.refl _,
        space, R, present, sub⟩
    obtain ⟨l, hl⟩ := nonempty_iff_ne_empty.mpr (mt sdiff_eq_empty_iff_subset.mp sub)
    obtain ⟨inside, absent⟩ := mem_sdiff.mp hl
    have ax := (mem_union.mp (part inside)).resolve_right absent
    obtain ⟨B, hb, anti, le⟩ := h.reason l ax absent
    let Z := R.erase l ∪ B.erase (opposite l)
    have rest : B.erase (opposite l) ⊆ C := by
      intro x hx
      obtain ⟨ne, mem⟩ := mem_erase.mp hx
      exact (mem_insert.mp (le mem)).resolve_left ne
    have inc : Z ⊆ A ∪ C := union_subset ((erase_subset _ _).trans part)
      (rest.trans subset_union_right)
    have clean : ProperClause Z := fun x hx ho => h.clean x (inc hx) (inc ho)
    have fewer : Z \ C ⊆ (R \ C).erase l := by
      intro x hx
      obtain ⟨hz, miss⟩ := mem_sdiff.mp hx
      obtain ⟨ne, mem⟩ := mem_erase.mp ((mem_union.mp hz).resolve_right (mt (@rest x) miss))
      exact mem_erase.mpr ⟨ne, mem_sdiff.mpr ⟨mem, miss⟩⟩
    have decrease := (card_le_card fewer).trans_lt (card_erase_lt_of_mem hl)
    have small : blocks (insert Z T) ⊆ V :=
      insert_vars space (fun x hx => named _ (inc hx))
    have step : Derive F s T (insert Z T) 0 1 :=
      Trace.next (.idle ((card_le_card space).trans cap))
        (.infer (.pivot present (store hb) inside anti clean)) ((card_le_card small).trans cap)
    obtain ⟨E, n, run, hcount, kept, good, goal⟩ :=
      ih (store.trans (subset_insert _ _)) small (mem_insert_self ..) inc (by omega)
    exact ⟨E, 1+n, step.append run, by omega, (subset_insert _ _).trans kept, good, goal⟩

theorem derive_all (cap : V.card ≤ s) (named : Uses V A)
    (base : blocks (insert A G) ⊆ V) (targets : blocks H ⊆ V)
    (reason : ∀ C ∈ H, Covered G C ∨ Need G A C) :
    ∃ E n, Derive F s (insert A G) E 0 n ∧ n ≤ H.card * A.card ∧ insert A G ⊆ E ∧
      blocks E ⊆ V ∧ Covers E H := by
  induction H using Finset.induction_on with
  | empty =>
    exact ⟨_, 0, .idle ((card_le_card base).trans cap), Nat.zero_le _, Subset.refl _, base,
      fun _ h => (notMem_empty _ h).elim⟩
  | @insert C H fresh ih =>
    obtain ⟨T, n, run, hcount, old, space, prev⟩ := ih
      ((blocks_mono (subset_insert _ _)).trans targets) (fun U h => reason U (mem_insert_of_mem h))
    have store : G ⊆ T := (subset_insert _ _).trans old
    rw [card_insert_of_notMem fresh, Nat.succ_mul]
    rcases reason C (mem_insert_self ..) with done | need
    · refine ⟨T, n, run, by omega, old, space, ?_⟩
      intro X hx
      rcases mem_insert.mp hx with rfl | member
      · exact covered_mono done store
      · exact prev _ member
    · have names : Uses V (A ∪ C) := by
        intro l hl
        rcases mem_union.mp hl with ha | hc
        · exact named l ha
        · exact targets (mem_blocks (mem_insert_self ..) hc)
      obtain ⟨E, m, more, le, kept, good, last⟩ := discharge (F := F) need cap names store space
        (old (mem_insert_self ..)) subset_union_left
      have := le.trans (card_le_card (sdiff_subset (s := A) (t := C)))
      refine ⟨E, n+m, run.append more, by omega, old.trans kept, good, ?_⟩
      intro X hx
      rcases mem_insert.mp hx with rfl | member
      · exact last
      · exact covered_mono (prev _ member) kept

theorem download {D E : Family} {read : SubstFn} {J : Finset Nat}
    (tracks : Tracks G (projection D read J)) (ax : A ∈ F) (named : Uses J A)
    (add : ∀ a, Models D a → Sat read a A → Models E a)
    (cap : (blocks G ∪ blocks (projection E read J)).card ≤ s) :
    ∃ T d l, Derive F s G T d l ∧ d ≤ 1 ∧ l ≤ 1 + (projection E read J).card * A.card ∧
      Tracks T (projection E read J) := by
  let H := projection E read J
  let V := blocks G ∪ blocks H
  have start : (blocks G).card ≤ s := (card_le_card subset_union_left).trans cap
  by_cases all : Covers G H
  · obtain ⟨T, erase, done⟩ := trim (F := F) all start
    exact ⟨T, 0, 0, erase, by decide, Nat.zero_le _, done⟩
  unfold Covers at all
  push Not at all
  obtain ⟨C, hc, miss⟩ := all
  have names : Uses V A := (need_of_download tracks.1 named add hc miss).support hc
  have base : blocks (insert A G) ⊆ V := insert_vars subset_union_left names
  have load : Derive F s G (insert A G) 1 1 :=
    Trace.next (.idle start) (.load ax) ((card_le_card base).trans cap)
  have reason (Q : Clause) (hq : Q ∈ H) : Covered G Q ∨ Need G A Q := by
    by_cases yes : Covered G Q
    · exact .inl yes
    · exact .inr (need_of_download tracks.1 named add hq yes)
  obtain ⟨U, n, run, le, _, _, covered⟩ :=
    derive_all (F := F) cap names base subset_union_right reason
  obtain ⟨T, erase, done⟩ := trim (F := F) covered run.last
  exact ⟨T, 1, 1+n, (load.append run).append erase, le_rfl, Nat.add_le_add_left le 1, done⟩

end B0009.Resolution
