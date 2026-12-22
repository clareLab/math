module

public import B0006.Pebbling

@[expose] public section

namespace B0006
open Finset Statements

def allButTarget (g : Graph) : Assignment := fun i => decide (i ≠ g.target)

structure Invariant (g : Graph) (D : BlockCNF) (O B : Finset Nat) : Prop where
  blocks_sub : blocks D ⊆ O
  sub_blocks : O ⊆ insert g.target (blocks D)
  black_of_pos : ∀ C ∈ D, ∀ i, (i, true) ∈ C → i ∈ B
  hit_test : g.target ∉ B → ∀ C ∈ D, Hit idFunction (allButTarget g) C

def Simulated (g : Graph) (s d : Nat) (D : BlockCNF) : Prop :=
  ∃ O B, PlayWithin g s d O B ∧ Invariant g D O B

variable {g : Graph} {s d l : Nat} {D E X : BlockCNF} {A B C : Clause}

theorem Simulated.mono (h : Simulated g s d D) : Simulated g s (d+1) D :=
  Exists.imp (fun _ ⟨B, hplay, ok⟩ => ⟨B, hplay.mono, ok⟩) h

theorem Simulated.download (h : Simulated g (s+1) d D) (src : A ∈ formula g)
    (hspace : (blocks (insert A D)).card ≤ s) : Simulated g (s+1) (d+1) (insert A D) := by
  obtain ⟨O, B, hplay, ok⟩ := h
  have sub_blocks : O ⊆ insert g.target (blocks (insert A D)) :=
    ok.sub_blocks.trans (insert_subset (mem_insert_self ..)
      ((blocks_mono (subset_insert ..)).trans (subset_insert ..)))
  have cap : (insert g.target (blocks (insert A D))).card ≤ s+1 :=
    (card_insert_le ..).trans (Nat.succ_le_succ hspace)
  rcases mem_insert.mp src with rfl | vertex
  · have sub : O ∪ {g.target} ⊆ insert g.target (blocks (insert {(g.target, false)} D)) :=
      union_subset sub_blocks (singleton_subset_iff.mpr (mem_insert_self ..))
    have step := hplay.addWhite (singleton_subset_iff.mpr g.target_mem)
      ((card_le_card sub).trans cap)
    refine ⟨_, _, step.mono, ?_, sub, ?_, ?_⟩
    · exact insert_vars (ok.blocks_sub.trans subset_union_left) (by simp [Uses])
    · intro U hu i hi
      rcases mem_insert.mp hu with rfl | old
      · simp at hi
      · exact ok.black_of_pos _ old _ hi
    · intro miss U hu
      rcases mem_insert.mp hu with rfl | old
      · exact ⟨_, mem_singleton_self _, by simp [idFunction, allButTarget]⟩
      · exact ok.hit_test miss _ old
  · obtain ⟨v, hv, rfl⟩ := mem_image.mp vertex
    let V := insert v (O ∪ g.parents v)
    have sub : V ⊆ insert g.target (blocks (insert (axiomAt g v) D)) := by
      have inside (q) (hq : q ∈ axiomAt g v) :
          q.1 ∈ insert g.target (blocks (insert (axiomAt g v) D)) :=
        mem_insert_of_mem (mem_blocks (mem_insert_self ..) hq)
      apply insert_subset (inside (v, true) (mem_insert_self ..)) (union_subset sub_blocks ?_)
      exact fun i hi => inside (i, false) (mem_insert_of_mem (mem_image_of_mem _ hi))
    have enough := (card_le_card sub).trans cap
    have white := hplay.addWhite (g.parents_subset v hv)
      ((card_le_card (subset_insert ..)).trans enough)
    have black := white.addBlack hv subset_union_right enough
    refine ⟨V, insert v B, black, ?_, sub, ?_, ?_⟩
    · apply insert_vars (ok.blocks_sub.trans (subset_union_left.trans (subset_insert ..)))
      intro u hu
      rcases mem_insert.mp hu with rfl | pre
      · exact mem_insert_self ..
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp pre
        exact mem_insert_of_mem (mem_union_right _ hi)
    · intro U hu i hi
      rcases mem_insert.mp hu with rfl | old
      · rcases mem_insert.mp hi with eq | pre
        · exact mem_insert.mpr (.inl (congrArg Prod.fst eq))
        · simp at pre
      · exact mem_insert_of_mem (ok.black_of_pos _ old _ hi)
    · intro miss U hu
      rcases mem_insert.mp hu with rfl | old
      · have ne : v ≠ g.target := fun e => miss (mem_insert.mpr (.inl e.symm))
        exact ⟨(v, true), mem_insert_self .., decide_eq_true ne⟩
      · exact ok.hit_test (fun hz => miss (mem_insert_of_mem hz)) _ old

theorem Simulated.resolve {p : Literal} (hp : p ∈ A) (hn : opposite p ∈ B)
    (clean : ProperClause (A.erase p ∪ B.erase (opposite p)))
    (h : Simulated g s d (insert A (insert B X))) :
    Simulated g s d (insert (A.erase p ∪ B.erase (opposite p)) X) := by
  let R := A.erase p ∪ B.erase (opposite p)
  let old := insert A (insert B X)
  let new := insert R X
  obtain ⟨O, K, hplay, ok⟩ := h
  have left : A ∈ old := mem_insert_self ..
  have right : B ∈ old := mem_insert_of_mem (mem_insert_self ..)
  have oldX : X ⊆ old := (subset_insert ..).trans (subset_insert ..)
  have both (U) (hu : U ∈ new) (l : Literal) (hl : l ∈ U) :
      ∃ V ∈ old, l ∈ V := by
    rcases mem_insert.mp hu with rfl | prev
    · rcases mem_union.mp hl with ha | hb
      · exact ⟨_, left, (mem_erase.mp ha).2⟩
      · exact ⟨_, right, (mem_erase.mp hb).2⟩
    · exact ⟨_, oldX prev, hl⟩
  have blocks_sub : blocks new ⊆ O := by
    refine uses_iff.mpr (fun U hu l hl => ?_)
    obtain ⟨V, hv, mem⟩ := both U hu l hl
    exact ok.blocks_sub (mem_blocks hv mem)
  have pos (U) (hu : U ∈ new) (i : Nat) (hi : (i, true) ∈ U) : i ∈ K := by
    obtain ⟨V, hv, mem⟩ := both U hu _ hi
    exact ok.black_of_pos V hv i mem
  have testOK (hz : g.target ∉ K) (U) (hu : U ∈ new) : Hit idFunction (allButTarget g) U := by
    rcases mem_insert.mp hu with rfl | prev
    · exact (Resolve.pivot left right hp hn clean).sound _ (ok.hit_test hz)
    · exact ok.hit_test hz _ (oldX prev)
  have pivot : p.1 ∈ K := by
    cases e : p.2
    · apply ok.black_of_pos _ right
      simpa [opposite, e] using hn
    · apply ok.black_of_pos _ left
      simpa [← e] using hp
  have small : blocks old ⊆ insert p.1 (blocks new) := by
    have inR (l : Literal) (hl : l ∈ R) : l.1 ∈ insert p.1 (blocks new) :=
      mem_insert_of_mem (mem_blocks (mem_insert_self ..) hl)
    refine uses_iff.mpr ?_
    intro U hu l hl
    rcases mem_insert.mp hu with rfl | hu
    · by_cases eq : l = p
      · subst l; exact mem_insert_self ..
      · exact inR _ (mem_union_left _ (mem_erase.mpr ⟨eq, hl⟩))
    rcases mem_insert.mp hu with rfl | prev
    · by_cases eq : l = opposite p
      · subst l; exact mem_insert_self ..
      · exact inR _ (mem_union_right _ (mem_erase.mpr ⟨eq, hl⟩))
    · exact mem_insert_of_mem (mem_blocks (mem_insert_of_mem prev) hl)
  by_cases retain : p.1 ∈ insert g.target (blocks new)
  · refine ⟨O, K, hplay, blocks_sub, ?_, pos, testOK⟩
    exact ok.sub_blocks.trans (insert_subset (mem_insert_self ..)
      (small.trans (insert_subset retain (subset_insert ..))))
  · simp only [mem_insert, not_or] at retain
    refine ⟨_, _, hplay.removeBlack pivot, ?_, ?_, ?_, ?_⟩
    · exact fun i hi => mem_erase.mpr ⟨fun e => retain.2 (e ▸ hi), blocks_sub hi⟩
    · intro i hi
      obtain ⟨ne, mem⟩ := mem_erase.mp hi
      rcases mem_insert.mp (ok.sub_blocks mem) with eq | prev
      · exact mem_insert.mpr (.inl eq)
      · exact mem_insert_of_mem ((mem_insert.mp (small prev)).resolve_left ne)
    · intro U hu i hi
      have used : i ∈ blocks new := mem_blocks hu hi
      exact mem_erase.mpr ⟨fun e => retain.2 (e ▸ used), pos U hu i hi⟩
    · exact fun hz => testOK (fun hk => hz (mem_erase.mpr ⟨Ne.symm retain.1, hk⟩))

theorem simulated_of_derive (run : Derive (formula g) s ∅ D d l) (need : X ⊆ D) :
    Simulated g (s+1) d X := by
  induction run generalizing X with
  | refl =>
    obtain rfl := subset_empty.mp need
    exact ⟨∅, ∅, ⟨0, .start, by simp⟩, by simp [blocks], empty_subset _, by simp, by simp⟩
  | @tail D E d l a b path step hspace ih =>
    cases step with
    | forget _ => exact ih (need.trans (erase_subset ..))
    | @download C hc =>
      by_cases use : C ∈ X
      · have strip : X.erase C ⊆ D := fun _ h =>
          (mem_insert.mp (need (mem_erase.mp h).2)).resolve_left (mem_erase.mp h).1
        have cap := (card_le_card (blocks_mono need)).trans hspace
        have added := (ih strip).download hc (by rwa [insert_erase use])
        rwa [insert_erase use] at added
      · exact (ih (fun _ hx => (mem_insert.mp (need hx)).resolve_left
          (fun e => use (e ▸ hx)))).mono
    | @infer C rule =>
      by_cases use : C ∈ X
      · have strip : X.erase C ⊆ D := fun _ h =>
          (mem_insert.mp (need (mem_erase.mp h).2)).resolve_left (mem_erase.mp h).1
        cases rule with
        | pivot left right hp hn neat =>
          have before := ih (insert_subset left (insert_subset right strip))
          have after := Simulated.resolve hp hn neat before
          rwa [insert_erase use] at after
      · exact ih (fun _ hx => (mem_insert.mp (need hx)).resolve_left (fun e => use (e ▸ hx)))

theorem extract_pebbling (h : Refutation (formula g) s d l) :
    ∃ t, Complete g (s+1) t ∧ t+1 ≤ 4*d := by
  obtain ⟨D, path, last⟩ := h
  obtain ⟨O, K, hplay, ok⟩ := simulated_of_derive path (singleton_subset_iff.mpr last)
  obtain ⟨t, run, hlen⟩ := hplay
  have done : g.target ∈ K := by
    by_contra miss
    obtain ⟨_, mem, _⟩ := ok.hit_test miss _ (mem_singleton_self _)
    contradiction
  have sub : O ⊆ {g.target} := by simpa [blocks] using ok.sub_blocks
  have he := Subset.antisymm sub (singleton_subset_iff.mpr (run.valid.1 done))
  have hk := Subset.antisymm (run.valid.1.trans sub) (singleton_subset_iff.mpr done)
  rw [he, hk] at run hlen
  refine ⟨t, run, ?_⟩
  simp only [card_singleton] at hlen
  omega

end B0006
