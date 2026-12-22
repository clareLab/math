module

public import B0012.Game

@[expose] public section

namespace B0012.Kernel
open Statements Finset

variable {d h : ℕ} {f : CNF} {K : ClauseSet} {A B : Finset Literal} {c : Clause}

def supersets (K : ClauseSet) (A : Finset Literal) := K.filter fun e => A ⊆ e.toFinset

def SupersetBound (d h : ℕ) (K : ClauseSet) :=
  ∀ A, (supersets K A).card ≤ (h+1)^(d-A.card)

def narrow (K : ClauseSet) (d : ℕ) := ∀ c ∈ K, c.length ≤ d

theorem SupersetBound.inserted (ok : SupersetBound d h K) (yes : accept d h K c) :
    SupersetBound d h (insert c K) := by
  intro A
  rw [supersets, filter_insert]
  split
  · rename_i sub
    have lt := yes A (mem_powerset.mpr sub)
    exact (card_insert_le ..).trans lt
  exact ok A

theorem SupersetBound.size (ok : SupersetBound d h K) : K.card ≤ (h+1)^d := by
  simpa [supersets] using ok ∅

theorem SupersetBound.free (ok : SupersetBound d h K) (width : narrow K d)
    (sat : (h+1)^(d-A.card) ≤ (supersets K A).card)
    (small : B.card ≤ h) (away : Disjoint A B) :
    ∃ c ∈ K, Disjoint c.toFinset B := by
  by_contra! no
  have hits (c) (hc : c ∈ supersets K A) : ∃ b ∈ B, b ∈ c.toFinset := by
    obtain ⟨b, hb, hb'⟩ := not_disjoint_iff.mp (no c (mem_filter.mp hc).1)
    exact ⟨b, hb', hb⟩
  have lt : A.card < d := by
    obtain ⟨c, hc⟩ := card_pos.mp ((Nat.pow_pos (by omega : 0 < h+1)).trans_le sat)
    obtain ⟨b, hb, here⟩ := hits c hc
    obtain ⟨mem, sub⟩ := mem_filter.mp hc
    have strict : A ⊂ c.toFinset := ⟨sub, fun back => disjoint_left.mp away (back here) hb⟩
    exact (card_lt_card strict).trans_le ((List.toFinset_card_le _).trans (width c mem))
  have sub : supersets K A ⊆ B.biUnion (fun b => supersets K (insert b A)) := by
    intro c hc
    obtain ⟨b, hb, here⟩ := hits c hc
    obtain ⟨mem, inc⟩ := mem_filter.mp hc
    exact mem_biUnion.mpr ⟨b, hb, mem_filter.mpr ⟨mem, insert_subset_iff.mpr ⟨here, inc⟩⟩⟩
  have each (b) (hb : b ∈ B) :
      (supersets K (insert b A)).card ≤ (h+1)^(d-(A.card+1)) := by
    have fresh : b ∉ A := fun ha => disjoint_left.mp away ha hb
    simpa only [card_insert_of_notMem fresh] using ok (insert b A)
  have size := (card_le_card sub).trans (card_biUnion_le_card_mul B _ _ each)
  have less := Nat.mul_lt_mul_of_pos_right (show B.card < h+1 by omega)
    (Nat.pow_pos (n := d-(A.card+1)) (by omega : 0 < h+1))
  have conflict := (sat.trans size).trans_lt less
  rw [← pow_succ', show d-(A.card+1)+1 = d-A.card by omega] at conflict
  exact lt_irrefl _ conflict

theorem discarded (ok : SupersetBound d h K) (width : narrow K d)
    (skip : ¬ accept d h K c) (small : B.card ≤ h) (away : Disjoint c.toFinset B) :
    ∃ e ∈ K, Disjoint e.toFinset B := by
  unfold accept at skip
  push Not at skip
  obtain ⟨A, sub, sat⟩ := skip
  exact ok.free width sat small (away.mono_left (mem_powerset.mp sub))

theorem nonTautological_iff : NonTautological c ↔ ∃ z, ¬ Holds c z := by
  constructor
  · intro ok
    refine ⟨fun i => decide ((i, false) ∈ c), fun yes => ?_⟩
    obtain ⟨⟨i, s⟩, m, v⟩ := List.any_eq_true.mp yes
    cases s with
    | false => simp [m] at v
    | true => exact ok _ m (by simpa using v)
  rintro ⟨z, no⟩ ⟨i, s⟩ m other
  apply no
  cases e : z i
  · cases s
    · exact List.any_eq_true.mpr ⟨_, m, by simp [e]⟩
    exact List.any_eq_true.mpr ⟨_, other, by simp [e]⟩
  cases s
  · exact List.any_eq_true.mpr ⟨_, other, by simp [e]⟩
  exact List.any_eq_true.mpr ⟨_, m, by simp [e]⟩

structure Represents (d h : ℕ) (f : CNF) (K : ClauseSet) : Prop where
  sub : K ⊆ f.toFinset
  falsifiable : ∀ c ∈ K, ∃ z, ¬ Holds c z
  count : SupersetBound d h K
  replace : ∀ c ∈ f, NonTautological c → ∀ B : Finset Literal, B.card ≤ h →
    Disjoint c.toFinset B → ∃ e ∈ K, Disjoint e.toFinset B

theorem represents (h : ℕ) (width : Width f d) : Represents d h f (pack d h f) := by
  induction f with
  | nil =>
    simp only [pack]
    refine ⟨empty_subset _, by simp, ?_, by simp⟩
    intro A
    simp [supersets]
  | cons c f ih =>
    have old : Width f d := fun e he => width e (List.mem_cons_of_mem _ he)
    have rep := ih old
    have size : narrow (pack d h f) d := fun e he =>
      old e (List.mem_toFinset.mp (rep.sub he))
    rw [pack]
    split
    · rename_i keep
      obtain ⟨l, r⟩ := keep
      refine ⟨by rw [List.toFinset_cons]; exact insert_subset_insert _ rep.sub,
        ?_, rep.count.inserted r, ?_⟩
      · intro e he
        rcases mem_insert.mp he with rfl|a
        · exact nonTautological_iff.mp l
        exact rep.falsifiable e a
      intro e he ok B small away
      rcases List.mem_cons.mp he with rfl|a
      · exact ⟨_, mem_insert_self .., away⟩
      obtain ⟨v, hv, free⟩ := rep.replace e a ok B small away
      exact ⟨v, mem_insert_of_mem hv, free⟩
    rename_i drop
    refine ⟨rep.sub.trans (by rw [List.toFinset_cons]; exact subset_insert ..),
      rep.falsifiable, rep.count, ?_⟩
    intro e he ok B small away
    rcases List.mem_cons.mp he with rfl|a
    · exact discarded rep.count size (fun yes => drop ⟨ok, yes⟩) small away
    exact rep.replace e a ok B small away

end B0012.Kernel
