module

public import B0013.Core
public import B0013.Failed

@[expose] public section

namespace B0013
open Statements Finset

variable {X : Finset ℕ} {q : Block} {a : Assignment} {K : ClauseSet}
  {c : Clause} {d k : ℕ}

theorem last_obstruction (width : ∀ c ∈ K, c.length ≤ d) (bad : Lose K [q] a) :
    ∃ R ⊆ K, Lose R [q] a ∧ (outsideVars q.2 R).card ≤ radius q.2.card d := by
  classical
  obtain ⟨u, no⟩ := bad
  let b := put a q.1 u
  have stuck : ¬ Completes K.toList q.2 b := by
    rintro ⟨v, ag, yes⟩
    have eq : step a q u v = v := by
      funext i
      by_cases inside : i ∈ q.2
      · simp [step, put, inside]
      exact (show put b q.2 v i = b i from ite_eq_right inside).trans (ag i inside)
    have h : Falsified K (step a q u v) := no v
    rw [eq, ← Finset.toList_toFinset K] at h
    exact (falsified_iff _ _).mp h yes
  obtain ⟨R, core⟩ := obstruction stuck
  have w : Width K.toList d := fun c h => width c (mem_toList.mp h)
  refine ⟨R, fun _ h => mem_toList.mp (core.mem _ h), ⟨u, fun v => ?_⟩, core.sharp w⟩
  obtain ⟨c, hc, miss⟩ := core.impossible (step a q u v)
  refine ⟨c, hc, fun sat => ?_⟩
  obtain ⟨l, hl, e⟩ := List.any_eq_true.mp sat
  by_cases inside : l.1 ∈ q.2
  · exact miss (List.any_eq_true.mpr ⟨l, mem_inner.mpr ⟨hl, inside⟩, e⟩)
  have old := core.active _ hc _ hl inside
  exact old (by simpa [step, put, b, inside] using beq_iff_eq.mp e)

structure Critical (X : Finset ℕ) (q : Block) (K : ClauseSet) (a : Assignment) : Prop where
  bad : Fails X q K a
  minimal : ∀ c ∈ K, ∃ x, ¬ Lose (K.erase c) [q] (put a X x)

theorem Critical.dead (h : Critical X q K a) (c : Clause) (hc : c ∈ K) :
    ∃ z, ¬ Holds c z ∧ AgreeOff (· ∈ remaining X q) a z := by
  obtain ⟨x, yes⟩ := h.minimal c hc
  obtain ⟨z, eq, miss⟩ := witness (h.bad x) yes
  refine ⟨z, miss, fun i hi => ?_⟩
  simp only [remaining, mem_union, not_or] at hi
  simpa only [put, hi.1, ↓reduceIte] using eq i hi.2

theorem Critical.touches (h : Critical X q K a) (many : 1 < K.card)
    (c : Clause) (hc : c ∈ K) : ∃ l ∈ c, l.1 ∈ X ∪ q.2 := by
  by_contra! no
  obtain ⟨z, miss, off⟩ := h.dead c hc
  have pos : 0 < (K.erase c).card := by have := card_erase_add_one hc; omega
  obtain ⟨e, mem⟩ := card_pos.mp pos
  obtain ⟨ne, he⟩ := mem_erase.mp mem
  obtain ⟨x, wins⟩ := h.minimal e he
  refine wins ⟨z, fun v => ⟨c, mem_erase.mpr ⟨ne.symm, hc⟩, ?_⟩⟩
  intro good
  obtain ⟨l, hl, hit⟩ := List.any_eq_true.mp good
  have out := no l hl
  simp only [mem_union, not_or] at out
  have e : step (put a X x) q z v l.1 = z l.1 := by
    by_cases inside : l.1 ∈ q.1
    · simp [step, put, out.2, inside]
    have old := off l.1 (by simp [remaining, scope, inside, out.1, out.2])
    simp [step, put, inside, out.1, out.2, old]
  exact miss (List.any_eq_true.mpr ⟨l, hl, by rw [e] at hit; exact hit⟩)

def mixed (X : Finset ℕ) (q : Block) (K : ClauseSet) :=
  K.filter fun c => (outer (remaining X q) c).Nonempty

theorem Critical.exists_blockers (h : Critical X q K a) (width : ∀ c ∈ K, c.length ≤ d)
    (cap : (X ∪ q.2).card ≤ k) :
    ∃ B : Clause → Finset Literal,
      (∀ c ∈ K, (B c).card ≤ (k + radius q.2.card d)*2) ∧
      (∀ c ∈ K, Disjoint (front (∅, X) [q] c) (B c)) ∧
      (∀ c ∈ K, ∀ e ∈ K, e ≠ c → ∃ l ∈ B c, l ∈ front (∅, X) [q] e) := by
  classical
  choose! x wins using h.minimal
  choose R sub loss tiny using (fun c => last_obstruction width (h.bad (x c)))
  refine ⟨fun c => blockers (∅, X) [q] (R c) c, ?_, ?_, ?_⟩
  · intro c _
    have inc : base (∅, X) [q] (R c) ⊆ (X ∪ q.2) ∪ outsideVars q.2 (R c) := by
      intro i hi
      rcases mem_union.mp hi with first | mem
      · exact mem_union_left _ (by simpa [exist] using first)
      by_cases last : i ∈ q.2
      · exact mem_union_left _ (mem_union_right _ last)
      obtain ⟨e, he, hit⟩ := mem_biUnion.mp mem
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hit)
      exact mem_union_right _ (mem_biUnion.mpr ⟨e, he, mem_outer.mpr ⟨l, hl, last, rfl⟩⟩)
    apply (card_le_card sdiff_subset).trans
    rw [card_product, card_univ, Fintype.card_bool]
    exact Nat.mul_le_mul_right _ ((card_le_card inc).trans
      ((card_union_le ..).trans (Nat.add_le_add cap (tiny c))))
  · exact fun _ _ => disjoint_left.mpr fun _ m v => (mem_sdiff.mp v).2 m
  have eq : put a ∅ a = a := by funext i; simp [put]
  intro c hc
  apply exists_blocker (p := (∅, X)) (ps := [q]) (a := a) (x := x c) (y := a) (sub c)
  · rw [step, eq]
    exact loss c
  · rw [step, eq]
    exact wins c hc
  · rw [eq]
    exact h.dead

theorem group_bound (h : Critical X q K a) (width : ∀ c ∈ K, c.length ≤ d)
    (cap : (X ∪ q.2).card ≤ k) (l : Literal) :
    ((mixed X q K).filter (fun c => l ∈ front (∅, X) [q] c)).card ≤
      ((k + radius q.2.card d)*2 + 1)^(d-2) := by
  classical
  let A := front (∅, X) [q]
  let J := (mixed X q K).filter fun c => l ∈ A c
  have sub : J ⊆ K := (filter_subset _ _).trans (filter_subset _ _)
  obtain ⟨B, small, own, cross⟩ := h.exists_blockers width cap
  refine card_le_pow_of_cross J (fun c => (A c).erase l) B _ _ ?_
    (fun c hc => small c (sub hc)) (fun c hc => (own c (sub hc)).mono_left (erase_subset ..)) ?_
  · intro c hc
    obtain ⟨mem, hit⟩ := mem_filter.mp hc
    obtain ⟨old, i, hi⟩ := mem_filter.mp mem
    obtain ⟨v, hv, out, _⟩ := mem_outer.mp hi
    have strict : A c ⊂ c.toFinset :=
      ⟨filter_subset _ _, fun all => out (mem_filter.mp (all (List.mem_toFinset.mpr hv))).2⟩
    have one := (card_lt_card strict).trans_le ((List.toFinset_card_le _).trans (width c old))
    have two := card_erase_add_one (show l ∈ A c from hit)
    omega
  intro c hc e he ne
  obtain ⟨v, m, vh⟩ := cross c (sub hc) e (sub he) ne
  have avoid := disjoint_left.mp (own c (sub hc)) (mem_filter.mp hc).2
  exact ⟨v, m, mem_erase.mpr ⟨fun eq => avoid (eq ▸ m), vh⟩⟩

def outerRadius (k b d : ℕ) :=
  (1 + k*2 * ((k + radius b d)*2 + 1)^(d-2)) * d

theorem Critical.card_outsideVars_le (h : Critical X q K a) (width : ∀ c ∈ K, c.length ≤ d)
    (cap : (X ∪ q.2).card ≤ k) :
    (outsideVars (remaining X q) K).card ≤ outerRadius k q.2.card d := by
  let V := remaining X q
  let S := mixed X q K
  let names := (X ∪ q.2) ×ˢ (univ : Finset Bool)
  let row (l : Literal) := S.filter fun c => l ∈ front (∅, X) [q] c
  have count : S.card ≤ 1 + k*2 * ((k + radius q.2.card d)*2 + 1)^(d-2) := by
    by_cases many : 1 < K.card
    · have sub : S ⊆ names.biUnion row := by
        intro c hc
        obtain ⟨l, hl, e⟩ := h.touches many c (mem_filter.mp hc).1
        have active : l.1 ∈ X ∪ scope [q] := by
          rcases mem_union.mp e with m|m
          · exact mem_union_left _ m
          exact mem_union_right _ (mem_union_right _ (mem_union_left _ m))
        exact mem_biUnion.mpr ⟨l, mem_product.mpr ⟨e, mem_univ _⟩,
          mem_filter.mpr ⟨hc, mem_filter.mpr ⟨List.mem_toFinset.mpr hl, active⟩⟩⟩
      have hcard := (card_le_card sub).trans
        (card_biUnion_le_card_mul names row _ (fun l _ => group_bound h width cap l))
      have few : names.card ≤ k*2 := by
        rw [show names = _ ×ˢ _ from rfl, card_product, card_univ, Fintype.card_bool]
        exact Nat.mul_le_mul_right _ cap
      exact hcard.trans ((Nat.mul_le_mul_right _ few).trans (Nat.le_add_left ..))
    have small : S.card ≤ K.card := card_filter_le _ _
    omega
  have sub : outsideVars V K ⊆ outsideVars V S := by
    intro i hi
    obtain ⟨c, hc, m⟩ := mem_biUnion.mp hi
    exact mem_biUnion.mpr ⟨c, mem_filter.mpr ⟨hc, ⟨i, m⟩⟩, m⟩
  apply (card_le_card sub).trans
  refine (card_biUnion_le_card_mul S (outer V) d ?_).trans (Nat.mul_le_mul_right _ count)
  intro c hc
  apply (List.toFinset_card_le _).trans
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (width c (mem_filter.mp hc).1)

theorem fails_on_subcube {f : CNF} (width : Width f d) (cap : (X ∪ q.2).card ≤ k)
    (bad : Fails X q f.toFinset a) :
    ∃ I ⊆ vars f.toFinset, Disjoint I (remaining X q) ∧ I.card ≤ outerRadius k q.2.card d ∧
      ∀ b : Assignment, (∀ i ∈ I, b i = a i) → Fails X q f.toFinset b := by
  classical
  let family := f.toFinset.powerset.filter fun R => Fails X q R a
  obtain ⟨K, hK, mini⟩ := exists_min_image family Finset.card ⟨f.toFinset, by simp [family, bad]⟩
  obtain ⟨sub, loss⟩ := mem_filter.mp hK
  have subK := mem_powerset.mp sub
  have core : Critical X q K a := by
    refine ⟨loss, fun c hc => ?_⟩
    by_contra! no
    have m : K.erase c ∈ family :=
      mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset ..).trans subK), no⟩
    exact (not_le_of_gt (card_lt_card (erase_ssubset hc))) (mini _ m)
  have w : ∀ c ∈ K, c.length ≤ d := fun c h => width c (List.mem_toFinset.mp (subK h))
  have hout (i) (hi : i ∈ outsideVars (remaining X q) K) :
      i ∈ vars f.toFinset ∧ i ∉ remaining X q := by
    obtain ⟨c, hc, m⟩ := mem_biUnion.mp hi
    obtain ⟨l, hl, out, rfl⟩ := mem_outer.mp m
    exact ⟨mem_vars (subK hc) hl, out⟩
  refine ⟨_, fun i hi => (hout i hi).1, disjoint_left.mpr (fun i hi => (hout i hi).2),
    core.card_outsideVars_le w cap, fun b hb x => ?_⟩
  apply monotone subK
  apply (outside (K := K) (ps := [q]) (a := put a X x) _).mp (loss x)
  intro i hi out
  by_cases inside : i ∈ X
  · simp [put, inside]
  obtain ⟨c, hc, hit⟩ := mem_biUnion.mp hi
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hit)
  have eq := hb l.1 (mem_biUnion.mpr ⟨c, hc, mem_outer.mpr
    ⟨l, hl, by simp [remaining, inside, out], rfl⟩⟩)
  simp [put, inside, eq]

end B0013
