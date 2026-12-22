module

public import B0027.Tuples

@[expose] public section

namespace B0027
open Finset B0023 B0023.Statements B0027.Statements

theorem of_strong {I Z H : Type} [Fintype I] [Fintype H] [DecidableEq H] [LinearOrder Z]
    {k : ℕ} (C : StrongScheme I H k) (test : Z → H → Prop) :
    Nonempty (StrongCompression I test k) := by
  classical
  let excluded (s : Sample I Z) (i : I) := univ.filter fun x => ∃ z ∈ s i, ¬ test z x
  have possible {s : Sample I Z} (h : ∃ a, Agrees test s a) : Possible (excluded s) := by
    obtain ⟨a, yes⟩ := h
    intro i
    refine ⟨a i, fun e => ?_⟩
    obtain ⟨z, hz, no⟩ := (mem_filter.mp e).2
    exact no (yes i z hz)
  let wit (s : Sample I Z) (i : I) (x : H) := (s i).filter fun z => ¬ test z x
  have excluded_iff (s : Sample I Z) (i : I) (x : H) : x ∈ excluded s i ↔ (wit s i x).Nonempty := by
    constructor
    · intro e
      obtain ⟨z, hz, no⟩ := (mem_filter.mp e).2
      exact ⟨z, mem_filter.mpr ⟨hz, no⟩⟩
    · rintro ⟨z, hz⟩
      exact mem_filter.mpr ⟨mem_univ _, z, (mem_filter.mp hz).1, (mem_filter.mp hz).2⟩
  let pick (s : Sample I Z) (i : I) (x : H) : Finset Z :=
    if e : (wit s i x).Nonempty then {(wit s i x).min' e} else ∅
  have pick_of {s : Sample I Z} {i : I} {x : H} (e : (wit s i x).Nonempty) :
      pick s i x = {(wit s i x).min' e} := dite_eq_left e
  have pick_none {s : Sample I Z} {i : I} {x : H} (e : ¬ (wit s i x).Nonempty) :
      pick s i x = ∅ := dite_eq_right e
  have pick_sub {s : Sample I Z} {i : I} {x : H} {z : Z} (hz : z ∈ pick s i x) :
      z ∈ wit s i x := by
    by_cases e : (wit s i x).Nonempty
    · rw [pick_of e, mem_singleton] at hz
      exact hz ▸ min'_mem _ e
    · rw [pick_none e] at hz
      exact absurd hz (notMem_empty z)
  let keepSet (s : Sample I Z) (i : I) := (C.keep (excluded s) i).biUnion (pick s i)
  have least {s : Sample I Z} (h : ∃ a, Agrees test s a) {i : I} {x : H}
      (hx : x ∈ C.keep (excluded s) i) :
      ∃ e : (wit s i x).Nonempty, (wit s i x).min' e ∈ keepSet s i := by
    have e := (excluded_iff s i x).mp (C.spec.subset _ (possible h) i hx)
    exact ⟨e, mem_biUnion.mpr ⟨x, hx, by rw [pick_of e]; exact mem_singleton_self _⟩⟩
  have link (s t : Sample I Z) (h : ∃ a, Agrees test s a) (kept : ∀ i, keepSet s i ⊆ t i)
      (sub : ∀ i, t i ⊆ s i) :
      (∀ i, C.keep (excluded s) i ⊆ excluded t i) ∧ (∀ i, excluded t i ⊆ excluded s i) := by
    constructor
    · intro i x hx
      obtain ⟨e, hit⟩ := least h hx
      exact (excluded_iff t i x).mpr
        ⟨_, mem_filter.mpr ⟨kept i hit, (mem_filter.mp (min'_mem _ e)).2⟩⟩
    · intro i x hx
      obtain ⟨z, hz⟩ := (excluded_iff t i x).mp hx
      exact (excluded_iff s i x).mpr
        ⟨z, mem_filter.mpr ⟨sub i (mem_filter.mp hz).1, (mem_filter.mp hz).2⟩⟩
  refine ⟨⟨⟨keepSet, fun s => C.answer (excluded s), ?_, ?_, ?_, ?_⟩, ?_⟩⟩
  · intro s _ i z hz
    obtain ⟨x, _, hit⟩ := mem_biUnion.mp hz
    exact (mem_filter.mp (pick_sub hit)).1
  · intro s h i z hz
    by_contra no
    exact C.spec.correct _ (possible h) i (mem_filter.mpr ⟨mem_univ _, z, hz, no⟩)
  · intro s t h kept sub
    obtain ⟨l1, l2⟩ := link s t h kept sub
    exact C.spec.stays _ _ (possible h) l1 l2
  · intro s h
    refine le_trans ?_ (C.bound _ (possible h))
    apply sum_le_sum
    intro i _
    have single (x) (_ : x ∈ C.keep (excluded s) i) : (pick s i x).card ≤ 1 := by
      by_cases e : (wit s i x).Nonempty
      · rw [pick_of e, card_singleton]
      · rw [pick_none e, card_empty]
        exact Nat.zero_le 1
    simpa only [Nat.mul_one] using card_biUnion_le_card_mul _ _ 1 single
  · intro s t h kept sub
    obtain ⟨l1, l2⟩ := link s t h kept sub
    have same : C.keep (excluded t) = C.keep (excluded s) := C.fixed _ _ (possible h) l1 l2
    funext i
    show (C.keep (excluded t) i).biUnion (pick t i) = (C.keep (excluded s) i).biUnion (pick s i)
    rw [same]
    refine biUnion_congr rfl fun x hx => ?_
    obtain ⟨e, hit⟩ := least h hx
    have mt : (wit s i x).min' e ∈ wit t i x :=
      mem_filter.mpr ⟨kept i hit, (mem_filter.mp (min'_mem _ e)).2⟩
    have e' : (wit t i x).Nonempty := ⟨_, mt⟩
    have below : wit t i x ⊆ wit s i x := fun z hz =>
      mem_filter.mpr ⟨sub i (mem_filter.mp hz).1, (mem_filter.mp hz).2⟩
    rw [pick_of e', pick_of e]
    exact congrArg singleton
      (le_antisymm (min'_le _ _ mt) (min'_le _ _ (below (min'_mem _ e'))))

theorem of_strong_point {n b k : ℕ} (C : StrongScheme (Fin b) (Fin n) k) :
    Nonempty (StrongCompression (Fin b) (point (X := Fin n)) k) := by
  have inj : Function.Injective (fun z : Fin n × Bool => 2 * (z.1 : ℕ) + z.2.toNat) := by
    rintro ⟨a, x⟩ ⟨b, y⟩ h
    simp only at h
    cases x <;> cases y <;> simp only [Bool.toNat_false, Bool.toNat_true] at h <;>
      first | omega | exact Prod.ext (Fin.ext (show (a : ℕ) = b by omega)) rfl
  let _ : LinearOrder (Fin n × Bool) := LinearOrder.lift' _ inj
  exact of_strong C _

end B0027
