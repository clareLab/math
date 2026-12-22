module

public import B0030.Separation
public import B0023.Statements.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace B0030
open Finset B0023.Statements

variable {I Z H W : Type} [Fintype I] [Fintype W]

structure Encoding (fit : Z → H → Prop) (e : I → ℕ → W → Z) (L : ℕ) : Prop where
  realize : ∀ i r, r < L → ∃ h, ∀ j s, s < L → (i = j → r = s) → ∀ w, fit (e j s w) h
  locate : ∀ h, ∃ i r, ∀ s, s < L → (∀ w, fit (e i s w) h) → r = s

variable {e : I → ℕ → W → Z} {fit : Z → H → Prop} {L k : ℕ}

def entry (e : I → ℕ → W → Z) (p : Levels I) (x : (I × Bool) × W) : Z :=
  e x.1.1 (p x.1.1 x.1.2) x.2

variable [DecidableEq Z]

def examples (e : I → ℕ → W → Z) (p : Levels I) : Sample Unit Z :=
  fun _ => univ.image (entry e p)

theorem Encoding.realizable (h : Encoding fit e L) {p : Levels I} {i : I}
    (flat : EqualOnlyAt L p i) :
    ∃ a, Agrees fit (examples e p) a := by
  obtain ⟨a, ok⟩ := h.realize i (p i false) (flat.bound ..)
  refine ⟨fun _ => a, fun _ z hz => ?_⟩
  obtain ⟨⟨⟨j, b⟩, w⟩, _, rfl⟩ := mem_image.mp hz
  exact ok j _ (flat.bound j b) (by rintro rfl; cases b; rfl; exact flat.same) w

theorem Encoding.agree (h : Encoding fit e L) {p q : Levels I} {i j : I}
    (flat_p : EqualOnlyAt L p i) (flat_q : EqualOnlyAt L q j) {v : Unit → H}
    (left : Agrees fit (examples e p) v) (right : Agrees fit (examples e q) v) :
    i = j ∧ p i false = q j false := by
  obtain ⟨c, r, find⟩ := h.locate (v ())
  have law (u : Levels I) (l : I) (valid : EqualOnlyAt L u l) (ok : Agrees fit (examples e u) v) :
      c = l ∧ r = u l false := by
    have pin (b : Bool) : r = u c b := find _ (valid.bound c b)
      (fun w => ok () _ (mem_image_of_mem (entry e u) (mem_univ ((c, b), w))))
    have eq : c = l := by
      by_contra ne
      exact valid.diff c ne ((pin false).symm.trans (pin true))
    exact ⟨eq, eq ▸ pin false⟩
  obtain ⟨rfl, rfl⟩ := law p i flat_p left
  exact law q j flat_q right

theorem Encoding.separating [Nonempty I] [DecidableEq I] (h : Encoding fit e L)
    (C : Compression Unit fit k) : ∃ f : I → Levels I → Cells I, Separating L k f := by
  classical
  have assign (p : Levels I) (z : Z) :
      ∃ cell : I × Bool, z ∈ examples e p () → ∃ w, entry e p (cell, w) = z := by
    by_cases hz : z ∈ examples e p ()
    · obtain ⟨⟨a, w⟩, _, hz⟩ := mem_image.mp hz
      exact ⟨a, fun _ => ⟨w, hz⟩⟩
    exact ⟨Classical.arbitrary _, fun hit => (hz hit).elim⟩
  choose place origin using assign
  let f := fun (_ : I) (p : Levels I) => (C.keep (examples e p) ()).image (place p)
  have reduce {p q : Levels I} {i : I} (flat : EqualOnlyAt L p i) (sub : Embeds p (f i p) q) :
      C.out (examples e p) = C.out (fun a => examples e p a ∩ examples e q a) := by
    have ok := h.realizable flat
    refine C.stays _ _ ok (fun a => subset_inter (C.subset _ ok a) ?_)
      (fun _ => inter_subset_left)
    cases a
    intro z hz
    obtain ⟨w, how⟩ := origin p z (C.subset _ ok () hz)
    obtain ⟨b, eq⟩ := sub _ (mem_image_of_mem (place p) hz)
    refine mem_image.mpr ⟨(((place p z).1, b), w), mem_univ _, ?_⟩
    unfold entry at how ⊢
    simpa only [eq] using how
  refine ⟨f, fun _ _ flat => card_image_le.trans ?_,
    fun i j p q flat_p flat_q sub_p sub_q => ?_⟩
  · simpa only [Fintype.sum_unique] using C.bound _ (h.realizable flat)
  have eq := reduce flat_p sub_p
  have back := reduce flat_q sub_q
  simp_rw [inter_comm (examples e q _) (examples e p _)] at back
  have ok := C.correct _ (h.realizable flat_q)
  rw [back, ← eq] at ok
  exact h.agree flat_p flat_q (C.correct _ (h.realizable flat_p)) ok

theorem card_bound [Nonempty I] [DecidableEq I]
    (h : Encoding fit e (towerBound (Fintype.card I) (Fintype.card (Cells I)) (Fintype.card I)))
    (C : Nonempty (Compression Unit fit k)) : 2 * (Fintype.card I / 2) + 1 ≤ k := by
  obtain ⟨C⟩ := C
  obtain ⟨t, ok⟩ := h.separating C
  exact separating_bound k t ok

end B0030
