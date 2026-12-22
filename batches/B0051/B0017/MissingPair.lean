module

public import B0017.Twist

@[expose] public section

namespace B0017.Z4Cube
open B0017.Statements
open Finset
noncomputable section

variable {E : Type} [AddCommGroup E] {H : Label → AddSubgroup (W × E)}
variable (exp : ∀ t : E, t + t = 0) (al : PlaneImages H)
variable {i j k v : Label} {t : V} (nz : normal v ≠ 0) (on_ : ortho k (normal v))
  (off : ¬ ortho k t)

include exp al nz on_ off in
private theorem card_eq_of_avoids (s : Finset Label)
    (safe : ∀ x : W × E, (∀ l ∈ s, l ≠ k → x ∈ H l) → k ∈ s → proj x ≠ normal v) :
    Nat.card ↥(s.inf H) = Nat.card ↥(s.inf (twistedFamily exp al nz on_ off)) := by
  apply Nat.card_congr
  apply (digits E k).subtypeEquiv
  intro x
  rw [mem_meet, mem_meet]
  simp only [twistedFamily_mem]
  have aux (he : proj x ≠ normal v) : shift (normal v) t x = x := by
    rw [shift, pointIndicator, ite_eq_right he, map_zero, add_zero]
  constructor
  · intro h l hl
    split
    · next eq =>
      rw [aux (safe x (fun b hb _ => h b hb) (eq ▸ hl))]
      exact h _ hl
    exact h _ hl
  · intro h l hl
    by_cases lk : l = k
    · have h' := h l hl
      have fixed (b) (hb : b ∈ s) (ne : b ≠ k) : x ∈ H b := by
        simpa only [ite_eq_right ne] using h b hb
      rw [ite_eq_left lk, aux (safe x fixed (lk ▸ hl))] at h'
      exact h'
    simpa only [ite_eq_right lk] using h l hl

include exp al nz on_ off in
private theorem card_eq_of_shift (s : Finset Label) (r : V) (out : ¬ ortho k r)
    (ok : ∀ l ∈ s, l ≠ k → l ∈ line v → ortho l r) :
    Nat.card ↥(s.inf H) = Nat.card ↥(s.inf (twistedFamily exp al nz on_ off)) := by
  apply Nat.card_congr
  apply ((shiftEquiv E (normal v) r).trans (digits E k)).subtypeEquiv
  intro x
  rw [mem_meet, mem_meet]
  apply forall_congr'
  intro l
  apply forall_congr'
  intro hl
  change x ∈ H l ↔ digits E k (shift (normal v) r x) ∈ twistedFamily exp al nz on_ off l
  rw [twistedFamily_mem]
  split
  · next eq =>
    subst l
    apply (shift_swap exp _ _ _ _ _).symm
    change t+r ∈ (projImage (H k) : Set V)
    rw [al k]
    exact parallel k t r off out
  · next ne =>
    apply (shift_mem exp _ _).symm
    change normal v ∉ (projImage (H l) : Set V) ∨ r ∈ (projImage (H l) : Set V)
    rw [al l]
    exact or_iff_not_imp_left.mpr fun h => ok l hl ne
      (mem_filter.mpr ⟨mem_univ _, not_not.mp h⟩)

theorem exists_binary_of_not_pairImages (exp : ∀ t : E, t+t = 0) (al : PlaneImages H)
    (hnot : ¬ PairImages H) :
    ∃ U : Label → AddSubgroup ((V × V) × E),
      ∀ s : Finset Label, Nat.card ↥(s.inf H) = Nat.card ↥(s.inf U) := by
  unfold PairImages at hnot
  push Not at hnot
  obtain ⟨i, j, ne, off⟩ := hnot
  let v := point i j
  obtain ⟨k, ik, jk, hk⟩ := (show ∀ x y, x ≠ y →
    ∃ z, x ≠ z ∧ y ≠ z ∧ z ∈ line (point x y) by decide +kernel) i j ne
  obtain ⟨t, ti, tk⟩ := transverse i k ik
  obtain ⟨u, uj, uk⟩ := transverse j k jk
  have on_ : ortho k (normal v) := (mem_filter.mp hk).2
  obtain ⟨hi, hj⟩ := on_line i j ne
  have eq : line v = {i, j, k} := third ne ik jk hi hj hk
  refine ⟨twistedFamily exp al (normal_ne v) on_ tk, fun s => ?_⟩
  by_cases both : i ∈ s ∧ j ∈ s
  · apply card_eq_of_avoids
    intro x h _ hproj
    exact off ⟨x, ⟨h i both.1 ik, h j both.2 jk⟩, hproj⟩
  by_cases js : j ∈ s
  · apply card_eq_of_shift _ _ _ _ _ _ u uk
    intro l hl lk mem
    rw [eq] at mem
    simp only [mem_insert, mem_singleton] at mem
    rcases mem with rfl | rfl | rfl
    · exact (both ⟨hl, js⟩).elim
    · exact uj
    · exact (lk rfl).elim
  · apply card_eq_of_shift _ _ _ _ _ _ t tk
    intro l hl lk mem
    rw [eq] at mem
    simp only [mem_insert, mem_singleton] at mem
    rcases mem with rfl | rfl | rfl
    · exact ti
    · exact (js hl).elim
    · exact (lk rfl).elim

end
end B0017.Z4Cube
