module

public import B0030.Large
public import B0032.Basic
public import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace B0032
open Finset Function B0023.Statements B0025.Statements B0030 B0032.Statements

def step (m c l : ℕ) : ℕ := max l (c ^ (l ^ (2 * m)) + 1)

def bound (m c s : ℕ) : ℕ := (step m c)^[s] 1

theorem bound_succ (m c s : ℕ) : bound m c (s + 1) = step m c (bound m c s) :=
  iterate_succ_apply' _ _ _

theorem collapse_agree {I : Type} [DecidableEq I] [Fintype I] (C : Type) [Fintype C]
    (s : Finset I) :
    ∀ f : I → Levels I → C, ∃ p : Levels I,
      (∀ i b, p i b < bound (Fintype.card I) (Fintype.card C) s.card) ∧ ∀ i ∈ s,
        p i false ≠ p i true ∧ f i (collapse p i false) = f i (collapse p i true) := by
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨fun _ _ => 0, fun _ _ => by simp [bound], by simp⟩
  | insert a s outside ih =>
    intro f
    rw [card_insert_of_notMem outside, bound_succ]
    let l := bound (Fintype.card I) (Fintype.card C) s.card
    let n := Fintype.card C ^ (l ^ (2 * Fintype.card I)) + 1
    have count : Fintype.card ((I → Bool → Fin l) → C) < Fintype.card (Fin n) := by
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul]
      exact Nat.lt_succ_self _
    let colour := fun (x : Fin n) (q : I → Bool → Fin l) =>
      f a (update (fun i b => (q i b).val) a (fun _ => x.val))
    obtain ⟨x, y, diff, same⟩ := Fintype.exists_ne_map_eq_of_card_lt colour count
    let pair := fun b : Bool => if b then y.val else x.val
    let rest := fun (i : I) (q : Levels I) => f i (update q a pair)
    obtain ⟨q, small, ok⟩ := ih rest
    refine ⟨update q a pair, fun i b => ?_, fun i hi => ?_⟩
    · by_cases eq : i = a
      · subst i
        rw [update_self]
        exact lt_of_lt_of_le (by unfold pair; split; exact y.isLt; exact x.isLt)
          (le_max_right _ _)
      rw [update_of_ne eq]
      exact lt_of_lt_of_le (small i b) (le_max_left _ _)
    rcases mem_insert.mp hi with rfl | inside
    · have h := congrFun same (fun i b => ⟨q i b, small i b⟩)
      simp only [collapse, update_self, update_idem]
      exact ⟨fun he => diff (Fin.ext he), h⟩
    have ne : i ≠ a := by rintro rfl; contradiction
    have move (b) : collapse (update q a pair) i b = update (collapse q i b) a pair := by
      unfold collapse
      rw [update_of_ne ne, update_comm ne.symm]
    rw [update_of_ne ne, move, move]
    exact ok i inside

theorem card_cells (I : Type) [Fintype I] : Fintype.card (Cells I) = 4 ^ Fintype.card I := by
  rw [Fintype.card_finset, Fintype.card_prod, Fintype.card_bool, mul_comm, pow_mul]
  rfl

theorem separating_explicit {I : Type} [DecidableEq I] [Fintype I] [Nonempty I] (k : ℕ)
    (f : I → Levels I → Cells I)
    (sep : Separating (bound (Fintype.card I) (Fintype.card (Cells I)) (Fintype.card I)) k f) :
    2 * (Fintype.card I / 2) + 1 ≤ k := by
  obtain ⟨p, small, same⟩ := collapse_agree (Cells I) (univ : Finset I) f
  rw [card_univ] at small
  set L := bound (Fintype.card I) (Fintype.card (Cells I)) (Fintype.card I)
  let t (i : I) := f i (collapse p i false)
  have fixed (i : I) (b : Bool) : f i (collapse p i b) = t i := by
    cases b
    · rfl
    exact (same i (mem_univ _)).2.symm
  have good (i : I) (b : Bool) : Flat L (collapse p i b) i := by
    refine ⟨fun j a => ?_, by simp [collapse], fun j ne => ?_⟩
    · by_cases eq : j = i
      · subst j; simpa [collapse] using small i b
      simpa [collapse, eq] using small j a
    simpa [collapse, ne] using (same j (mem_univ _)).1
  apply tournament_bound t k (fun i => sep.1 _ _ (good i false))
  · intro i
    by_contra! missing
    have inc (a b : Bool) :
        Embeds (collapse p i a) (f i (collapse p i a)) (collapse p i b) := by
      rw [fixed]
      rintro ⟨l, c⟩ h
      have ne : l ≠ i := by rintro rfl; exact missing c h
      exact ⟨c, by simp [collapse, ne]⟩
    have clash := sep.2 i i _ _ (good i false) (good i true) (inc false true) (inc true false)
    exact (same i (mem_univ _)).1 (by simpa [collapse] using clash.2)
  intro i j ne
  by_contra! neither
  obtain ⟨b, hb⟩ := one_side_of_not_covers neither.1
  obtain ⟨a, ha⟩ := one_side_of_not_covers neither.2
  exact ne (sep.2 i j _ _ (good i a) (good j b)
    (by rw [fixed]; exact embeds_collapse ne p a b hb)
    (by rw [fixed]; exact embeds_collapse ne.symm p b a ha)).1

theorem encoding_explicit {I Z H W : Type} [DecidableEq I] [Fintype I] [Nonempty I]
    [DecidableEq Z] [Fintype W] {k : ℕ} {fit : Z → H → Prop} {e : I → ℕ → W → Z}
    (h : Encoding fit e (bound (Fintype.card I) (Fintype.card (Cells I)) (Fintype.card I)))
    (C : Nonempty (Compression Unit fit k)) : 2 * (Fintype.card I / 2) + 1 ≤ k := by
  obtain ⟨C⟩ := C
  obtain ⟨t, ok⟩ := h.separating C
  exact separating_explicit k t ok

theorem lower_explicit {M N : ℕ} (pos : 0 < M) (large : bound M (4 ^ M) M < N) {k : ℕ}
    (C : HasScheme M N k) : 2 * (M / 2) + 1 ≤ k := by
  have : NeZero M := ⟨pos.ne'⟩
  have wide : bound (Fintype.card (Fin M)) (Fintype.card (Cells (Fin M)))
      (Fintype.card (Fin M)) < N := by
    rw [card_cells, Fintype.card_fin]
    exact large
  simpa only [Fintype.card_fin] using encoding_explicit (encoding_thresholds (M := M) wide) C

theorem step_eq {M : ℕ} (pos : 0 < M) (l : ℕ) :
    step M (4 ^ M) l = 4 ^ (M * l ^ (2 * M)) + 1 := by
  rw [step, ← pow_mul, max_eq_right]
  have h1 : l ≤ l ^ (2 * M) := Nat.le_self_pow (by omega) l
  have h2 : l ^ (2 * M) ≤ M * l ^ (2 * M) := Nat.le_mul_of_pos_left _ pos
  have h3 : M * l ^ (2 * M) < 4 ^ (M * l ^ (2 * M)) := Nat.lt_pow_self (by decide)
  exact ((h1.trans h2).trans h3.le).trans (Nat.le_succ _)

theorem bound_eq {M : ℕ} (pos : 0 < M) (s : ℕ) :
    bound M (4 ^ M) s = (fun l => 4 ^ (M * l ^ (2 * M)) + 1)^[s] 1 := by
  rw [bound, show step M (4 ^ M) = fun l => 4 ^ (M * l ^ (2 * M)) + 1 from funext (step_eq pos)]

theorem explicit_sat (M : ℕ) (pos : 0 < M) : Sat M (explicitBound M) :=
  sat_of_lower pos fun _ _ large C => lower_explicit pos (by
    rw [bound_eq pos]
    unfold explicitBound at large
    omega) C

end B0032
