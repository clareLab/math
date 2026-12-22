module

public import B0025.Small
public import B0032.Basic

@[expose] public section

namespace B0032
open Finset B0023.Statements B0025.Statements B0025 B0032.Statements

variable {M N : ℕ}

theorem one_le_of_scheme (hM : 0 < M) (hN : 0 < N) {k : ℕ} (h : HasScheme M N k) : 1 ≤ k := by
  obtain ⟨C⟩ := h
  by_contra! small
  let x : Fin M → Fin N := fun _ => ⟨0, hN⟩
  let single (b : Bool) : Sample Unit (Ex M N) := fun _ => {(x, b)}
  have real (b : Bool) : ∃ h, Agrees fits (single b) h := by
    refine ⟨fun _ => Thresholds.of ⟨0, hM⟩ (if b then 0 else N) (by split <;> omega),
      fun i z hz => ?_⟩
    rw [mem_singleton.mp hz]
    show cut ⟨0, hM⟩ (if b then 0 else N) x = b
    cases b <;> simp
  have empty (b : Bool) : C.out (single b) = C.out (fun _ => ∅) := by
    refine C.stays _ _ (real b) (fun i => ?_) (fun _ => empty_subset _)
    have hc := C.bound _ (real b)
    rw [Fintype.sum_unique] at hc
    change (C.keep (single b) ()).card ≤ k at hc
    cases i
    rw [card_eq_zero.mp (show (C.keep (single b) ()).card = 0 by omega)]
  have fit (b : Bool) : (C.out (fun _ => ∅) ()).1 x = b := by
    have ok := C.correct _ (real b) () (x, b) (mem_singleton_self _)
    rw [empty b] at ok
    exact ok
  exact absurd ((fit true).symm.trans (fit false)) (by decide)

theorem scheme_empty (hM : 0 < M) : Nonempty (Compression Unit (fits (M := M) (N := 0)) 0) :=
  ⟨⟨fun _ _ => ∅, fun _ _ => Thresholds.of ⟨0, hM⟩ 0 le_rfl, fun _ _ _ => empty_subset _,
    fun _ _ _ z _ => (z.1 ⟨0, hM⟩).elim0, fun _ _ _ _ _ => rfl, fun _ _ => by simp⟩⟩

theorem works_one_one : Works 1 1 :=
  works_of_lower one_pos fun _ _ large C => by
    have := one_le_of_scheme one_pos large C
    omega

theorem not_works_one_zero : ¬ Works 1 0 := fun h => by
  have := (h 0 0 le_rfl).mp (scheme_empty one_pos)
  omega

theorem works_odd (odd : M % 2 = 1) : Works M 3 :=
  works_of_lower (by omega) fun _ _ large C => by
    have := lower (by omega) large C
    omega

theorem not_works_odd_two (odd : M % 2 = 1) (three : 3 ≤ M) : ¬ Works M 2 := fun h => by
  have := (h 2 (M / 2 + 1) le_rfl).mp (two_upper (by omega))
  omega

theorem not_works_even_three (pos : 0 < M) (even : M % 2 = 0) : ¬ Works M 3 := fun h => by
  have := (h 3 M le_rfl).mp (scheme_three pos)
  omega

end B0032
