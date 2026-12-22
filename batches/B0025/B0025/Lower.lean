module

public import B0025.Thresholds

@[expose] public section

namespace B0025
open Finset B0023 B0023.Statements B0025.Statements

variable {M N : ℕ}

def spike (hN : 3 ≤ N) (i : Fin M) (b : Bool) : Fin M → Fin N :=
  fun l => if i = l then ⟨1, by omega⟩ else if b then ⟨2, by omega⟩ else ⟨0, by omega⟩

def starPoint (hN : 3 ≤ N) (x : Fin M × Bool) : Ex M N := (spike hN x.1 x.2, x.2)

theorem hollowStar_of_three_le (hN : 3 ≤ N) :
    HollowStar (fits (M := M) (N := N)) (starPoint hN) := by
  constructor
  · intro h
    obtain ⟨j, t, -, e⟩ := h.2
    by_cases ht : t ≤ 1
    · refine ⟨(j, false), fun f => ?_⟩
      have : cut j t (spike hN j false) = false := by rw [← e]; exact f
      simp [cut_false, spike] at this
      omega
    · refine ⟨(j, true), fun f => ?_⟩
      have : cut j t (spike hN j true) = true := by rw [← e]; exact f
      simp [cut_true, spike] at this
      omega
  · rintro ⟨i, b⟩
    refine ⟨Thresholds.of i (if b then 2 else 1) (by split <;> omega), ?_⟩
    rintro ⟨l, c⟩ ne
    rw [fits_of]
    cases b <;> cases c <;> by_cases hl : l = i <;> simp_all [starPoint, spike, cut]

theorem lower (hM : 0 < M) (hN : 3 ≤ N) {k : ℕ}
    (C : Nonempty (Compression Unit (fits (M := M) (N := N)) k)) : M ≤ k := by
  obtain ⟨C⟩ := C
  have : Nonempty (Fin M × Bool) := ⟨(⟨0, hM⟩, false)⟩
  obtain ⟨S⟩ := of_hollowStar (hollowStar_of_three_le hN) C
  have le := S.spec.lower S.bound
  simp only [Fintype.card_unit, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at le
  omega

end B0025
