module

public import B0030.Encoding
public import B0025.Thresholds

@[expose] public section

namespace B0030
open B0023.Statements B0025.Statements

variable {M N L : ℕ}

def gridPoint (wide : L < N) (j : Fin M) (r : ℕ) (b : Bool) : (Fin M → Fin N) × Bool :=
  (fun i => if i = j then ⟨min (r + b.toNat) (N - 1), by omega⟩
    else if b then ⟨N - 1, by omega⟩ else ⟨0, by omega⟩, b)

theorem encoding_thresholds (wide : L < N) :
    Encoding (fits (M := M) (N := N)) (gridPoint wide) L := by
  constructor
  · intro i r hr
    refine ⟨B0025.Thresholds.of i (r + 1) (by omega), fun j s hs same w => ?_⟩
    change decide (r + 1 ≤ ((gridPoint wide j s w).1 i).val) = w
    by_cases eq : i = j
    · have h := same eq
      cases w <;> simp [gridPoint, eq] <;> omega
    cases w <;> simp [gridPoint, eq]
    omega
  rintro ⟨f, i, t, le, rfl⟩
  refine ⟨i, t - 1, fun s hs ok => ?_⟩
  have below := ok false
  have above := ok true
  simp [fits, gridPoint, cut] at below above
  omega

theorem card_cells (I : Type) [Fintype I] : Fintype.card (Cells I) = 4 ^ Fintype.card I := by
  rw [Fintype.card_finset, Fintype.card_prod, Fintype.card_bool, mul_comm, pow_mul]
  rfl

theorem lower_explicit {M N : ℕ} (pos : 0 < M) (large : towerBound M (4 ^ M) M < N) {k : ℕ}
    (C : HasScheme M N k) : 2 * (M / 2) + 1 ≤ k := by
  have : NeZero M := ⟨pos.ne'⟩
  have wide : towerBound (Fintype.card (Fin M)) (Fintype.card (Cells (Fin M)))
      (Fintype.card (Fin M)) < N := by
    rw [card_cells, Fintype.card_fin]
    exact large
  simpa only [Fintype.card_fin] using card_bound (encoding_thresholds (M := M) wide) C

theorem eventual_lower (M : ℕ) (pos : 0 < M) :
    ∃ B, ∀ N ≥ B, ∀ k, HasScheme M N k → 2 * (M / 2) + 1 ≤ k :=
  ⟨towerBound M (4 ^ M) M + 1, fun _ large _ C => lower_explicit pos large C⟩

end B0030
