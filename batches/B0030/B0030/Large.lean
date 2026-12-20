module

public import B0030.Encoding
public import B0025.Thresholds

@[expose] public section

namespace B0030
open B0023.Statements B0025.Statements

variable {M N L : ℕ}

def marker (wide : L < N) (j : Fin M) (r : ℕ) (b : Bool) : (Fin M → Fin N) × Bool :=
  (fun i => if i = j then ⟨min (r + b.toNat) (N - 1), by omega⟩
    else if b then ⟨N - 1, by omega⟩ else ⟨0, by omega⟩, b)

theorem encoding_thresholds (wide : L < N) :
    Encoding (fits (M := M) (N := N)) (marker wide) L := by
  constructor
  · intro i r hr
    refine ⟨B0025.Thresholds.of i (r + 1) (by omega), fun j s hs same w => ?_⟩
    change decide (r + 1 ≤ ((marker wide j s w).1 i).val) = w
    by_cases eq : i = j
    · have h := same eq
      cases w <;> simp [marker, eq] <;> omega
    cases w <;> simp [marker, eq]
    omega
  rintro ⟨f, i, t, le, rfl⟩
  refine ⟨i, t - 1, fun s hs ok => ?_⟩
  have below := ok false
  have above := ok true
  simp [fits, marker, cut] at below above
  omega

theorem eventual_lower (M : ℕ) (pos : 0 < M) :
    ∃ B, ∀ N ≥ B, ∀ k, HasScheme M N k → 2 * (M / 2) + 1 ≤ k := by
  have : NeZero M := ⟨pos.ne'⟩
  obtain ⟨L, _, bound⟩ := card_bound (Fin M)
  refine ⟨L + 1, fun N large k C => ?_⟩
  simpa only [Fintype.card_fin] using bound (encoding_thresholds (show L < N from large)) C

end B0030
