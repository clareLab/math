module

public import SelbergDefinitions.Artin.ArtinGamma
public import SelbergDefinitions.Artin.MovingFix
public import SelbergDefinitions.Artin.MovingPhase

@[expose] public section

noncomputable section
open Complex Filter Topology Set

namespace Selberg.Reflection.Data

def clampY (y : Nat.Primes → ℝ) (p : Nat.Primes) : ℝ := max (-1) (min 1 (y p))

def uY (ε : ℝ) (y : Nat.Primes → ℝ) (p : Nat.Primes) : ℝ := ε * clampY y p / p

variable {ι : Type*} [DecidableEq ι] (A : Data ι)

def atY {ε : ℝ} (hε : 0 ≤ ε) (hεκ : ε ≤ A.κ) (y : Nat.Primes → ℝ) : Data ι := by
  have clampY_abs (y : Nat.Primes → ℝ) (p : Nat.Primes) : |clampY y p| ≤ 1 := by
    unfold clampY
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have uY_abs {ε : ℝ} (hε : 0 ≤ ε) (y : Nat.Primes → ℝ) (p : Nat.Primes) :
      |uY ε y p| ≤ ε / p := by
    unfold uY
    have hp : (0 : ℝ) < p := by exact_mod_cast p.prop.pos
    rw [abs_div, abs_mul, abs_of_nonneg hε, abs_of_pos hp]
    gcongr
    calc ε * |clampY y p| ≤ ε * 1 := by gcongr; exact clampY_abs y p
      _ = ε := mul_one ε
  exact A.withU (uY ε y) (fun p => (uY_abs hε y p).trans (by gcongr))

end Selberg.Reflection.Data
