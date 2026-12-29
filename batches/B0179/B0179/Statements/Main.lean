module

public import B0177.Criteria
public import Mathlib.Computability.Halting

@[expose] public section

namespace B0179

open B0177 B0177.RankProfile

universe u

namespace RankProfile

abbrev Form (N : ℕ) := Finset (Fin N) → ℤ

variable {N : ℕ}

noncomputable def evaluate (a : Form N) (h : Profile N) : ℝ := ∑ S, (a S : ℝ) * h S

def readForm (N : ℕ) (l : List ℤ) : Form N :=
  fun S => (l[∑ i ∈ S, 2 ^ i.val]?).getD 0

def Valid (D : Set (Profile N)) (a : Form N) : Prop := ∀ h ∈ D, 0 ≤ evaluate a h

def difference (a b : Form N) (p : ℕ × ℕ) : Form N :=
  fun S => (p.2 : ℤ) * a S - p.1 * b S

def UndecidableValidity (D : Set (Profile N)) (a b : Form N) : Prop :=
  (¬ ComputablePred (fun l : List ℤ => Valid D (readForm N l))) ∧
    ¬ ComputablePred (fun p => Valid D (difference a b p))

def UpperSemicomputable (α : ℝ) : Prop :=
  ∃ s : ℕ → ℕ × ℕ, Computable s ∧
    let q := fun n => ((s n).1 : ℝ) / ((s n).2 + 1)
    Antitone q ∧ Filter.Tendsto q Filter.atTop (nhds α)

def ExactRatio (D : Set (Profile N)) (a b : Form N) (α : ℝ) : Prop :=
  (∀ h ∈ D, α * evaluate b h ≤ evaluate a h) ∧
    ∀ ε : ℝ, 0 < ε → ∃ h ∈ D, 0 < evaluate b h ∧ evaluate a h < (α + ε) * evaluate b h

def HasOptimalRatio (α : ℝ) : Prop :=
  ∃ (N : ℕ) (a b : Form N), (∀ h, IsPolymatroid h → 0 ≤ evaluate a h ∧ 0 ≤ evaluate b h) ∧
    ExactRatio (regularProfiles.{u} N) a b α

def OptimalRatioAt (α : ℝ) (N : ℕ) : Prop :=
  ∃ a b : Form N, (∀ h, IsPolymatroid h → 0 ≤ evaluate a h ∧ 0 ≤ evaluate b h) ∧
    ExactRatio (regularProfiles.{u} N) a b α ∧ ExactRatio (realizableProfiles.{u} N) a b α

end RankProfile

namespace Statements

open RankProfile

/-- R0458 Undecidability of linear rank inequalities over von Neumann regular rings: for some N ∈ ℕ
  no algorithm decides, given a finite integer list c indexed from 0 and extended by zeros, whether
  Σ_{S ⊆ I} c_{k(S)} s(e_S) ≥ 0 for every von Neumann regular ring U, every faithful Sylvester
  matrix rank s on U, every m ∈ ℕ and all idempotents e_i ∈ Mₘ(U) (i ∈ I), where
  I = {i ∈ ℕ | i < N}, k(S) = Σ_{i∈S} 2^i and e_S has block columns e_i for i ∈ S and 0 for i ∉ S.
  This remains undecidable for some fixed integer families a_S, b_S with inputs p, q ∈ ℕ and
  c_{k(S)} = q a_S − p b_S. Both conclusions hold with the same N, a, b for arbitrary rings
  with regular Sylvester matrix ranks and arbitrary rectangular blocks e_i with m rows -/
def RegularValidityUndecidable : Prop :=
  ∃ (N : ℕ) (a b : Form N), UndecidableValidity (regularProfiles.{u} N) a b ∧
    UndecidableValidity (realizableProfiles.{u} N) a b

/-- R0459 Optimal ratios of linear rank forms over von Neumann regular rings: for every upper
  semicomputable real α ≥ 0 there are N ∈ ℕ and integers a_S, b_S for S ⊆ I = {i ∈ ℕ | i < N}
  such that A(h) = Σ_S a_S h(S) and B(h) = Σ_S b_S h(S) are nonnegative on every polymatroid h
  on I and α is the infimum of A(h)/B(h) over h with B(h) > 0 of the form h(S) = s(e_S) in
  each of the two settings of R0458. For nonnegative rational α the least such N is 1 -/
def RegularOptimalRatio : Prop :=
  (∀ α : ℝ, 0 ≤ α → UpperSemicomputable α → ∃ N, OptimalRatioAt.{u} α N) ∧
    ∀ p q : ℕ, 0 < q → IsLeast {N | OptimalRatioAt.{u} ((p : ℝ) / q) N} 1

end Statements

end B0179
