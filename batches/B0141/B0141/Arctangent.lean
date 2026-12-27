module

public import B0141.Density
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0141
open Finset Nat Filter Real Statements
open scoped Classical
noncomputable section

variable {p n : ℕ} {a b u v : ℤ} {s t : ℝ}

def Direction (t : ℝ) (a b : ℤ) := (b:ℝ)*cos t = a*sin t

theorem direction_arctan (n : ℕ) : Direction (arctan n) 1 n := by
  unfold Direction
  rw [cos_arctan, sin_arctan]
  push_cast
  ring

theorem Direction.add (h : Direction t a b) (g : Direction s u v) :
    Direction (t+s) (a*u-b*v) (a*v+b*u) := by
  unfold Direction at *
  rw [cos_add, sin_add]
  push_cast
  linear_combination ((u:ℝ)*cos s + v*sin s)*h + ((a:ℝ)*cos t + b*sin t)*g

theorem Direction.cross (h : Direction t a b) (g : Direction t u v) : a*v = b*u := by
  unfold Direction at *
  have eq : (a:ℝ)*v = b*u := by
    by_cases zero : cos t = 0
    · have nn : sin t ≠ 0 := by
        intro e
        have := sin_sq_add_cos_sq t
        simp [e, zero] at this
      apply mul_right_cancel₀ nn
      linear_combination -(v:ℝ)*h + (b:ℝ)*g
    apply mul_right_cancel₀ zero
    linear_combination (a:ℝ)*g - (u:ℝ)*h
  exact_mod_cast eq

def unitDirections (p : ℕ) [Fact p.Prime] : AddSubgroup ℝ where
  carrier := {t | ∃ a b : ℤ, Direction t a b ∧ (a:ZMod p)^2 + (b:ZMod p)^2 ≠ 0}
  zero_mem' := ⟨1, 0, by simp [Direction], by simp⟩
  neg_mem' := by
    rintro t ⟨a, b, h, w⟩
    exact ⟨a, -b, by simpa [Direction] using h, by simpa using w⟩
  add_mem' := by
    rintro t s ⟨a, b, h, w⟩ ⟨u, v, g, y⟩
    refine ⟨_, _, Direction.add h g, ?_⟩
    push_cast
    rw [show (a*u-b*v:ZMod p)^2+(a*v+b*u:ZMod p)^2 =
      ((a:ZMod p)^2+b^2)*((u:ZMod p)^2+v^2) by ring]
    exact mul_ne_zero w y

variable [Fact p.Prime]

theorem arctan_mem (no : ¬p ∣ n^2+1) : arctan n ∈ unitDirections p := by
  refine ⟨_, _, direction_arctan n, ?_⟩
  have h := mt (ZMod.natCast_eq_zero_iff (n^2+1) p).mp no
  push_cast at *
  rwa [one_pow, add_comm]

theorem direction_nsmul (two : 2 < p) (e : (n:ZMod p)^2+1 = 0)
    (k : ℕ) (pos : 0 < k) :
    ∃ a b : ℤ, Direction (k • arctan n) a b ∧ (a:ZMod p) ≠ 0 ∧ (b:ZMod p) = (a:ZMod p)*n := by
  have nz : (2:ZMod p) ≠ 0 := by
    have d : ¬p ∣ 2 := fun h => two.not_ge (Nat.le_of_dvd (by decide : 0 < 2) h)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp d
  induction k, pos using Nat.le_induction with
  | base => exact ⟨1, n, by simpa using direction_arctan n, by simp, by simp⟩
  | succ k _ ih =>
    obtain ⟨a, b, h, l, r⟩ := ih
    rw [succ_nsmul]
    refine ⟨_, _, Direction.add h (direction_arctan n), ?_, ?_⟩
    · push_cast
      rw [r, show (a:ZMod p)*1-a*n*n = 2*a by linear_combination -(a:ZMod p)*e]
      exact mul_ne_zero nz l
    push_cast
    rw [r]
    linear_combination (a:ZMod p)*n*e

theorem nsmul_arctan_not_mem (two : 2 < p) (dv : p ∣ n^2+1) {k : ℕ} (pos : 0 < k) :
    k • arctan n ∉ unitDirections p := by
  have e := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at e
  obtain ⟨a, b, h, l, r⟩ := direction_nsmul two e k pos
  rintro ⟨u, v, g, w⟩
  have eq := congrArg (fun z : ℤ => (z:ZMod p)) (Direction.cross h g)
  push_cast at eq
  rw [r, mul_assoc] at eq
  apply w
  rw [mul_left_cancel₀ l eq]
  linear_combination (u:ZMod p)^2*e

theorem stronglyIrreducible_of {X n : ℕ} (big : 2 ≤ X) (h : HasNewPrimeFactorAbove 1 X n) :
    StronglyIrreducible n := by
  obtain ⟨p, hp, gt, dv, prior⟩ := h
  let : Fact p.Prime := ⟨hp⟩
  have hPiDivTwoMem : π/2 ∈ unitDirections p := ⟨0, 1, by simp [Direction], by simp⟩
  intro k pos z m u a low eq
  have inSet : ∀ i, arctan (u i) ∈ unitDirections p := fun i => arctan_mem (prior _ (low i))
  have hSumMem : (∑ i, a i • arctan (u i)) ∈ unitDirections p :=
    (unitDirections p).sum_mem fun i _ => (unitDirections p).zsmul_mem (inSet i) _
  apply nsmul_arctan_not_mem (big.trans_lt gt) dv pos
  rw [eq]
  exact (unitDirections p).add_mem ((unitDirections p).zsmul_mem hPiDivTwoMem _) hSumMem

theorem arctanIrreducible_of {n : ℕ} (h : StronglyIrreducible n) : ArctanIrreducible n := by
  intro m u a low
  simpa only [one_smul, zero_smul, zero_add, zsmul_eq_mul] using
    h 1 (by decide) 0 m u a (fun i => (low i).2)

theorem eventually_count_gt (P : ℕ → Prop) (hImplies : ∀ n, StronglyIrreducible n → P n) :
    ∀ᶠ x : ℝ in atTop, 0.557*x < countUpTo P ⌊x⌋₊ := by
  apply eventually_countUpTo_gt P (by norm_num) (by norm_num : (0.557:ℝ) < 0.5571)
  filter_upwards [dyadicCount_newPrime_ge (Or.inl rfl) (by decide : 4 ≤ 4),
      eventually_ge_atTop (1:ℕ)]
    with N h pos
  unfold Statements.dyadicCount at h
  apply h.trans
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨entry, g⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨entry, hImplies n (stronglyIrreducible_of (by omega : 2 ≤ 4*N) g)⟩

theorem strong_density : ∀ᶠ x : ℝ in atTop, 0.557*x < countUpTo StronglyIrreducible ⌊x⌋₊ :=
  eventually_count_gt StronglyIrreducible fun _ h => h

theorem irreducible_density : ∀ᶠ x : ℝ in atTop, 0.557*x < countUpTo ArctanIrreducible ⌊x⌋₊ :=
  eventually_count_gt ArctanIrreducible fun _ h => arctanIrreducible_of h

end
end B0141
