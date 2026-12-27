module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finite

@[expose] public section

namespace B0169

open Module

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

theorem exists_isCompl_slope (ρ : E → ℕ) (hzero : ρ 0 = 0) (hadd : ∀ u w, ρ (u + w) ≤ ρ u + ρ w)
    (c : ℕ) : ∃ D₀ E' : Submodule K E, IsCompl D₀ E' ∧ (∀ v ∈ D₀, ρ v ≤ c * finrank K D₀) ∧
      ∀ D ≤ E', D ≠ ⊥ → ∃ v ∈ D, c * finrank K D < ρ v := by
  classical
  let P : ℕ → Prop := fun t => ∃ D : Submodule K E, finrank K D = t ∧ ∀ v ∈ D, ρ v ≤ c * t
  have hP0 : P 0 := ⟨⊥, finrank_bot K E, fun v hv => by
    rw [Submodule.mem_bot] at hv
    rw [hv, hzero]
    exact Nat.zero_le _⟩
  obtain ⟨D₀, hD₀, hρ⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le _) hP0
  obtain ⟨E', hE'⟩ := Submodule.exists_isCompl D₀
  refine ⟨D₀, E', hE', fun v hv => hD₀ ▸ hρ v hv, fun D hD hD0 => ?_⟩
  by_contra hall
  push Not at hall
  have hdisj : D₀ ⊓ D = ⊥ := eq_bot_iff.2 fun x hx =>
    hE'.disjoint.le_bot ⟨hx.1, hD hx.2⟩
  have hfin := Submodule.finrank_sup_add_finrank_inf_eq D₀ D
  rw [hdisj, finrank_bot, add_zero] at hfin
  have hPsum : P (Nat.findGreatest P (finrank K E) + finrank K D) := by
    refine ⟨D₀ ⊔ D, by rw [hfin, hD₀], fun w hw => ?_⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hw
    calc ρ (y + z) ≤ ρ y + ρ z := hadd y z
      _ ≤ c * Nat.findGreatest P (finrank K E) + c * finrank K D := add_le_add (hρ y hy) (hall z hz)
      _ = _ := by ring
  have hle : Nat.findGreatest P (finrank K E) + finrank K D ≤ finrank K E := by
    rw [← hD₀, ← hfin]
    exact Submodule.finrank_le _
  have hpos : 0 < finrank K D := Submodule.one_le_finrank_iff.2 hD0
  have := Nat.le_findGreatest hle hPsum
  omega

end B0169
