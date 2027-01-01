module

public import B0198.RamifiedCharacters.Core.Residues
public import B0198.RamifiedCharacters.Arithmetic.NormalizedIsotropy
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField

variable {D : Datum} {T : Set (Space D.n)}

theorem normalScale_spec (hT : IsStableLattice D.ρ T) :
    normalScale D T ≠ 0 ∧ (∀ x ∈ T, ∀ y ∈ T, ‖normalScale D T * D.β x y‖ ≤ 1) ∧
    (∃ x ∈ T, ∃ y ∈ T, normalScale D T * D.β x y = 1) ∧
    ∀ v : Place D.F, IsOld D.S v → ∀ (ψ : decomposition D.L v →* ℤˣ)
      (u w : B0198.Twists.cocycles (localTwist D.L D.ρ v ψ)), (∀ d, u.1 d ∈ T) →
      (∀ d, w.1 d ∈ T) → Submodule.Quotient.mk u ∈ D.C v ψ →
      Submodule.Quotient.mk w ∈ D.C v ψ →
      ∀ k : ℕ, 0 < k → ∃ b : decomposition D.L v → ZMod (2 ^ k), IsLocallyConstant b ∧
        ∀ g h, B0198.Twists.reduction k (normalScale D T * D.β (u.1 g)
          (localTwist D.L D.ρ v ψ g (w.1 h))) =
          b g + PadicInt.toZModPow k (B0198.Twists.cyclotomic D.L g.val) * b h - b (g * h) :=
  Classical.epsilon_spec (B0198.RamifiedCharacters.normalized_isotropy D.F D.L D.n D.ρ D.S
    D.C D.β D.ne D.iso T hT)

theorem normalScale_integral (hT : IsStableLattice D.ρ T) {x y : Space D.n} (hx : x ∈ Lat D T)
    (hy : y ∈ Lat D T) : ‖normalScale D T * D.β x y‖ ≤ 1 := by
  have base := (normalScale_spec hT).2.1
  unfold Lat at hx hy
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    induction hy using AddSubgroup.closure_induction with
    | mem y hy => exact base x hx y hy
    | zero => simp
    | add y z _ _ h1 h2 =>
      rw [map_add, mul_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)
    | neg y _ h => rw [map_neg, mul_neg, norm_neg]; exact h
  | zero => simp
  | add x z _ _ h1 h2 =>
    rw [map_add, LinearMap.add_apply, mul_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)
  | neg x _ h => rw [map_neg, LinearMap.neg_apply, mul_neg, norm_neg]; exact h

theorem exists_two_smul_of_mem_scaled {z : Space D.n} (h : z ∈ scaled D T 1) :
    ∃ u ∈ Lat D T, z = (2 : ℚ_[2]) • u := by
  obtain ⟨u, hu, e⟩ := AddSubgroup.mem_map.mp h
  refine ⟨u, hu, ?_⟩
  rw [← e]
  change (2 ^ 1) • u = (2 : ℚ_[2]) • u
  rw [pow_one, two_smul, two_smul]

theorem exists_betaResidue_eq_one (hT : IsStableLattice D.ρ T) :
    ∃ x y : Residue D T 1, betaResidue D T x y = 1 := by
  obtain ⟨-, -, ⟨x₀, hx₀, y₀, hy₀, h1⟩, -⟩ := normalScale_spec hT
  set c := normalScale D T
  let X₀ : Lat D T := ⟨x₀, AddSubgroup.subset_closure hx₀⟩
  let Y₀ : Lat D T := ⟨y₀, AddSubgroup.subset_closure hy₀⟩
  refine ⟨toResidue D T 1 X₀, toResidue D T 1 Y₀, ?_⟩
  let P := fun b : ZMod 2 => ∃ x₁ y₁ : Lat D T, toResidue D T 1 X₀ = toResidue D T 1 x₁ ∧
    toResidue D T 1 Y₀ = toResidue D T 1 y₁ ∧
    ∃ t : ℤ_[2], (t : ℚ_[2]) = c * D.β x₁ y₁ ∧ b = PadicInt.toZMod t
  obtain ⟨x₁, y₁, hx, hy, t, ht, hb⟩ := Classical.epsilon_spec (p := P)
    ⟨1, X₀, Y₀, rfl, rfl, 1, by rw [PadicInt.coe_one]; exact h1.symm, (map_one _).symm⟩
  change Classical.epsilon P = 1
  rw [hb]
  rw [toResidue_eq_iff] at hx hy
  obtain ⟨u, hu, eu⟩ := exists_two_smul_of_mem_scaled hx
  obtain ⟨w, hw, ew⟩ := exists_two_smul_of_mem_scaled hy
  have hx₁ : (x₁ : Space D.n) = x₀ + (2 : ℚ_[2]) • u := by
    rw [← eu]
    abel
  have hy₁ : (y₁ : Space D.n) = y₀ + (2 : ℚ_[2]) • w := by
    rw [← ew]
    abel
  let s₁ : ℤ_[2] := ⟨c * D.β u y₁, normalScale_integral hT hu y₁.2⟩
  let s₂ : ℤ_[2] := ⟨c * D.β x₀ w, normalScale_integral hT X₀.2 hw⟩
  have hβ : D.β x₀ y₁ = D.β x₀ y₀ + 2 * D.β x₀ w := by
    rw [hy₁, map_add, map_smul, smul_eq_mul]
  have key : t = 1 + 2 * (s₁ + s₂) := by
    apply PadicInt.ext
    rw [ht, hx₁]
    push_cast
    change c * D.β (x₀ + (2 : ℚ_[2]) • u) y₁ = 1 + 2 * (c * D.β u y₁ + c * D.β x₀ w)
    rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hβ]
    linear_combination h1
  rw [key, map_add, map_one, map_mul, map_ofNat]
  have e2 : (2 : ZMod 2) = 0 := by decide
  rw [e2, zero_mul, add_zero]

end B0198.Moment
