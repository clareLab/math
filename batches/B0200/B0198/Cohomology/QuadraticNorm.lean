module

public import B0198.Cohomology.QuadraticKernel
import Mathlib.Tactic.Abel

public section

namespace B0198.Cohomology

namespace DiscreteModule

variable {X : DiscreteModule} {H : Subgroup X.G} {τ : X.G} {x : X.A}

theorem factor_cocycle (ho : IsOpen (H : Set X.G)) (hi : H.index = 2)
    (hx : X.Invariants ⊤ x) : IsTwoCocycle (X.factorSet H x) := by
  classical
  constructor
  · have hm : IsLocallyConstant (fun g : X.G => g ∈ H) := by
      simpa using cosetChoice ho True False
    exact (hm.comp_continuous continuous_fst).comp₂ (hm.comp_continuous continuous_snd)
      (fun p q => if p ∨ q then (0 : X.A) else x)
  · intro g h k
    by_cases hg : g ∈ H <;> by_cases hh : h ∈ H <;> by_cases hk : k ∈ H <;>
      simp [factorSet, Subgroup.mul_mem_iff_of_index_two hi, hg, hh, hk, hx g (by simp)]

theorem norm_of_boundary (hi : H.index = 2) (hτ : τ ∉ H) (h₁ : FirstVanishing X H)
    (hb : IsBoundary (X.factorSet H x)) : ∃ y, X.Invariants H y ∧ x = y + τ • y := by
  obtain ⟨b, hb, db⟩ := hb
  have hc : IsLocallyConstant (fun g : H => b g) := hb.comp_continuous continuous_subtype_val
  have dh (g h : H) : b (g * h) = b g + g.val • b h := by
    have e := db g h
    rw [factorSet, ite_eq_left (.inl g.property), sub_eq_zero] at e
    exact e.symm
  obtain ⟨u, hu⟩ := h₁ _ hc dh
  let a (g : X.G) := b g - (u - g • u)
  have da (g h : X.G) : a g + g • a h - a (g * h) = X.factorSet H x g h := by
    rw [← db]
    simp only [a, smul_sub, mul_smul]
    abel
  have az (g : X.G) (hg : g ∈ H) : a g = 0 := sub_eq_zero.mpr (hu ⟨g, hg⟩)
  have eq (g : X.G) (hg : g ∉ H) : a g = a τ := by
    have hm : τ⁻¹ * g ∈ H := by
      rw [Subgroup.mul_mem_iff_of_index_two hi, H.inv_mem_iff]
      exact iff_of_false hτ hg
    have e := da τ (τ⁻¹ * g)
    rw [az _ hm, mul_inv_cancel_left, smul_zero, add_zero, factorSet,
      ite_eq_left (.inr hm), sub_eq_zero] at e
    exact e.symm
  refine ⟨a τ, ?_, ?_⟩
  · intro g hg
    have hm : g * τ ∉ H := by simp [Subgroup.mul_mem_iff_of_index_two hi, hg, hτ]
    have e := da g τ
    rw [az _ hg, zero_add, eq _ hm, factorSet, ite_eq_left (.inl hg), sub_eq_zero] at e
    exact e
  · have e := da τ τ
    rw [az _ (Subgroup.mul_self_mem_of_index_two hi τ), sub_zero, factorSet,
      ite_eq_right (not_or.mpr ⟨hτ, hτ⟩)] at e
    exact e.symm

theorem boundary_of_norm (ho : IsOpen (H : Set X.G)) (hi : H.index = 2)
    (hτ : τ ∉ H) {y : X.A} (hy : X.Invariants H y) :
    IsBoundary (X.factorSet H (y + τ • y)) := by
  classical
  refine ⟨fun g => if g ∈ H then 0 else y, cosetChoice ho _ _, ?_⟩
  intro g h
  by_cases hg : g ∈ H
  · by_cases hh : h ∈ H <;>
      simp [factorSet, Subgroup.mul_mem_iff_of_index_two hi, hg, hh, hy g hg]
  · have hm : τ⁻¹ * g ∈ H := by
      rw [Subgroup.mul_mem_iff_of_index_two hi, H.inv_mem_iff]
      exact iff_of_false hτ hg
    have e : g • y = τ • y := by
      simpa only [mul_smul, inv_smul_eq_iff] using hy _ hm
    by_cases hh : h ∈ H <;>
      simp [factorSet, Subgroup.mul_mem_iff_of_index_two hi, hg, hh, e]

end DiscreteModule

theorem quadraticNorm : Statements.QuadraticNorm := by
  intro K L _ _ _ _ X H ho hi τ hτ x hx
  refine ⟨DiscreteModule.factor_cocycle ho hi hx,
    DiscreteModule.norm_of_boundary hi hτ (subgroupHilbertNinety H ho), ?_⟩
  rintro ⟨y, hy, rfl⟩
  exact DiscreteModule.boundary_of_norm ho hi hτ hy

end B0198.Cohomology
