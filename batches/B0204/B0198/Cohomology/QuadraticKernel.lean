module

public import B0198.Cohomology.Normalization
public import B0198.Cohomology.OpenSubgroup
import Mathlib.Tactic.Abel

public section

namespace B0198.Cohomology

namespace DiscreteModule

variable {X : DiscreteModule} {H : Subgroup X.G} {c : X.Two} {τ : X.G}

theorem right_coset (hi : H.index = 2) (hτ : τ ∉ H) (hc : IsTwoCocycle c)
    (hz : ∀ g h, h ∈ H → c g h = 0) (g h : X.G) (hh : h ∉ H) : c g h = c g τ := by
  have hm : τ⁻¹ * h ∈ H := by
    rw [Subgroup.mul_mem_iff_of_index_two hi, H.inv_mem_iff]
    exact iff_of_false hτ hh
  have e := hc.2 g τ (τ⁻¹ * h)
  rw [hz _ _ hm, hz _ _ hm, mul_inv_cancel_left, smul_zero, zero_add, add_zero] at e
  exact e.symm

theorem normalize_left (ho : IsOpen (H : Set X.G)) (hi : H.index = 2)
    (h₁ : FirstVanishing X H) (hτ : τ ∉ H) (hc : IsTwoCocycle c)
    (hz : ∀ g h, h ∈ H → c g h = 0) :
    ∃ b : X.One, IsLocallyConstant b ∧ ∀ g h, g ∈ H ∨ h ∈ H → X.d₁ b g h = c g h := by
  classical
  have hf : IsLocallyConstant (fun g : H => c g τ) :=
    hc.1.comp_continuous (continuous_subtype_val.prodMk continuous_const)
  have df (g h : H) : c (g * h) τ = c g τ + g.val • c h τ := by
    have hm : h.val * τ ∉ H := by
      simp [Subgroup.mul_mem_iff_of_index_two hi, h.property, hτ]
    have e := hc.2 g.val h.val τ
    rw [hz _ _ h.property, zero_add, right_coset hi hτ hc hz _ _ hm, add_comm] at e
    exact e
  obtain ⟨u, hu⟩ := h₁ _ hf df
  refine ⟨fun g => if g ∈ H then 0 else -u, cosetChoice ho _ _, ?_⟩
  intro g h e
  by_cases hh : h ∈ H
  · simp [d₁, hh, Subgroup.mul_mem_iff_of_index_two hi, hz _ _ hh]
  · have hg := e.resolve_right hh
    have eq : c g τ = u - g • u := hu ⟨g, hg⟩
    rw [right_coset hi hτ hc hz _ _ hh, eq]
    simp [d₁, hh, hg, Subgroup.mul_mem_iff_of_index_two hi]
    abel

theorem invariant_factor (hi : H.index = 2) (hτ : τ ∉ H) (hc : IsTwoCocycle c)
    (hz : ∀ g h, g ∈ H ∨ h ∈ H → c g h = 0) :
    X.Invariants ⊤ (c τ τ) ∧ c = X.factorSet H (c τ τ) := by
  have right := right_coset hi hτ hc (fun g h hh => hz g h (.inr hh))
  have left (g : X.G) (hg : g ∉ H) : c g τ = c τ τ := by
    have hm : τ⁻¹ * g ∈ H := by
      rw [Subgroup.mul_mem_iff_of_index_two hi, H.inv_mem_iff]
      exact iff_of_false hτ hg
    have hn : τ⁻¹ * g * τ ∉ H := by
      rw [Subgroup.mul_mem_iff_of_index_two hi]
      exact fun h => hτ (h.mp hm)
    have e := hc.2 τ (τ⁻¹ * g) τ
    rw [hz _ _ (.inr hm), hz _ _ (.inl hm), mul_inv_cancel_left, smul_zero,
      zero_add, zero_add, right _ _ hn] at e
    exact e
  constructor
  · intro g _
    have e := hc.2 g τ τ
    rw [hz _ _ (.inr (Subgroup.mul_self_mem_of_index_two hi τ)), add_zero] at e
    by_cases hg : g ∈ H
    · have h : g * τ ∉ H := by simp [Subgroup.mul_mem_iff_of_index_two hi, hg, hτ]
      rw [hz _ _ (.inl hg), zero_add, left _ h] at e
      exact e.symm
    · have h : g * τ ∈ H := (Subgroup.mul_mem_iff_of_index_two hi).mpr (iff_of_false hg hτ)
      rw [hz _ _ (.inl h), add_zero, left _ hg] at e
      exact e.symm
  · funext g h
    unfold factorSet
    split
    · exact hz _ _ ‹_›
    · rename_i hn
      exact (right g h (not_or.mp hn).2).trans (left g (not_or.mp hn).1)

end DiscreteModule

theorem quadraticKernel : Statements.QuadraticKernel := by
  intro K L _ _ _ _ X H ho hi c hc hs
  obtain ⟨τ, hτ, _⟩ := Subgroup.index_eq_two_iff_exists_notMem_and.mp hi
  obtain ⟨a, ha, da⟩ := DiscreteModule.normalize ho hi hc hs
  have hc' := DiscreteModule.subtract_boundary hc ha
  have hz : ∀ g h, h ∈ H → (c - X.d₁ a) g h = 0 :=
    fun g h e => sub_eq_zero.mpr (da g h e).symm
  obtain ⟨b, hb, db⟩ := DiscreteModule.normalize_left ho hi
    (subgroupHilbertNinety H ho) hτ hc' hz
  have hc'' := DiscreteModule.subtract_boundary hc' hb
  obtain ⟨hinv, he⟩ := DiscreteModule.invariant_factor hi hτ hc''
    (fun g h e => sub_eq_zero.mpr (db g h e).symm)
  refine ⟨_, hinv, a + b, ha.add hb, fun g h => ?_⟩
  rw [← he]
  simp only [Pi.add_apply, Pi.sub_apply, DiscreteModule.d₁, smul_add]
  abel

end B0198.Cohomology
