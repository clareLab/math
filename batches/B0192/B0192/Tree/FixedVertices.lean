module

public import B0192.Tree.StabilizerExtension
public import B0192.Tree.KernelTransversal

public section

namespace B0192.TreeAction

open MulAction

universe u

variable {H : Type u} [Group H] (T : TreeAction H)

theorem trivial_stabilizer_outside
    (hg : Subgroup.closure {g : H | ∃ v : T.V, g • v = v} = ⊤)
    (ht : ∀ x y, T.graph.Adj x y → ∀ g : H, g • x = x → g • y = y → g = 1)
    (S : Set T.V) (hs : ∀ (g : H) (x : T.V), g • x ∈ S ↔ x ∈ S)
    (hn : ∀ f : H →* H, (∀ x ∈ S, ∀ h : H, h • x = x → f h = 1) → ∀ h, f h = 1)
    (x : T.V) (hx : x ∉ S) (h : H) (hh : h • x = x) : h = 1 := by
  classical
  obtain ⟨R, _, hc, he⟩ := T.exists_stabilizer_extension hg ht
  let φ (r : R) : stabilizer H r.val →* H :=
    if r.val ∈ S then 1 else (stabilizer H r.val).subtype
  obtain ⟨f, hf⟩ := he H φ
  have hm (r : R) (a g : H) (ha : a • (g • r.val) = g • r.val) :
      g⁻¹ * a * g ∈ stabilizer H r.val := by
    rw [mem_stabilizer_iff, mul_smul, mul_smul, ha, inv_smul_smul]
  have hz : ∀ a, f a = 1 := by
    apply hn
    intro y hy a ha
    obtain ⟨g, r, hr, rfl⟩ := hc y
    have hr' : r ∈ S := (hs g r).mp hy
    have h₁ := hf ⟨r, hr⟩ ⟨_, hm ⟨r, hr⟩ a g ha⟩
    have h₂ : (f g)⁻¹ * f a * f g = 1 := by
      simpa only [φ, ite_eq_left hr', MonoidHom.one_apply, map_mul, map_inv] using h₁
    have ht' := congrArg (fun z => f g * z * (f g)⁻¹) h₂
    simpa [mul_assoc] using ht'
  obtain ⟨g, r, hr, rfl⟩ := hc x
  have hr' : r ∉ S := fun h => hx ((hs g r).mpr h)
  have heq : g⁻¹ * h * g = 1 := by
    have h₁ := hf ⟨r, hr⟩ ⟨_, hm ⟨r, hr⟩ h g hh⟩
    rw [hz] at h₁
    simp only [φ, ite_eq_right hr'] at h₁
    exact h₁.symm
  have ht' := congrArg (fun z => g * z * g⁻¹) heq
  simpa [mul_assoc] using ht'

end B0192.TreeAction
