module

public import B0192.LocallyIndicable.Basic
public import B0192.Reduction
public import B0192.Tree.Generation
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace B0192

universe u

open MulAction SimpleGraph

theorem exists_ne_zero_forall_eq_zero {N : Type*} [Fintype N] [Nonempty N] (Γ : SimpleGraph N)
    (hΓ : Γ.IsAcyclic) (f : Γ.edgeSet → (N → ℚ) →ₗ[ℚ] ℚ) :
    ∃ l : N → ℚ, l ≠ 0 ∧ ∀ e, f e l = 0 := by
  classical
  let _ : Fintype Γ.edgeSet := Fintype.ofFinite _
  have hcard : Fintype.card Γ.edgeSet < Fintype.card N := by
    have h := hΓ.ncard_edgeSet_add_one_le_card
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
    omega
  have hker : LinearMap.ker (LinearMap.pi f) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card]
    exact hcard
  obtain ⟨l, hl, hl0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨l, hl0, fun e => ?_⟩
  have := congrFun (LinearMap.mem_ker.1 hl) e
  simpa using this

namespace TreeAction

variable {H : Type u} [Group H] (T : TreeAction H)

theorem conj_mem_stabilizer {s : H} {y : T.V} (hs : s ∈ stabilizer H y) (g : H) :
    g⁻¹ * s * g ∈ stabilizer H (g⁻¹ • y) := by
  have hs' : s • y = y := hs
  rw [mem_stabilizer_iff, mul_smul, mul_smul, smul_inv_smul, hs']

theorem exists_monoidHom_of_representatives {R : Finset T.V} (hR : T.IsRepresentativeTree R)
    (hcov : ∀ v, ∃ g : H, ∃ r ∈ R, v = g • r) (hE : T.EdgesCovered R) (c : T.V → H → ℚ)
    (hadd : ∀ r ∈ R, IsAddOn (stabilizer H r) (c r))
    (hedge : ∀ r ∈ R, ∀ r' ∈ R, T.graph.Adj r r' →
      ∀ s ∈ stabilizer H r ⊓ stabilizer H r', c r s = c r' s) :
    ∃ χ : H →* Multiplicative ℚ, ∀ r ∈ R, ∀ s ∈ stabilizer H r,
      Multiplicative.toAdd (χ s) = c r s := by
  classical
  choose γ ρ hρ hv using hcov
  have hρsmul : ∀ (h : H) v, ρ (h • v) = ρ v := by
    intro h v
    symm
    refine hR.1 (ρ v) (hρ v) (ρ (h • v)) (hρ (h • v)) ((γ (h • v))⁻¹ * h * γ v) ?_
    rw [mul_smul, mul_smul, ← hv v, inv_smul_eq_iff, ← hv (h • v)]
  have hρR : ∀ r ∈ R, ρ r = r := fun r hr =>
    (hR.1 r hr (ρ r) (hρ r) (γ r)⁻¹ (by rw [inv_smul_eq_iff]; exact hv r)).symm
  have hγR : ∀ r ∈ R, γ r ∈ stabilizer H r := by
    intro r hr
    have := hv r
    rw [hρR r hr] at this
    exact this.symm
  have hmem : ∀ x s, s ∈ stabilizer H x → (γ x)⁻¹ * s * γ x ∈ stabilizer H (ρ x) := by
    intro x s hs
    have := T.conj_mem_stabilizer hs (γ x)
    rwa [inv_smul_eq_iff.2 (hv x)] at this
  let C : T.V → H → ℚ := fun x s => c (ρ x) ((γ x)⁻¹ * s * γ x)
  have hmulC : ∀ x s t, s ∈ stabilizer H x → t ∈ stabilizer H x →
      C x (s * t) = C x s + C x t := by
    intro x s t hs ht
    show c (ρ x) _ = c (ρ x) _ + c (ρ x) _
    rw [show (γ x)⁻¹ * (s * t) * γ x = ((γ x)⁻¹ * s * γ x) * ((γ x)⁻¹ * t * γ x) by group]
    exact hadd (ρ x) (hρ x) _ (hmem x s hs) _ (hmem x t ht)
  have hequivC : ∀ (h : H) (x : T.V) (s : H), s ∈ stabilizer H x →
      C (h • x) (h * s * h⁻¹) = C x s := by
    intro h x s hs
    show c (ρ (h • x)) ((γ (h • x))⁻¹ * (h * s * h⁻¹) * γ (h • x)) =
      c (ρ x) ((γ x)⁻¹ * s * γ x)
    rw [hρsmul h x]
    have ht : (γ x)⁻¹ * h⁻¹ * γ (h • x) ∈ stabilizer H (ρ x) := by
      rw [mem_stabilizer_iff, mul_smul, mul_smul, ← hρsmul h x, ← hv (h • x), inv_smul_smul,
        inv_smul_eq_iff, hρsmul h x]
      exact hv x
    rw [show (γ (h • x))⁻¹ * (h * s * h⁻¹) * γ (h • x) =
      ((γ x)⁻¹ * h⁻¹ * γ (h • x))⁻¹ * ((γ x)⁻¹ * s * γ x) * ((γ x)⁻¹ * h⁻¹ * γ (h • x)) by
        group]
    exact IsAddOn.conj_eq (hadd (ρ x) (hρ x)) ht (hmem x s hs)
  have hedgeC : ∀ x y : T.V, T.graph.Adj x y → ∀ s, s ∈ stabilizer H x →
      s ∈ stabilizer H y → C x s = C y s := by
    intro x y hxy s hsx hsy
    have hx : x = γ x • ρ x := hv x
    have hadj : T.graph.Adj (ρ x) ((γ x)⁻¹ • y) := by
      refine T.adj_of_smul (h := γ x) ?_
      rw [smul_inv_smul, ← hx]
      exact hxy
    obtain ⟨σ, hσ, r', hr', hrr', hy'⟩ := hE (ρ x) (hρ x) _ hadj
    have hy : y = (γ x * σ) • r' := by rw [mul_smul, ← hy', smul_inv_smul]
    have hρy : ρ y = r' := by rw [hy, hρsmul, hρR r' hr']
    have hτ : (γ x * σ)⁻¹ * γ y ∈ stabilizer H r' := by
      rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, ← hρy, ← hv y, hρy, ← hy]
    have hs' : (γ x)⁻¹ * s * γ x ∈ stabilizer H (ρ x) := hmem x s hsx
    have hu₁ : σ⁻¹ * ((γ x)⁻¹ * s * γ x) * σ ∈ stabilizer H (ρ x) :=
      Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hσ) hs') hσ
    have hu₂ : σ⁻¹ * ((γ x)⁻¹ * s * γ x) * σ ∈ stabilizer H r' := by
      have := T.conj_mem_stabilizer hsy (γ x * σ)
      rw [show (γ x * σ)⁻¹ • y = r' by rw [hy, inv_smul_smul]] at this
      rw [show σ⁻¹ * ((γ x)⁻¹ * s * γ x) * σ = (γ x * σ)⁻¹ * s * (γ x * σ) by group]
      exact this
    have h1 : C x s = c (ρ x) (σ⁻¹ * ((γ x)⁻¹ * s * γ x) * σ) :=
      (IsAddOn.conj_eq (hadd (ρ x) (hρ x)) hσ hs').symm
    have h2 : C y s = c r' (σ⁻¹ * ((γ x)⁻¹ * s * γ x) * σ) := by
      show c (ρ y) ((γ y)⁻¹ * s * γ y) = _
      rw [hρy, show (γ y)⁻¹ * s * γ y = ((γ x * σ)⁻¹ * γ y)⁻¹ *
        (σ⁻¹ * ((γ x)⁻¹ * s * γ x) * σ) * ((γ x * σ)⁻¹ * γ y) by group]
      exact IsAddOn.conj_eq (hadd r' hr') hτ hu₂
    rw [h1, h2]
    exact hedge (ρ x) (hρ x) r' hr' hrr' _ ⟨hu₁, hu₂⟩
  obtain ⟨χ, hχ⟩ := exists_monoidHom_extending hmulC hequivC hedgeC
  refine ⟨χ, fun r hr s hs => ?_⟩
  rw [hχ r s hs]
  show c (ρ r) ((γ r)⁻¹ * s * γ r) = c r s
  rw [hρR r hr]
  exact IsAddOn.conj_eq (hadd r hr) (hγR r hr) hs

end TreeAction

end B0192
