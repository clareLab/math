module

public import B0198.RamifiedCharacters.Algebra.PadicLatticeBasis
import Mathlib.NumberTheory.Padics.ProperSpace

public section

namespace B0198.RamifiedCharacters

theorem exists_integral_conjugate {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    {n : ℕ} (ρ : G →* (Fin n → ℚ_[2]) →ₗ[ℚ_[2]] (Fin n → ℚ_[2]))
    (cont : Continuous (fun t : G × (Fin n → ℚ_[2]) => ρ t.1 t.2)) :
    ∃ e : (Fin n → ℚ_[2]) ≃ₗ[ℚ_[2]] (Fin n → ℚ_[2]), ∀ g x, (∀ i, ‖x i‖ ≤ 1) →
      ∀ i, ‖e.symm (ρ g (e x)) i‖ ≤ 1 := by
  classical
  obtain ⟨⟨U, -, op, fg⟩, basis⟩ := padic_lattice_basis 2 n
  let ι : (Fin n → ℤ_[2]) → (Fin n → ℚ_[2]) := fun z i => (z i : ℚ_[2])
  have ιc : Continuous ι :=
    continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  let S := Set.range fun t : G × (Fin n → ℤ_[2]) => ρ t.1 (ι t.2)
  have compact : IsCompact S :=
    isCompact_range (cont.comp (continuous_fst.prodMk (ιc.comp continuous_snd)))
  let M := Submodule.span ℤ_[2] S
  have ball : ∀ x : Fin n → ℚ_[2], (∀ i, ‖x i‖ ≤ 1) → x ∈ M := by
    intro x hx
    apply Submodule.subset_span
    exact ⟨(1, fun i => ⟨x i, hx i⟩), by simp [ι]⟩
  have full : Submodule.span ℚ_[2] (M : Set (Fin n → ℚ_[2])) = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    rw [pi_eq_sum_univ x]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    apply ball
    intro j
    split_ifs <;> simp
  obtain ⟨e, he⟩ := basis M (compact_span ⟨U, op, fg⟩ S compact) full
  have stable : ∀ g, ∀ y ∈ M, ρ g y ∈ M := by
    intro g y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨h, b⟩, rfl⟩ := hy
      apply Submodule.subset_span
      exact ⟨(g * h, b), by simp [map_mul]⟩
    | zero => simp
    | add a b _ _ ha hb =>
      rw [map_add]
      exact M.add_mem ha hb
    | smul c a _ ha =>
      rw [LinearMap.map_smul_of_tower]
      exact M.smul_mem c ha
  refine ⟨e, fun g x hx i => ?_⟩
  have h1 : e x ∈ (M : Set (Fin n → ℚ_[2])) := by
    rw [he]
    exact ⟨x, hx, rfl⟩
  have h2 : ρ g (e x) ∈ (M : Set (Fin n → ℚ_[2])) := stable g _ h1
  rw [he] at h2
  obtain ⟨b, hb, eb⟩ := h2
  rw [← eb, LinearEquiv.symm_apply_apply]
  exact hb i

end B0198.RamifiedCharacters
