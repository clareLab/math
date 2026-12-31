module

public import B0198.RamifiedCharacters.Algebra.TwistedGeneratingSpan
public import B0198.RamifiedCharacters.Algebra.PadicLatticeBasis

public section

namespace B0198.RamifiedCharacters

theorem twisted_lattice : Statements.TwistedLattice := by
  intro p _ n G I _ _ _ _ _ _ V ρ χ cont split T c cc hc gen w b L
  let R := fun g => (T g).restrictScalars ℤ_[p]
  obtain ⟨one, mul⟩ := twisted_action_mul ρ χ
  obtain ⟨stable, _, points, vals, _⟩ :=
    affine_difference_span R one mul c hc w b
  refine ⟨?_, ?_, points, vals⟩
  · obtain ⟨⟨U, _, op, fg⟩, basis⟩ := padic_lattice_basis p n
    apply basis L
    · let A (i j : I) (a : Bool) (g : G) :=
        sign a (ρ g (w i)) - c g - w j
      let S := ⋃ i, ⋃ j, ⋃ a, Set.range (A i j a)
      have compact : IsCompact S := by
        refine isCompact_iUnion fun i => isCompact_iUnion fun j =>
          isCompact_iUnion fun a => isCompact_range ?_
        have h : Continuous fun g => ρ g (w i) :=
          cont.comp (continuous_id.prodMk continuous_const)
        cases a
        · exact (h.sub cc).sub continuous_const
        exact (h.neg.sub cc).sub continuous_const
      apply (compact_span ⟨U, op, fg⟩ S compact).of_le
      apply Submodule.span_le.mpr
      rintro x ⟨g, i, j, rfl⟩
      apply Submodule.subset_span
      refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ?_⟩⟩
      change ∃ a, T g (w i) - c g - w j ∈ Set.range (A i j a)
      rcases Int.units_eq_one_or (χ g) with h | h
      · exact ⟨false, g, by simp [T, A, sign, h]⟩
      exact ⟨true, g, by simp [T, A, sign, h]⟩
    have top := twisted_generating_span ρ χ split c hc gen w
    unfold affineDifferenceSpan at top
    apply top_unique
    rw [← top]
    exact Submodule.span_mono (fun _ hx => Submodule.subset_span hx)
  intro g x hx
  have h : T g x ∈ L := stable g x hx
  rcases Int.units_eq_one_or (χ g) with e | e <;> simpa [T, e] using h

end B0198.RamifiedCharacters
