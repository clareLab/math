module

public import B0193.Algebra.CompactExtension

public section

namespace B0193

theorem dense_scalar_extension : Statements.DenseScalarExtension := by
  intro A R M _ _ _ _ _ _ _ _ _ _ _ _ e he h
  have hex : ∃ F : R × M → M, Continuous F ∧ ∀ a x, F (e a, x) = a • x := by
    have hg : ∀ U : AddSubgroup M, IsOpen (U : Set M) → ∃ f : R × M → M ⧸ U,
        Continuous f ∧ ∀ t : A × M, f (Prod.map e id t) = QuotientAddGroup.mk (t.1 • t.2) := by
      intro U ho
      obtain ⟨f, hf, heq⟩ := h U ho
      exact ⟨f, hf, fun t => heq _ _⟩
    obtain ⟨F, hF, heq⟩ := compact_extension _ (he.prodMap denseRange_id)
      (fun t : A × M => t.1 • t.2) hg
    exact ⟨F, hF, fun a x => heq (a, x)⟩
  obtain ⟨F, hF, heq⟩ := hex
  have hon (x : M) : F (1, x) = x := by simpa using heq 1 x
  have hze (x : M) : F (0, x) = 0 := by simpa using heq 0 x
  have hz (r : R) : F (r, 0) = 0 := by
    induction r using he.induction_on
    · exact isClosed_eq (hF.comp (continuous_id.prodMk continuous_const)) continuous_const
    · rename_i a
      rw [heq, smul_zero]
  have ha (r : R) (x y : M) : F (r, x + y) = F (r, x) + F (r, y) := by
    induction r using he.induction_on
    · apply isClosed_eq <;> fun_prop
    · rename_i a
      rw [heq, heq, heq, smul_add]
  have hs (r s : R) (x : M) : F (r + s, x) = F (r, x) + F (s, x) := by
    induction r, s using he.induction_on₂
    · apply isClosed_eq <;> fun_prop
    · rename_i a b
      rw [← map_add, heq, heq, heq, add_smul]
  have hm (r s : R) (x : M) : F (r * s, x) = F (r, F (s, x)) := by
    induction r, s using he.induction_on₂
    · apply isClosed_eq <;> fun_prop
    · rename_i a b
      rw [← map_mul, heq, heq, heq, mul_smul]
  let μ : Module R M :=
    { smul := fun r x => F (r, x)
      one_smul := hon
      zero_smul := hze
      smul_zero := hz
      smul_add := ha
      add_smul := hs
      mul_smul := hm }
  refine ⟨μ, ⟨⟨hF⟩, heq⟩, ?_⟩
  intro ν hν
  let := ν
  let : ContinuousSMul R M := hν.1
  apply Module.ext'
  intro r x
  change r • x = F (r, x)
  induction r using he.induction_on
  · apply isClosed_eq <;> fun_prop
  · rename_i a
    exact (hν.2 a x).trans (heq a x).symm

end B0193
