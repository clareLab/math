module

public import B0198.Cohomology.FactorBaseChange

public section

namespace B0198.Cohomology

open IntermediateField

theorem quadraticSplittingTest : Statements.QuadraticSplittingTest := by
  intro K _ _ c hc J ho hi h
  obtain ⟨x, hx, ex⟩ := quadraticKernel K (AlgebraicClosure K) J ho hi c hc h
  have hj : J.relIndex ⊤ = 2 := by rw [Subgroup.relIndex_top_right, hi]
  obtain ⟨u, hu⟩ := quadraticGenerator K (AlgebraicClosure K) J ⊤ ho le_top hj
  have ha : u ^ 2 ∈ fixedField (⊤ : Subgroup Gal(AlgebraicClosure K/K)) := by
    rw [mem_fixedField_iff]
    intro g _
    rw [map_pow]
    by_cases hg : g ∈ J
    · rw [hu.2.1 g hg]
    · rw [hu.2.2 g trivial hg, neg_sq]
  have hb : unitValue (K := K) (L := AlgebraicClosure K) x ∈
      fixedField (⊤ : Subgroup Gal(AlgebraicClosure K/K)) := unit_fixed hx
  rw [InfiniteGalois.fixedField_bot] at ha hb
  obtain ⟨a, ea⟩ := mem_bot.mp ha
  obtain ⟨b, eb⟩ := mem_bot.mp hb
  have na : a ≠ 0 := fun e => pow_ne_zero 2 hu.1 (ea.symm.trans (by rw [e, map_zero]))
  have nb : b ≠ 0 := fun e => x.toMul.ne_zero (eb.symm.trans (by rw [e, map_zero]))
  refine ⟨Units.mk0 a na, Units.mk0 b nb, ?_⟩
  intro k _ i
  obtain ⟨f, hf⟩ := extend_embedding i
  obtain ⟨r, hr, _⟩ := fieldLocalization K k i f hf
  have he := r.pull_boundary ex
  rw [map_sub] at he
  have eq := he.add_iff (b := r.pull ((absoluteUnits K).factorSet J x))
  rw [sub_add_cancel] at eq
  refine Iff.trans ?_ (eq.trans (factor_norm_map ho hu hx ea.symm eb.symm hf hr))
  exact ⟨fun hs => embeddingIndependence K k i c hc hs f r hf hr,
    fun hs => ⟨f, r, hf, hr, hs⟩⟩

end B0198.Cohomology
