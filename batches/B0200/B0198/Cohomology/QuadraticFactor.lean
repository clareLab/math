module

public import B0198.Cohomology.FactorOrder

public section

namespace B0198.Cohomology

theorem quadraticFactor : Statements.QuadraticFactor := by
  intro K _ _ a b
  let L := AlgebraicClosure K
  let i := algebraMap K L
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (i a.val) zero_lt_two
  have nu : u ≠ 0 := by
    intro h
    apply a.ne_zero
    apply i.injective
    rw [← hu, h, zero_pow (by decide : 2 ≠ 0), map_zero]
  let J := MulAction.stabilizer Gal(L/K) u
  have hj : IsOpen (J : Set Gal(L/K)) := stabilizer_isOpen_of_isIntegral u
  have gen : IsQuadraticGenerator J ⊤ u := by
    refine ⟨nu, fun g hg => MulAction.mem_stabilizer_iff.mp hg, fun g _ hg => ?_⟩
    have e : g u ^ 2 = u ^ 2 := by rw [← map_pow, hu]; exact g.commutes _
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp e).resolve_left
      (fun he => hg (MulAction.mem_stabilizer_iff.mpr he))
  let x : (absoluteUnits K).A := Additive.ofMul (Units.map i.toMonoidHom b)
  have hx : (absoluteUnits K).Invariants ⊤ x := by
    intro g _
    exact congrArg Additive.ofMul (Units.ext (AlgEquiv.commutes g b.val))
  have hb : unitValue (K := K) (L := L) x = i b.val := rfl
  have h := factor_two hj gen hx
  refine ⟨_, h.1, h.2, factor_norm_base hj gen hx hu hb, ?_⟩
  intro k _ j
  constructor
  · rintro ⟨f, r, hf, hr, h⟩
    exact (factor_norm_map hj gen hx hu hb hf hr).mp h
  · intro h
    obtain ⟨f, hf⟩ := extend_embedding j
    obtain ⟨r, hr, _⟩ := fieldLocalization K k j f hf
    exact ⟨f, r, hf, hr, (factor_norm_map hj gen hx hu hb hf hr).mpr h⟩

end B0198.Cohomology
