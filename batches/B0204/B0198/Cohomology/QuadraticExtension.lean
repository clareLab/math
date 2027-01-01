module

public import B0198.Cohomology.FactorNorm

public section

namespace B0198.Cohomology

open IntermediateField NumberField

theorem quadratic_extension {K : Type} [Field K] [NumberField K]
    (a : Kˣ) (na : ¬ ∃ x : K, x ^ 2 = a.val) :
    ∃ H : Subgroup Gal(AlgebraicClosure K/K), IsOpen (H : Set Gal(AlgebraicClosure K/K)) ∧
      H.index = 2 ∧ let E := fixedField H
      ∃ (_ : NumberField E) (x : E), x ^ 2 = algebraMap K E a.val := by
  let L := AlgebraicClosure K
  let i := algebraMap K L
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (i a.val) zero_lt_two
  have nu : u ≠ 0 := by
    intro h
    apply a.ne_zero
    apply i.injective
    rw [← hu, h, zero_pow (by decide : 2 ≠ 0), map_zero]
  let H := MulAction.stabilizer Gal(L/K) u
  have ho : IsOpen (H : Set Gal(L/K)) := stabilizer_isOpen_of_isIntegral u
  have gen : IsQuadraticGenerator H ⊤ u := by
    refine ⟨nu, fun g hg => MulAction.mem_stabilizer_iff.mp hg, fun g _ hg => ?_⟩
    have e : g u ^ 2 = u ^ 2 := by rw [← map_pow, hu]; exact g.commutes _
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp e).resolve_left
      (fun he => hg (MulAction.mem_stabilizer_iff.mpr he))
  have nh : ¬ ∀ g, g ∈ H := by
    intro h
    have mem : u ∈ fixedField (⊤ : Subgroup Gal(L/K)) :=
      (mem_fixedField_iff _ _).mpr fun g _ => gen.2.1 g (h g)
    rw [InfiniteGalois.fixedField_bot] at mem
    obtain ⟨x, hx⟩ := mem_bot.mp mem
    exact na ⟨x, i.injective ((map_pow i x 2).trans ((congrArg (· ^ 2) hx).trans hu))⟩
  obtain ⟨g, ng⟩ := not_forall.mp nh
  refine ⟨H, ho, generator_index two_ne_zero gen g ng, ?_⟩
  let E := fixedField H
  have hf : FiniteDimensional K E := by
    apply (InfiniteGalois.isOpen_iff_finite E).mp
    rw [show E.fixingSubgroup = H from
      InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen ho⟩]
    exact ho
  exact ⟨NumberField.of_module_finite K E, ⟨u, (mem_fixedField_iff _ _).mpr gen.2.1⟩,
    Subtype.ext hu⟩

end B0198.Cohomology
