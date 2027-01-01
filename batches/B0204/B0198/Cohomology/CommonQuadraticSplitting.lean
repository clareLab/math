module

public import B0198.Cohomology.TameSubgroup
public import B0198.Cohomology.QuadraticGenerator
public import B0198.Cohomology.FactorLocalization
public import B0198.Cohomology.SplittingTower

public section

namespace B0198.Cohomology

open IntermediateField

variable {K : Type} [Field K] [CharZero K]

omit [CharZero K] in
theorem fixed_square_root (a : K) (u : AlgebraicClosure K)
    (hu : u ^ 2 = algebraMap K (AlgebraicClosure K) a) (x : K) (hx : x ^ 2 = a)
    (g : Gal(AlgebraicClosure K/K)) : g u = u := by
  rw [← hx, map_pow] at hu
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu with h | h
  · rw [h, g.commutes]
  · rw [h, map_neg, g.commutes]

theorem quadratic_squareclass (J : Subgroup Gal(AlgebraicClosure K/K))
    (ho : IsOpen (J : Set Gal(AlgebraicClosure K/K))) (hi : J.index = 2) :
    ∃ a : Kˣ, (¬ ∃ x : K, x ^ 2 = a.val) ∧ ∃ u : AlgebraicClosure K,
      u ^ 2 = algebraMap K (AlgebraicClosure K) a.val ∧ ∀ g, g ∈ J ↔ g u = u := by
  have hj : J.relIndex ⊤ = 2 := by rw [Subgroup.relIndex_top_right, hi]
  obtain ⟨u, hu⟩ := quadraticGenerator K (AlgebraicClosure K) J ⊤ ho le_top hj
  have ha : u ^ 2 ∈ fixedField (⊤ : Subgroup Gal(AlgebraicClosure K/K)) := by
    rw [mem_fixedField_iff]
    intro g _
    rw [map_pow]
    by_cases hg : g ∈ J
    · rw [hu.2.1 g hg]
    · rw [hu.2.2 g trivial hg, neg_sq]
  rw [InfiniteGalois.fixedField_bot] at ha
  obtain ⟨a, ea⟩ := mem_bot.mp ha
  have na : a ≠ 0 := fun e => pow_ne_zero 2 hu.1 (ea.symm.trans (by rw [e, map_zero]))
  have fixed (g : Gal(AlgebraicClosure K/K)) : g ∈ J ↔ g u = u := by
    refine ⟨hu.2.1 g, fun e => ?_⟩
    by_contra hn
    have h := hu.2.2 g trivial hn
    rw [e] at h
    apply mul_ne_zero (two_ne_zero : (2 : AlgebraicClosure K) ≠ 0) hu.1
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp h
  refine ⟨Units.mk0 a na, ?_, u, ea.symm, fixed⟩
  rintro ⟨x, hx⟩
  obtain ⟨g, ng, _⟩ := Subgroup.index_eq_two_iff_exists_notMem_and.mp hi
  exact ng ((fixed g).mpr (fixed_square_root a u ea.symm x hx g))

theorem commonQuadraticSplitting : Statements.CommonQuadraticSplitting := by
  intro K _ _ h
  obtain ⟨_, J, ho, hi, split⟩ := HasTameQuotient.subgroup h
  obtain ⟨a, na, u, hu, fix⟩ := quadratic_squareclass (K := K) J ho hi
  refine ⟨a, na, ?_⟩
  rintro c hc hb L _ i ⟨x, hx⟩
  obtain ⟨f, hf⟩ := extend_embedding i
  obtain ⟨r, hr, _⟩ := fieldLocalization K L _ _ hf
  have e : f u ^ 2 = algebraMap L (AlgebraicClosure L) (i a.val) := by
    rw [← map_pow, hu, hf]
  have mem (g : (absoluteUnits L).G) : r.res g ∈ J := by
    apply (fix (r.res g)).mpr
    apply f.injective
    exact (hr.1 g u).trans (fixed_square_root _ _ e x hx g)
  refine ⟨f, r, hf, hr, ?_⟩
  let s : Localization ((absoluteUnits K).restrict J) (absoluteUnits L) := {
    res := r.res.codRestrict J mem
    continuous := r.continuous.subtype_mk _
    incl := r.incl
    equivariant := r.equivariant }
  exact s.pull_boundary (c := (absoluteUnits K).restriction J c) (split c hc hb)

end B0198.Cohomology
