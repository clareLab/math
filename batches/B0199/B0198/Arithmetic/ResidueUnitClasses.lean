module

public import B0198.Arithmetic.LocalUnitResidues

public section

namespace B0198.Arithmetic

open NumberField IsDedekindDomain HeightOneSpectrum WithZero
open scoped WithZero Classical

variable {K : Type*} [Field K] [NumberField K] (p : PrimeIdeal K)

theorem congruent_square_class (r s : 𝓞 K) (hr : IsUnit (Ideal.Quotient.mk (squareModulus p) r))
    (he : Ideal.Quotient.mk (squareModulus p) r = Ideal.Quotient.mk (squareModulus p) s)
    (x y : (p.adicCompletion K)ˣ) (hx : x.val = completedInteger p r)
    (hy : y.val = completedInteger p s) :
    squareProjection (p.adicCompletion K) x = squareProjection (p.adicCompletion K) y := by
  apply close_square_class
  · rw [hy, ← residue_unit_iff, ← he]
    exact hr
  rw [hx, hy, ← map_sub (completedInteger p), completedInteger_valuation, valuation_four]
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem] at he
  refine ((p.intValuation_le_pow_iff_mem _ _).mpr he).trans_lt ?_
  rw [exp_lt_exp]
  omega

theorem residueUnitClasses :
    ∃ f : (𝓞 K ⧸ squareModulus p)ˣ →* SquareClass (p.adicCompletion K),
      ∀ x : (p.adicCompletion K)ˣ, Valued.v x.val = 1 →
        squareProjection (p.adicCompletion K) x ∈ f.range := by
  let R := 𝓞 K ⧸ squareModulus p
  let π := Ideal.Quotient.mk (squareModulus p)
  let F := p.adicCompletion K
  let q := squareProjection F
  choose r hr using (fun u : Rˣ => Ideal.Quotient.mk_surjective u.val)
  have hu (u : Rˣ) : IsUnit (π (r u)) := (hr u).symm ▸ u.isUnit
  have he (u : Rˣ) : completedInteger p (r u) ≠ 0 := by
    intro h
    have e := (residue_unit_iff p _).mp (hu u)
    simp [h] at e
  let y (u : Rˣ) := Units.mk0 _ (he u)
  let f : Rˣ →* SquareClass F :=
    { toFun := fun u => q (y u)
      map_one' := by
        rw [← map_one q]
        apply congruent_square_class p (r 1) 1 (hu _) _ _ _ rfl (map_one _).symm
        rw [map_one, hr, Units.val_one]
      map_mul' := by
        intro u v
        rw [← map_mul q]
        apply congruent_square_class p (r (u * v)) (r u * r v) (hu _) _ _ _ rfl
        · rw [map_mul]
          rfl
        · rw [map_mul, hr, hr, hr, Units.val_mul] }
  refine ⟨f, fun x hx => ?_⟩
  obtain ⟨s, hs⟩ := integral_square_approximation p x hx
  have hv : Valued.v (completedInteger p s) = 1 := by
    refine (Valued.v.map_eq_of_sub_lt ?_).trans hx
    refine hs.trans_le ?_
    rw [hx, valuation_four]
    simp
  let u := ((residue_unit_iff p s).mpr hv).unit
  have hs0 : completedInteger p s ≠ 0 := fun h => by simp [h] at hv
  let z := Units.mk0 _ hs0
  refine ⟨u, (congruent_square_class p (r u) s (hu _) (hr u) (y u) z rfl rfl).trans ?_⟩
  exact close_square_class p hx hs

end B0198.Arithmetic
