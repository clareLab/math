module

public import B0192.Descent.Projection
public import B0192.SkewLaurent.Specialization

@[expose] public section

noncomputable section

namespace B0192.CrossedProduct

open SkewLaurentPolynomial

universe u

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  {D : Type*} [DivisionRing D] (f : X.R →+* D) (α : G →* Multiplicative ℤ)

def twistedSum : X.R →+ SkewLaurentPolynomial D 1 := by
  let t (g : G) (a : K) : SkewLaurentPolynomial D 1 :=
    single (f (X.coeff a * X.unit g)) (α g).toAdd
  let p : (G →₀ K) →+ SkewLaurentPolynomial D 1 := AddMonoidHom.mk' (fun s => s.sum t)
    fun _ _ => Finsupp.sum_add_index' (fun g => by
      apply toSeries_injective
      simp only [t, map_zero, zero_mul, toSeries_single, SkewLaurentSeries.single_zero_left])
      (fun g a b => by
        apply toSeries_injective
        simp only [t, map_add, add_mul, toSeries_single, SkewLaurentSeries.single_add])
  exact p.comp X.coordinates.symm.toAddMonoidHom

theorem twistedSum_term (g : G) (a : K) :
    X.twistedSum f α (X.coeff a * X.unit g) =
      single (f (X.coeff a * X.unit g)) (α g).toAdd := by
  have hh : X.coordinates (Finsupp.single g a) = X.coeff a * X.unit g :=
    X.basisMap_single g a
  unfold twistedSum
  rw [← hh, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply, hh]
  change ((Finsupp.single g a).sum fun k b =>
    (single (f (X.coeff b * X.unit k)) (α k).toAdd : SkewLaurentPolynomial D 1)) = _
  apply Finsupp.sum_single_index
  apply toSeries_injective
  rw [map_zero, zero_mul, map_zero, toSeries_single, SkewLaurentSeries.single_zero_left, map_zero]

theorem twistedSum_mul (x y : X.R) :
    X.twistedSum f α (x * y) = X.twistedSum f α x * X.twistedSum f α y := by
  obtain ⟨p, rfl⟩ := X.bijective.2 x
  rw [Finsupp.sum_mul, map_finsuppSum, map_finsuppSum, Finsupp.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  obtain ⟨q, rfl⟩ := X.bijective.2 y
  dsimp only
  rw [Finsupp.mul_sum, map_finsuppSum, map_finsuppSum, Finsupp.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  obtain ⟨a, ha⟩ := X.exists_term_mul_term (p g) (q h) g h
  dsimp only
  rw [ha, twistedSum_term, twistedSum_term, twistedSum_term, ← ha, map_mul f, map_mul α,
    toAdd_mul]
  apply toSeries_injective
  rw [map_mul toSeries, toSeries_single, toSeries_single, toSeries_single,
    SkewLaurentSeries.single_mul_single, one_zpow]
  rfl

def polynomialTwist : X.R →+* SkewLaurentPolynomial D 1 where
  __ := X.twistedSum f α
  map_mul' := X.twistedSum_mul f α
  map_one' := by
    obtain ⟨c, hc, he⟩ := X.exists_unit_one
    have hh : X.coeff c⁻¹ * X.unit 1 = 1 := by
      rw [he, ← map_mul, inv_mul_cancel₀ hc, map_one]
    change X.twistedSum f α 1 = 1
    have h := X.twistedSum_term f α 1 c⁻¹
    rw [hh, map_one f, map_one α, toAdd_one] at h
    rw [h]
    apply toSeries_injective
    rw [toSeries_single, SkewLaurentSeries.single_zero_one, map_one]

theorem evalOne_polynomialTwist (x : X.R) : evalOne (X.polynomialTwist f α x) = f x := by
  change evalOne (X.twistedSum f α x) = _
  obtain ⟨p, rfl⟩ := X.bijective.2 x
  rw [map_finsuppSum, map_finsuppSum, map_finsuppSum]
  refine Finset.sum_congr rfl fun g _ => ?_
  dsimp only
  rw [twistedSum_term, evalOne_single]

def twist : X.R →+* SkewLaurentSeries D 1 :=
  toSeries.comp (X.polynomialTwist f α)

theorem twist_term (g : G) (a : K) : X.twist f α (X.coeff a * X.unit g) =
    SkewLaurentSeries.single (f (X.coeff a * X.unit g)) (α g).toAdd := by
  change toSeries (X.twistedSum f α _) = _
  rw [twistedSum_term, toSeries_single]

theorem columnRank_le_twist {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ X.R) :
    columnRank (A.map f) ≤ columnRank (A.map (X.twist f α)) := by
  have he : A.map f = (A.map (X.polynomialTwist f α)).map evalOne := by
    ext i j : 1
    exact (X.evalOne_polynomialTwist f α _).symm
  rw [he]
  exact columnRank_evalOne_le _

end B0192.CrossedProduct
