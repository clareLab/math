module

public import B0183.ProP.QuotientMinor

@[expose] public section

open B0176

noncomputable section

namespace B0183

open MonoidAlgebra Matrix

universe u v w z

variable {G : Type v} [Group G] {H : Type w} [Group H]
  {R : Type u} [CommRing R] {K : Type z} [Field K]
  {q a c : ℕ} (f : H →* G) (r : Fin q → G)

def cosetMap (z : Fin q × H) : G := r z.1 * f z.2

def cosetEntry [Finite H] (i j : Fin q) (x : MonoidAlgebra R G) : MonoidAlgebra R H :=
  ofCoeff (Finsupp.equivFunOnFinite.symm (fun h => x.coeff (r i * f h * (r j)⁻¹)))

theorem coeff_cosetEntry [Finite H] (i j : Fin q) (x : MonoidAlgebra R G) (h : H) :
    (cosetEntry f r i j x).coeff h = x.coeff (r i * f h * (r j)⁻¹) := rfl

def cosetMatrix [Finite H] (A : Mat (MonoidAlgebra R G) a c) :
    Mat (MonoidAlgebra R H) (a * q) (c * q) :=
  Matrix.of fun i j =>
    let x := finProdFinEquiv.symm i
    let y := finProdFinEquiv.symm j
    cosetEntry f r x.2 y.2 (A x.1 y.1)

def cosetEquiv (he : Function.Bijective (cosetMap f r)) (m : ℕ) :
    Fin (m * q) × H ≃ Fin m × G :=
  (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl H)).trans
    ((Equiv.prodAssoc (Fin m) (Fin q) H).trans
      (Equiv.prodCongr (Equiv.refl (Fin m)) (Equiv.ofBijective _ he)))

theorem regularMatrix_cosetMatrix [Finite H] (he : Function.Bijective (cosetMap f r))
    (φ : R →+* K) (A : Mat (MonoidAlgebra R G) a c) :
    regularMatrix ((cosetMatrix f r A).map (MonoidAlgebra.mapRingHom H φ)) =
      (regularMatrix (A.map (MonoidAlgebra.mapRingHom G φ))).submatrix
        (cosetEquiv f r he a) (cosetEquiv f r he c) := by
  refine Matrix.ext fun i j => ?_
  simp only [regularMatrix, cosetMatrix, Matrix.map_apply, Matrix.of_apply, coeff_mapRingHom,
    coeff_cosetEntry, Matrix.submatrix_apply, cosetEquiv, Equiv.trans_apply, Equiv.prodCongr_apply,
    Equiv.prodAssoc_apply, Equiv.ofBijective_apply, Equiv.refl_apply, cosetMap, map_mul, map_inv,
    Prod.map_fst, Prod.map_snd, _root_.mul_inv_rev, mul_assoc]

theorem rank_cosetMatrix [Fintype G] [Fintype H] (he : Function.Bijective (cosetMap f r))
    (φ : R →+* K) (A : Mat (MonoidAlgebra R G) a c) :
    (regularMatrix ((cosetMatrix f r A).map (MonoidAlgebra.mapRingHom H φ))).rank =
      (regularMatrix (A.map (MonoidAlgebra.mapRingHom G φ))).rank := by
  rw [regularMatrix_cosetMatrix f r he, Matrix.rank_submatrix]

end B0183
