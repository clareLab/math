module

public import B0188.ProP.FreeExtension

@[expose] public section

open B0183

noncomputable section

namespace B0188

open Matrix Module

universe u v w z

variable {K : Type u} [Field K] {ι : Type v} {κ : Type w} {τ : Type z}
  [Fintype κ] [Fintype τ] (A : Matrix ι κ K) (B : Matrix κ τ K)

def homologyDimension :=
  let Z := LinearMap.ker A.mulVecLin
  finrank K (Z ⧸ (LinearMap.range B.mulVecLin).comap Z.subtype)

theorem homologyDimension_add_ranks (h : A * B = 0) :
    homologyDimension A B + B.rank + A.rank = Fintype.card κ := by
  let Z := LinearMap.ker A.mulVecLin
  let W := LinearMap.range B.mulVecLin
  have hw : W ≤ Z := by
    rintro _ ⟨x, rfl⟩
    change A *ᵥ (B *ᵥ x) = 0
    rw [mulVec_mulVec, h, zero_mulVec]
  have hq := (W.comap Z.subtype).finrank_quotient_add_finrank
  rw [(Submodule.comapSubtypeEquivOfLe hw).finrank_eq] at hq
  have he := A.mulVecLin.finrank_range_add_finrank_ker
  rw [add_comm, Module.finrank_pi] at he
  exact (congrArg (· + A.rank) hq).trans he

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {R : Type u} [CommRing R] [IsDomain R] {a b c : ℕ}

def normalizedHomology (P : Matrix (Fin a) (Fin b) (LocalizedGroupAlgebra G R))
    (Q : Matrix (Fin b) (Fin c) (LocalizedGroupAlgebra G R)) (U : OpenNormalSubgroup G) : ℝ :=
  let _ := finite_groupQuotient U
  let _ := Fintype.ofFinite (GroupQuotient U)
  (homologyDimension (quotientMatrix P U) (quotientMatrix Q U) : ℝ) / U.toSubgroup.index

def blockMatrix {T S : Type*} [Ring T] [Ring S] {d : ℕ}
    (f : T →+* Matrix (Fin d) (Fin d) S) (P : Matrix (Fin a) (Fin b) T) :
    Matrix (Fin (a * d)) (Fin (b * d)) S :=
  Matrix.of fun i j =>
    let x := finProdFinEquiv.symm i
    let y := finProdFinEquiv.symm j
    f (P x.1 y.1) x.2 y.2

end B0188
