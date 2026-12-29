module

public import B0188.ProP.RowModule

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MonoidAlgebra

universe u v

variable {k : Type u} [Field k] {C : Type v} [Group C] [Fintype C]
  {a b : ℕ}

local notation "B" => MonoidAlgebra k C

def scalarCoordinates (x : Fin a → B) : Fin a → C → k := fun i g => (x i).coeff g⁻¹

theorem scalarCoordinates_bijective (a : ℕ) :
    Function.Bijective (scalarCoordinates (a := a) (k := k) (C := C)) := by
  constructor
  · intro x y he
    funext i
    apply coeff_injective
    ext g
    have hh := congrFun (congrFun he i) g⁻¹
    simpa only [scalarCoordinates, inv_inv] using hh
  · intro x
    refine ⟨fun i => ofCoeff (Finsupp.equivFunOnFinite.symm (fun g => x i g⁻¹)), ?_⟩
    funext i g
    change x i g⁻¹⁻¹ = x i g
    rw [inv_inv]

variable (T : Mat (MonoidAlgebra k C) a b)

local notation "Y" => RowModule (MonoidHom.id C) (1 : C →* Module.End k k) T

theorem scalarCoordinates_vecMul (x : Fin a → B) :
    scalarCoordinates (T.vecMulLinear x) =
      rowAction (MonoidHom.id C) (1 : C →* Module.End k k) T (scalarCoordinates x) := by
  funext j q
  simp only [scalarCoordinates, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, coeff_sum,
    Finsupp.finsetSum_apply, rowAction_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_mul_apply_right, Finsupp.sum_fintype _ _ (fun _ => mul_zero _)]
  refine Finset.sum_congr rfl fun g _ => ?_
  change (x i).coeff (q⁻¹ * g⁻¹) * (T i j).coeff g =
    (T i j).coeff g * (x i).coeff (g * q)⁻¹
  rw [mul_inv_rev, mul_comm]

def scalarRowMap : LinearMap.range T.vecMulLinear →ₗ[B] Y where
  toFun x := RowModule.ofMem (scalarCoordinates x.val) (by
    obtain ⟨_, y, rfl⟩ := x
    exact ⟨_, (scalarCoordinates_vecMul T y).symm⟩)
  map_add' x y := by
    refine RowModule.ext fun i q => ?_
    rw [map_add, RowModule.coordinates_ofMem, RowModule.coordinates_ofMem,
      RowModule.coordinates_ofMem]
    rfl
  map_smul' r x := by
    rw [RingHom.id_apply]
    induction r using induction_linear with
    | zero =>
      rw [zero_smul, zero_smul]
      refine RowModule.ext fun i q => ?_
      rw [map_zero, RowModule.coordinates_ofMem]
      rfl
    | add r s hr hs =>
      rw [add_smul, add_smul, ← hr, ← hs]
      refine RowModule.ext fun i q => ?_
      rw [map_add, RowModule.coordinates_ofMem, RowModule.coordinates_ofMem,
        RowModule.coordinates_ofMem]
      rfl
    | single g t =>
      refine RowModule.ext fun i q => ?_
      rw [RowModule.coordinates_ofMem, RowModule.coordinates_single, RowModule.coordinates_ofMem]
      change (single g t * x.val i).coeff q⁻¹ = t * (x.val i).coeff (q * g)⁻¹
      rw [coeff_single_mul_apply, mul_inv_rev]

def scalarRowEquiv : LinearMap.range T.vecMulLinear ≃ₗ[B] Y := by
  refine LinearEquiv.ofBijective (scalarRowMap T) ⟨?_, ?_⟩
  · intro x y h
    apply Subtype.ext
    apply (scalarCoordinates_bijective b).injective
    exact congrArg RowModule.coordinates h
  · intro y
    obtain ⟨x, hx⟩ := RowModule.mem y
    obtain ⟨z, rfl⟩ := (scalarCoordinates_bijective a).surjective x
    rw [← scalarCoordinates_vecMul] at hx
    exact ⟨T.vecMulLinear.rangeRestrict z, RowModule.ext fun i q => congrFun (congrFun hx i) q⟩

end B0188
