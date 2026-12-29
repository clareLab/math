module

public import B0183.Series.InvariantLattice
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

open B0176 B0176.Series

noncomputable section

namespace B0183.Series

open Matrix Submodule

universe u v w

variable {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  {K : Type v} [Field K] [Algebra R K] [IsFractionRing R K] {X : Type w} [Finite X]
  {m : ℕ}

theorem exists_integral_representation (φ : Series R X →+* Mat K m m)
    (hφ : ∀ s, φ (C s) = algebraMap R K s • 1)
    (l : ℕ) (hl : ∀ f : Series R X, (∀ w : List X, w.length < l → f.coeff w = 0) → φ f = 0) :
    ∃ (ρ : Series R X →+* Mat R m m) (U : Mat K m m), IsUnit U ∧
      (∀ s, ρ (C s) = s • 1) ∧ (∀ f, (∀ w : List X, w.length < l → f.coeff w = 0) → ρ f = 0) ∧
      ∀ f, φ f * U = U * (ρ f).map (algebraMap R K) := by
  classical
  obtain ⟨M, hM, hm⟩ := exists_invariant_lattice φ hφ l hl
  have : Module.Finite R M := IsLattice.finite K M
  have : Module.Free R M := IsLattice.free K M
  have hd : Module.finrank R M = m := by
    rw [IsFullLattice.finrank_eq K M, Module.finrank_fin_fun]
  let e := (Module.finBasis R M).reindex (finCongr hd)
  let U : Mat K m m := Matrix.of fun i j => (e j).val i
  have hU : IsUnit U := by
    apply Matrix.linearIndependent_col_iff_isUnit.mp
    exact IsLattice.basis_linearIndependent K M e
  let g := fun f j => (⟨φ f *ᵥ (e j).val, hm f _ (e j).property⟩ : M)
  let T := fun f => Matrix.of fun i j => e.repr (g f j) i
  let ι := algebraMap R K
  have hT : ∀ f, φ f * U = U * (T f).map ι := by
    intro f
    refine Matrix.ext fun i j => ?_
    have he := congrArg (fun z : M => z.val i) (e.sum_repr (g f j))
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply] at he
    rw [Matrix.mul_apply, Matrix.mul_apply]
    change (g f j).val i = _
    rw [← he]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← algebraMap_smul K, smul_eq_mul, mul_comm]
    rfl
  have eq : ∀ {A B : Mat R m m}, U * A.map ι = U * B.map ι → A = B := by
    intro A B he
    have hc := hU.mul_right_inj.mp he
    exact Matrix.ext fun i j => IsFractionRing.injective R K (congrFun (congrFun hc i) j)
  let ρ : Series R X →+* Mat R m m :=
    { toFun := T
      map_zero' := by
        apply eq
        rw [← hT, map_zero, Matrix.map_zero _ (map_zero ι), Matrix.zero_mul, Matrix.mul_zero]
      map_one' := by
        apply eq
        rw [← hT, map_one, Matrix.map_one _ (map_zero ι) (map_one ι), Matrix.one_mul,
          Matrix.mul_one]
      map_add' f g := by
        apply eq
        rw [← hT, map_add, Matrix.map_add _ (map_add ι), Matrix.add_mul, Matrix.mul_add,
          ← hT, ← hT]
      map_mul' f g := by
        apply eq
        rw [← hT, map_mul, Matrix.map_mul, Matrix.mul_assoc, hT, ← Matrix.mul_assoc,
          hT, Matrix.mul_assoc] }
  refine ⟨ρ, U, hU, fun s => ?_, fun f hf => ?_, hT⟩
  · have he : (s • (1 : Mat R m m)).map ι = ι s • (1 : Mat K m m) := by
      ext i j
      simp [Matrix.one_apply, apply_ite ι]
    apply eq
    change U * (T (C s)).map ι = _
    rw [← hT, hφ, he, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  · apply eq
    change U * (T f).map ι = _
    rw [← hT, hl f hf, Matrix.map_zero _ (map_zero ι), Matrix.zero_mul, Matrix.mul_zero]

end B0183.Series
