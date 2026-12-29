module

public import B0189.Haemers.PencilProducts

@[expose] public section

noncomputable section

namespace B0189.FittingPencil

open Statements Matrix B0189.LinearPencil Polynomial

variable {G : Graph} {n m : ℕ}

theorem exists_degeneration
    (hd : Degenerates (copies n (source G)) (copies m (target G))) :
    ∃ h, IsFittingPencilDegeneration G n m h := by
  obtain ⟨h, U, V, R, he⟩ := hd
  let W := Matrix.of fun i j : Fin m =>
    (if i = j then 1 else 0 : ℂ[X]) + X * R ((index G).symm none) (0, i) (0, j)
  refine ⟨h, fun v i k => U (0, i) (v, k), fun v j k => V (v, k) (0, j),
    W, fun i j => ?_, fun i j => ?_, fun v w hvw hr i j => ?_⟩
  · by_cases h : i = j <;> simp [W, h]
  · have H := congrFun (congrFun (he ((index G).symm none)) (0, i)) (0, j)
    rw [diagonal_product, Matrix.smul_apply, Matrix.add_apply, scalar_diagonal,
      Matrix.smul_apply, smul_eq_mul, smul_eq_mul] at H
    exact H
  · let e : Arc G := ⟨(v, w), hvw, hr⟩
    have H := congrFun (congrFun (he ((index G).symm (some e))) (0, i)) (0, j)
    rw [arc_product, Matrix.smul_apply, Matrix.add_apply, scalar_arc, zero_add,
      Matrix.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← pow_succ] at H
    exact ⟨_, H⟩

theorem degenerates {h : ℕ} (hd : IsFittingPencilDegeneration G n m h) :
    Degenerates (copies n (source G)) (copies m (target G)) := by
  obtain ⟨A, B, W, hw, hs, ho⟩ := hd
  let U : LeftFactor G n m := Matrix.of fun i p => A p.1 i.2 p.2
  let V : RightFactor G n m := Matrix.of fun p j => B p.1 j.2 p.2
  have hex (a : Fin (size G)) (i j : Output m) : ∃ r : ℂ[X],
      (U * (copies n (source G) a).map C * V) i j =
      X ^ h * ((copies m (target G) a).map C i j + X * r) := by
    obtain ⟨o, rfl⟩ := (index G).symm.surjective a
    cases o with
    | none =>
      let d : ℂ[X] := if i.2 = j.2 then 1 else 0
      have hz : constantCoeff (W i.2 j.2 - d) = 0 := by
        rw [map_sub, hw]
        by_cases hij : i.2 = j.2 <;> simp [d, hij]
      obtain ⟨r, hr⟩ := Polynomial.X_dvd_iff.mpr (show (W i.2 j.2 - d).coeff 0 = 0 from hz)
      refine ⟨r, ?_⟩
      rw [diagonal_product, scalar_diagonal, ← hr]
      change ∑ v, A v i.2 ⬝ᵥ B v j.2 = X ^ h * (d + (W i.2 j.2 - d))
      rw [hs, add_comm d, sub_add_cancel]
    | some e =>
      obtain ⟨r, hr⟩ := ho _ _ e.property.1 e.property.2 i.2 j.2
      refine ⟨r, ?_⟩
      rw [arc_product, scalar_arc, zero_add, ← mul_assoc, ← pow_succ]
      exact hr
  choose r hr using hex
  refine ⟨h, U, V, fun a => Matrix.of (r a), fun a => ?_⟩
  apply Matrix.ext
  intro i j
  exact hr a i j

end B0189.FittingPencil

end
