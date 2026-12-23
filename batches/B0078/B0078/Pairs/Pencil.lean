module

public import B0078.Pairs.Basic

@[expose] public section

open Module Matrix

namespace B0078

noncomputable section

variable {n p q : ℕ}

lemma pencilMat_mulVec (X : Pair ℂ n) (S : Fin 3 → Matrix (Fin p) (Fin q) ℂ)
    (w : Fin n × Fin q → ℂ) (a : Fin n) (r : Fin p) :
    (Pair.pencil X S *ᵥ w) (a, r) = PMod.pencil S (Pair.toPMod X) (fun l b => w (b, l)) r a := by
  have lhs : (Pair.pencil X S *ᵥ w) (a, r) = ∑ y, (S 0 r y * w (a, y) +
      S 1 r y * ∑ x, X 0 a x * w (x, y) + S 2 r y * ∑ x, X 1 a x * w (x, y)) := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pair.pencil, Matrix.add_apply,
      Matrix.kroneckerMap_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; congr 1
    · simp [Matrix.one_apply]
    · exact Finset.sum_congr rfl fun x _ => by ring
    · exact Finset.sum_congr rfl fun x _ => by ring
  have rhs : PMod.pencil S (Pair.toPMod X) (fun l b => w (b, l)) r a = ∑ y, (S 0 r y * w (a, y) +
      S 1 r y * ∑ x, X 0 a x * w (x, y) + S 2 r y * ∑ x, X 1 a x * w (x, y)) := by
    simp only [PMod.pencil, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  rw [lhs, rhs]

lemma finrank_ker_pencilMat (X : Pair ℂ n) (S : Fin 3 → Matrix (Fin p) (Fin q) ℂ) :
    finrank ℂ (LinearMap.ker (Pair.pencil X S).mulVecLin) = PMod.kdim S (Pair.toPMod X) := by
  let e : (Fin n × Fin q → ℂ) ≃ₗ[ℂ] (Fin q → Fin n → ℂ) :=
    { toFun := fun w l b => w (b, l)
      invFun := fun ξ x => ξ x.2 x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hk : (LinearMap.ker (Pair.pencil X S).mulVecLin).map (e : _ →ₗ[ℂ] _) =
      LinearMap.ker (PMod.pencil S (Pair.toPMod X)) := by
    ext ξ
    simp only [Submodule.mem_map, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨w, hw, rfl⟩
      funext r a
      have := congrFun hw (a, r)
      rw [pencilMat_mulVec] at this
      exact this
    · intro hξ
      refine ⟨e.symm ξ, ?_, e.apply_symm_apply ξ⟩
      funext x
      rw [show x = (x.1, x.2) from rfl, pencilMat_mulVec]
      exact congrFun (congrFun hξ x.2) x.1
  rw [PMod.kdim, ← hk, LinearEquiv.finrank_map_eq]

lemma rank_pencil (X : Pair ℂ n) (S : Fin 3 → Matrix (Fin p) (Fin q) ℂ) :
    (Pair.pencil X S).rank + PMod.kdim S (Pair.toPMod X) = n * q := by
  rw [Matrix.rank, ← finrank_ker_pencilMat, LinearMap.finrank_range_add_finrank_ker,
    Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

theorem pencil_rank (S : Fin 3 → Matrix (Fin p) (Fin q) ℂ) :
    (Pair.pencil Bpair S).rank ≤ (Pair.pencil Apair S).rank := by
  have h := Curve.pencil_order S
  rw [← isoA.kdim_eq S, ← isoB.kdim_eq S] at h
  have hA := rank_pencil Apair S
  have hB := rank_pencil Bpair S
  omega

end

end B0078
