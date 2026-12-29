module

public import B0186.IntegralMatrices

public section

namespace B0186

open Statements

universe u

open Matrix B0174.Statements

namespace IntegralMatrices

variable {F : Type*} [Field F] {L : ℕ}

theorem distance_identity (A : Mat F (L + 1)) :
    dist (1 : Mat F L) A = (pad (L + 1) (1 : Mat F L) - A).rank := by
  rw [Statements.dist, padDist, max_eq_right (Nat.le_succ L), B0174.pad_self]

theorem pad_identity :
    pad (L + 1) (1 : Mat F L) = 1 - single (Fin.last L) (Fin.last L) 1 := by
  have ne (a : Fin L) : Fin.last L ≠ a.castSucc := by
    intro h
    have e := congrArg Fin.val h
    simp at e
    omega
  rw [B0174.pad_one_eq_diagonal]
  ext i j
  refine Fin.lastCases ?_ (fun a => ?_) i <;>
    refine Fin.lastCases ?_ (fun b => ?_) j <;>
    simp [Matrix.diagonal_apply, Matrix.one_apply, ne]

theorem generator_distance (i : Fin L) :
    dist (1 : Mat F L) (generators F i).val = 1 := by
  let v : Fin (L + 1) → F := Pi.single i.castSucc 1 + Pi.single (Fin.last L) 1
  have e : generatorMatrix F i - pad (L + 1) (1 : Mat F L) = vecMulVec v v := by
    rw [pad_identity]
    ext a b
    simp only [generatorMatrix, Matrix.sub_apply, Matrix.add_apply, vecMulVec_apply,
      Matrix.single_apply, v, Pi.add_apply, Pi.single_apply]
    split_ifs <;> first | ring1 | grind
  rw [distance_identity]
  apply le_antisymm
  · rw [B0174.rank_sub_comm, generators_val, e]
    exact rank_vecMulVec_le v v
  · have h := B0174.card_sub_le_rank_pad_sub (Nat.le_succ L) le_rfl
      (1 : Mat F L) _ isUnit_one (generators F i).isUnit
    rw [B0174.pad_self (generators F i).val] at h
    simpa using h

noncomputable def product (F : Type*) [Field F] (l : List (Fin L)) : Mat F (L + 1) :=
  (l.map (inverseMatrix F)).prod

theorem unchanged (i : Fin L) (l : List (Fin L)) (hi : i ∉ l) (x : Fin (L + 1) → F) :
    (product F l *ᵥ x) i.castSucc = x i.castSucc := by
  induction l with
  | nil => simp [product]
  | cons j l ih =>
    rw [List.mem_cons, not_or] at hi
    obtain ⟨hne, hn⟩ := hi
    change ((inverseMatrix F j * product F l) *ᵥ x) i.castSucc = _
    rw [← mulVec_mulVec, inverseMatrix_cast, ite_eq_right hne, ih hn]

theorem fixed_coordinates (l : List (Fin L)) (hl : l.Nodup) (x : Fin (L + 1) → F)
    (ht : (product F l *ᵥ x) (Fin.last L) = 0)
    (hx : ∀ i : Fin L, (product F l *ᵥ x) i.castSucc = x i.castSucc) :
    x (Fin.last L) = 0 ∧ ∀ i ∈ l, x (Fin.castSucc i) = 0 := by
  induction l with
  | nil => simpa [product] using ht
  | cons i l ih =>
    obtain ⟨hi, hl'⟩ := List.nodup_cons.mp hl
    have e : product F (i :: l) *ᵥ x = inverseMatrix F i *ᵥ (product F l *ᵥ x) :=
      (mulVec_mulVec _ _ _).symm
    rw [e, inverseMatrix_last] at ht
    have hu := unchanged i l hi x
    have hz := hx i
    rw [e, inverseMatrix_cast, ite_eq_left rfl, hu] at hz
    have hy : (product F l *ᵥ x) (Fin.last L) = 0 := sub_eq_self.mp hz
    rw [hy, hu, zero_add, zero_sub, neg_eq_zero] at ht
    have hh (j : Fin L) : (product F l *ᵥ x) j.castSucc = x j.castSucc := by
      have hj := hx j
      rw [e, inverseMatrix_cast, hy, sub_zero, ite_self] at hj
      exact hj
    obtain ⟨h0, hs⟩ := ih hl' hy hh
    exact ⟨h0, fun j hj => (List.mem_cons.mp hj).elim (fun h => h.symm ▸ ht) (hs j)⟩

theorem product_distance (l : List (Fin L)) (hl : l.Nodup) (hall : ∀ i, i ∈ l) :
    dist (1 : Mat F L) (product F l) = L + 1 := by
  rw [distance_identity]
  let D := pad (L + 1) (1 : Mat F L) - product F l
  have hk : LinearMap.ker D.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x h
    change D *ᵥ x = 0 at h
    unfold D at h
    rw [sub_mulVec, sub_eq_zero, pad_identity,
      sub_mulVec, one_mulVec, single_mulVec_eq] at h
    have ht : (product F l *ᵥ x) (Fin.last L) = 0 := by rw [← h]; simp
    have hx (i : Fin L) : (product F l *ᵥ x) i.castSucc = x i.castSucc := by
      rw [← h]
      simp
    obtain ⟨h0, hs⟩ := fixed_coordinates l hl x ht hx
    funext j
    exact Fin.lastCases h0 (fun i => hs i (hall i)) j
  change D.rank = _
  rw [Matrix.rank, LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hk),
    Module.finrank_pi, Fintype.card_fin]

end IntegralMatrices

open IntegralMatrices

theorem sharp_word_estimate : SharpWordEstimate.{u} := by
  intro L
  refine ⟨integralUnit, ?_⟩
  intro F _
  refine ⟨fun i => generator_distance i, ?_⟩
  intro l
  have e : (FreeGroup.lift (generators F)
      (FreeGroup.mk (l.map fun i => (i, false)))).val = product F l := by
    rw [FreeGroup.lift_mk, List.map_map]
    unfold product
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons, Function.comp_apply, Bool.cond_false,
        Units.val_mul, generators_inv, ih]
  intro hl hall
  change dist (1 : Mat F L) (FreeGroup.lift (generators F)
      (FreeGroup.mk (l.map fun i => (i, false)))).val = L + 1
  rw [e]
  exact product_distance _ hl hall

end B0186
