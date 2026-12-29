module

public import B0178.Configuration.PartialLinearSpace
public import B0178.Representation.RowSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

noncomputable section

namespace B0178

variable {α K : Type} [Field K] [DecidableEq α]

theorem exists_rowSpace_of_frame (W : Submodule K (α → K)) {p a b : α}
    (hpa : p ≠ a) (hpb : p ≠ b) (hab : a ≠ b)
    (h : Function.Bijective (restrictTo W {p, a, b})) :
    ∃ v : α → Fin 3 → K, rowSpace v = W ∧ v p = ![1, 0, 0] ∧
      v a = ![0, 1, 0] ∧ v b = ![0, 0, 1] := by
  have hex (i : α) : ∃ w : W, ∀ j ∈ ({p, a, b} : Set α),
      (w : α → K) j = if j = i then 1 else 0 := by
    obtain ⟨w, hw⟩ := h.surjective (fun j => if j.val = i then 1 else 0)
    exact ⟨w, fun j hj => congrFun hw ⟨j, hj⟩⟩
  choose w hw using hex
  let v : α → Fin 3 → K := fun i =>
    ![(w p : α → K) i, (w a : α → K) i, (w b : α → K) i]
  have hp : v p = ![1, 0, 0] := by simp [v, hw, hpa, hpb]
  have ha : v a = ![0, 1, 0] := by simp [v, hw, hpa.symm, hab]
  have hb : v b = ![0, 0, 1] := by simp [v, hw, hpb.symm, hab.symm]
  refine ⟨v, ?_, hp, ha, hb⟩
  have hm (c : Fin 3 → K) : (Matrix.of v).mulVecLin c ∈ W := by
    have he : (Matrix.of v).mulVecLin c = c 0 • (w p : α → K) + c 1 • (w a : α → K) +
        c 2 • (w b : α → K) := by
      funext i
      simp [mulVecLin_of_apply, dotProduct, Fin.sum_univ_succ, v, add_assoc]
    rw [he]
    exact W.add_mem (W.add_mem (W.smul_mem _ (w p).property)
      (W.smul_mem _ (w a).property)) (W.smul_mem _ (w b).property)
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    exact hm c
  · intro y hy
    let c := ![y p, y a, y b]
    refine ⟨c, ?_⟩
    suffices he : (⟨(Matrix.of v).mulVecLin c, hm c⟩ : W) = ⟨y, hy⟩ from congrArg Subtype.val he
    apply h.injective
    funext j
    obtain ⟨j, hj⟩ := j
    change (Matrix.of v).mulVecLin c j = y j
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hj
    rcases hj with rfl | rfl | rfl <;>
      simp [mulVecLin_of_apply, dotProduct, Fin.sum_univ_succ, c, hp, ha, hb]

variable [Fintype α]

theorem bijective_restrictTo_triple_iff (v : α → Fin 3 → K) {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Bijective (restrictTo (rowSpace v) {a, b, c}) ↔
      Matrix.det (Matrix.of ![v a, v b, v c]) ≠ 0 := by
  rw [← linearIndepOn_iff_det_ne_zero v hab hac hbc, bijective_restrictTo_rowSpace_iff]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  let S : Set α := {a, b, c}
  have hc : S.ncard = 3 := Set.ncard_eq_three.mpr ⟨_, _, _, hab, hac, hbc, rfl⟩
  have hi : LinearIndependent K (fun i : S => v i) := h
  have hs := hi.span_eq_top_of_card_eq_finrank' (by
    rw [Module.finrank_fin_fun, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hc])
  rw [← Set.image_eq_range] at hs
  exact le_antisymm (Submodule.span_mono (Set.image_subset_range _ _))
    (le_top.trans hs.ge)

end B0178
