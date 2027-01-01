module

public import B0206.Base.Lie.DynkinFormula
public import B0206.Base.Lie.GradedNilpotent

@[expose] public section

namespace B0206.Base

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Stratification

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (σ : Stratification 𝔤)

theorem extendedAdjoint_bchProduct (a b : 𝔤) :
    σ.extendedAdjoint (bchProduct σ.step a b) =
      bchProduct σ.step (σ.extendedAdjoint a) (σ.extendedAdjoint b) :=
  map_bchProduct σ.extendedAdjointLinear
    (fun u v => by rw [Ring.lie_def]; exact σ.extendedAdjoint_lie u v) σ.step a b

theorem pow_extendedAdjoint (a : 𝔤) : σ.extendedAdjoint a ^ (σ.step + 1) = 0 := by
  have := σ.prod_extendedAdjoint_eq_zero (List.replicate (σ.step + 1) a) (by simp)
  rwa [List.map_replicate, List.prod_replicate] at this

theorem nilpotentExp_extendedAdjoint_bchProduct (a b : 𝔤) :
    nilpotentExp (σ.extendedAdjoint (bchProduct σ.step a b)) =
      nilpotentExp (σ.extendedAdjoint a) * nilpotentExp (σ.extendedAdjoint b) := by
  rw [σ.extendedAdjoint_bchProduct]
  refine (nilpotentExp_mul_nilpotentExp (A := Module.End ℝ (ℝ × 𝔤)) σ.step _ _
    fun w hw => ?_).symm
  have hmap : w.map ![σ.extendedAdjoint a, σ.extendedAdjoint b] =
      (w.map ![a, b]).map σ.extendedAdjoint := by
    rw [List.map_map]
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [hmap]
  exact σ.prod_extendedAdjoint_eq_zero _ (by rw [List.length_map, hw])

theorem eq_of_nilpotentExp_extendedAdjoint_eq {a b : 𝔤}
    (h : nilpotentExp (σ.extendedAdjoint a) = nilpotentExp (σ.extendedAdjoint b)) : a = b :=
  σ.extendedAdjoint_injective (by
    rw [← nilpotentLog_nilpotentExp ⟨_, σ.pow_extendedAdjoint a⟩, h,
      nilpotentLog_nilpotentExp ⟨_, σ.pow_extendedAdjoint b⟩])

theorem bchProduct_assoc (a b c : 𝔤) :
    bchProduct σ.step (bchProduct σ.step a b) c = bchProduct σ.step a (bchProduct σ.step b c) := by
  apply σ.eq_of_nilpotentExp_extendedAdjoint_eq
  rw [σ.nilpotentExp_extendedAdjoint_bchProduct, σ.nilpotentExp_extendedAdjoint_bchProduct,
    σ.nilpotentExp_extendedAdjoint_bchProduct, σ.nilpotentExp_extendedAdjoint_bchProduct,
    mul_assoc]

theorem bchProduct_neg_right (h : 1 ≤ σ.step) (a : 𝔤) : bchProduct σ.step a (-a) = 0 := by
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le' h
  rw [hs, bchProduct_of_lie_eq_zero s (by rw [lie_neg, lie_self, neg_zero]), add_neg_cancel]

theorem bchProduct_neg_left (h : 1 ≤ σ.step) (a : 𝔤) : bchProduct σ.step (-a) a = 0 := by
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le' h
  rw [hs, bchProduct_of_lie_eq_zero s (by rw [neg_lie, lie_self, neg_zero]), neg_add_cancel]

theorem bchProduct_zero_left' (h : 1 ≤ σ.step) (a : 𝔤) : bchProduct σ.step 0 a = a := by
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le' h
  rw [hs, bchProduct_zero_left]

theorem bchProduct_zero_right' (h : 1 ≤ σ.step) (a : 𝔤) : bchProduct σ.step a 0 = a := by
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le' h
  rw [hs, bchProduct_zero_right]

theorem bchProduct_left_cancel (h : 1 ≤ σ.step) {g x y : 𝔤}
    (hxy : bchProduct σ.step g x = bchProduct σ.step g y) : x = y := by
  have := congrArg (bchProduct σ.step (-g)) hxy
  rwa [← σ.bchProduct_assoc, ← σ.bchProduct_assoc, σ.bchProduct_neg_left h,
    σ.bchProduct_zero_left' h, σ.bchProduct_zero_left' h] at this

theorem foldl_bchProduct_left (g x : 𝔤) (v : List 𝔤) :
    v.foldl (bchProduct σ.step) (bchProduct σ.step g x) =
      bchProduct σ.step g (v.foldl (bchProduct σ.step) x) := by
  induction v generalizing x with
  | nil => rfl
  | cons w v ih => rw [List.foldl_cons, List.foldl_cons, σ.bchProduct_assoc, ih]

theorem carnotCaratheodoryDist_bchProduct_left (h : 1 ≤ σ.step) (g x y : 𝔤) :
    carnotCaratheodoryDist σ (bchProduct σ.step g x) (bchProduct σ.step g y) =
      carnotCaratheodoryDist σ x y := by
  unfold carnotCaratheodoryDist
  congr 1
  ext ℓ
  refine exists_congr fun v => and_congr_left fun _ => ?_
  rw [σ.foldl_bchProduct_left]
  exact ⟨σ.bchProduct_left_cancel h, fun e => by rw [e]⟩

end Stratification

end B0206.Base
