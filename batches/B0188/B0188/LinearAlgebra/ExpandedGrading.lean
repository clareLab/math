module

public import B0188.LinearAlgebra.ExpandedMap
public import B0188.LinearAlgebra.GradedTensorMap

@[expose] public section

open B0176

noncomputable section

namespace B0188.Expansion

open LinearMap

variable {k X Y Z U V W : Type*} [Field k]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {n : ℕ} [NeZero n] (d : Y →ₗ[k] X) (e : Z →ₗ[k] Y) (D : V →ₗ[k] U) (E : W →ₗ[k] V)
  (s : X →ₗ[k] V) (t : Y →ₗ[k] W)

local notation "A" => Expansion n X Y Z
local notation "B" => Expansion n U V W

def projection (n : ℕ) (i : Fin (n + 2)) : Module.End k (Expansion n X Y Z) where
  toFun x := (if i.val = 0 then x.1 else 0,
    (fun j => if i.val = j.val + 1 then x.2.1 j else 0),
    if i.val = n + 1 then x.2.2 else 0)
  map_add' _ _ := by
    refine Prod.ext ?_ (Prod.ext (funext fun j => ?_) ?_) <;> dsimp <;> split <;> simp
  map_smul' _ _ := by
    refine Prod.ext ?_ (Prod.ext (funext fun j => ?_) ?_) <;> dsimp <;> split <;> simp

theorem sum_projection {M : Type*} [AddCommGroup M] (n m : ℕ) (hm : m < n + 2) (x : M) :
    (∑ i : Fin (n + 2), if i.val = m then x else 0) = x := by
  rw [Finset.sum_eq_single (⟨m, hm⟩ : Fin (n + 2))]
  · rw [ite_eq_left rfl]
  · exact fun i _ hi => ite_eq_right (fun h => hi (Fin.ext h))
  · simp

def grading (n : ℕ) (k X Y Z : Type*) [Field k]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z] :
    Grading k (Expansion n X Y Z) (n + 2) where
  proj := projection n
  sum x := by
    refine Prod.ext ?_ (Prod.ext (funext fun j => ?_) ?_)
    · rw [Prod.fst_sum]
      exact sum_projection n 0 (by omega) x.1
    · rw [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply]
      exact sum_projection n (j.val + 1) (by omega) (x.2.1 j)
    · rw [Prod.snd_sum, Prod.snd_sum]
      exact sum_projection n (n + 1) (by omega) x.2.2
  orthogonal i j hij x := by
    have h : i.val ≠ j.val := fun e => hij (Fin.ext e)
    refine Prod.ext ?_ (Prod.ext (funext fun l => ?_) ?_) <;>
      simp only [projection, coe_mk, AddHom.coe_mk, Prod.fst_zero, Prod.snd_zero,
        Pi.zero_apply] <;> split_ifs <;> first | rfl | omega

omit [NeZero n] in
theorem grading_map (f : X →ₗ[k] U) (g : Y →ₗ[k] V) (l : Z →ₗ[k] W)
    (i : Fin (n + 2)) (x : A) :
    (grading n k U V W).proj i (map n f g l x) =
      map n f g l ((grading n k X Y Z).proj i x) := by
  refine Prod.ext ?_ (Prod.ext (funext fun j => ?_) ?_) <;>
    simp only [grading, projection, map, coe_mk, AddHom.coe_mk] <;> split <;> simp

theorem grading_differential (i j : Fin (n + 2)) (h : j.val ≠ i.val + 1) (x : A) :
    (grading n k X Y Z).proj i
      (differential n d e ((grading n k X Y Z).proj j x)) = 0 := by
  refine Prod.ext ?_ (Prod.ext (funext fun l => ?_) ?_)
  · change (if i.val = 0 then d (if j.val = 0 + 1 then x.2.1 0 else 0) else 0) = 0
    split_ifs <;> first | rfl | exact map_zero _ | omega
  · simp only [grading, projection, differential, coe_mk, AddHom.coe_mk, Prod.snd_zero,
      Prod.fst_zero, Pi.zero_apply]
    split_ifs <;> first | rfl | exact map_zero _ | omega
  · simp [grading, projection, differential]

end B0188.Expansion
