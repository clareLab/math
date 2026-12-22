module

public import B0028.Joint
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

@[expose] public section

namespace B0028
open Finset B0021.Statements
noncomputable section

variable {K I J L : Type*}

def permEquiv (p : ModePerm) (e : J ≃ L) : J × J × J × J ≃ (Fin 4 → L) where
  toFun x := ![e x.1, e x.2.1, e x.2.2.1, e x.2.2.2] ∘ p
  invFun v := (e.symm (v (p.symm 0)), e.symm (v (p.symm 1)),
    e.symm (v (p.symm 2)), e.symm (v (p.symm 3)))
  left_inv x := by simp
  right_inv v := by
    funext j
    obtain ⟨i, rfl⟩ := p.symm.surjective j
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
    fin_cases i <;> rfl

variable [Field K]

theorem restricts_of_curryPerm [Fintype L] [Fintype J] (S : Tensor L K) (T : Tensor I K)
    (p : ModePerm) (e : J ≃ L) {W : Tensor4 J K}
    (hW : ∀ a b c d, curryPerm S p (e a) (e b) (e c) (e d) = W a b c d)
    (hR : Restricts4 W (curryPerm T p)) : Restricts S T := by
  obtain ⟨A, B, C, D, h⟩ := hR
  let F : Fin 4 → I → J → K := ![A, B, C, D]
  let M := fun (i : Fin 4) (y : I) (x : L) => F (p i) y (e.symm x)
  refine ⟨M, fun y => ?_⟩
  let a := y (p.symm 0)
  let b := y (p.symm 1)
  let c := y (p.symm 2)
  let d := y (p.symm 3)
  have hT : curryPerm T p a b c d = T y := congrArg T
    ((permEquiv p (Equiv.refl I)).apply_symm_apply y)
  rw [← hT, h, ← Equiv.sum_comp (permEquiv p e), Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun z _ =>
    sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [← hW]
  apply congrArg (· * curryPerm S p (e x) (e z) (e u) (e v))
  rw [← Equiv.prod_comp p.symm, Fin.prod_univ_four]
  simp only [M, permEquiv, Equiv.coe_fn_mk, Function.comp_apply, Equiv.apply_symm_apply]
  change A a x * B b z * C c u * D d v =
    A a (e.symm (e x)) * B b (e.symm (e z)) * C c (e.symm (e u)) * D d (e.symm (e v))
  simp

theorem restricts_tensorPower_add [Fintype I] (S T : Tensor I K) (p : ModePerm) (n m : ℕ)
    (hR : Restricts4 (kron4 (tpow (curryPerm S p) n) (curryPerm (tensorPower S m) p))
      (tpow (curryPerm T p) n)) :
    Restricts (tensorPower S (n+m)) (tensorPower T n) := by
  rw [← curryPerm_tensorPower, ← curryPerm_tensorPower] at hR
  refine restricts_of_curryPerm _ _ p (Fin.appendEquiv n m) ?_ hR
  intro a b c d
  simp only [curryPerm_tensorPower, tpow, Fin.prod_univ_add, Fin.appendEquiv_apply,
    Fin.append_left, Fin.append_right, kron4]

end
end B0028
