module

public import B0196.Identification.Surjective
public import B0196.Pictures.TensorEvaluation
public import B0196.Wreath.ProductAction

@[expose] public section

namespace B0196

open B0190.Statements B0190.Statements.Diagram Statements

noncomputable section

namespace Identification

def cons {β : Type*} (b : β) (s : ℕ → β) : ℕ → β
  | 0 => b
  | k + 1 => s k

@[simp] theorem cons_zero {β : Type*} (b : β) (s : ℕ → β) : cons b s 0 = b := rfl

@[simp] theorem cons_succ {β : Type*} (b : β) (s : ℕ → β) (k : ℕ) : cons b s (k + 1) = s k :=
  rfl

theorem cons_head_tail {β : Type*} (s : ℕ → β) : cons (s 0) (fun k => s (k + 1)) = s :=
  funext fun k => by cases k <;> rfl

variable {α V : Type*} {m : ℕ} (e : V ≃ (ℕ → (Fin m → V)))

def leftTable : (Fin 1 → V) ≃ (Fin (m + 1) → V) where
  toFun a := Fin.cons (e.symm fun k => e (a 0) (k + 1)) (e (a 0) 0)
  invFun g _ := e.symm (cons (Fin.tail g) (e (g 0)))
  left_inv a := by
    funext i
    obtain rfl := Subsingleton.elim i 0
    simp [cons_head_tail]
  right_inv g := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp
    · simp [Fin.tail]

def rightTableAux : (Fin 1 → V) ≃ (Fin (m + 1) → V) where
  toFun b := Fin.snoc (e (b 0) 0) (e.symm fun k => e (b 0) (k + 1))
  invFun g _ := e.symm (cons (Fin.init g) (e (g (Fin.last m))))
  left_inv b := by
    funext i
    obtain rfl := Subsingleton.elim i 0
    simp [cons_head_tail]
  right_inv g := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp
    · simp [Fin.init]

def rightTable (z : α) (v : List α) (hv : v.length = m) :
    (Fin [z].length → V) ≃ (Fin (v ++ [z]).length → V) :=
  (rightTableAux e).trans (Equiv.arrowCongr (finCongr (by simp [hv])) (Equiv.refl V))

def coordinatePerm {X : Type*} : Equiv.Perm X →* Equiv.Perm (Multiplicative ℤ → X) where
  toFun f :=
    { toFun := fun y => Function.update y 1 (f (y 1))
      invFun := fun y => Function.update y 1 (f.symm (y 1))
      left_inv := fun y => by
        funext k
        by_cases hk : k = 1
        · subst hk
          simp
        · simp [Function.update_of_ne hk]
      right_inv := fun y => by
        funext k
        by_cases hk : k = 1
        · subst hk
          simp
        · simp [Function.update_of_ne hk] }
  map_one' := by
    ext y k
    by_cases hk : k = 1
    · subst hk
      simp
    · simp
  map_mul' f g := by
    ext y k
    by_cases hk : k = 1
    · subst hk
      simp [Equiv.Perm.mul_apply]
    · simp [Function.update_of_ne hk, Equiv.Perm.mul_apply]

theorem coordinatePerm_apply {X : Type*} (f : Equiv.Perm X) (y : Multiplicative ℤ → X) :
    coordinatePerm f y = Function.update y 1 (f (y 1)) := rfl

theorem productPerm_single_one {K X : Type*} [Group K] (ρ : K →* Equiv.Perm X) (a : K) :
    restrictedWreath.productPerm ρ (restrictedWreath.single 1 a) = coordinatePerm (ρ a) := by
  ext y k
  rw [restrictedWreath.productPerm_apply, restrictedWreath.single_left,
    restrictedWreath.single_right, inv_one, one_mul, coordinatePerm_apply]
  by_cases hk : k = 1
  · subst hk
    simp
  · rw [Pi.mulSingle_eq_of_ne hk, map_one, Function.update_of_ne hk]
    rfl

end Identification

end

end B0196
