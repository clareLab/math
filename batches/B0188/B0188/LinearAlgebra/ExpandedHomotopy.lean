module

public import B0188.LinearAlgebra.ExpandedComplex
public import B0188.LinearAlgebra.CommutatorPower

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

def homotopy (n : ℕ) [NeZero n] (s : X →ₗ[k] V) (t : Y →ₗ[k] W) :
    Expansion n X Y Z →ₗ[k] Expansion n U V W where
  toFun x := (0, (fun i => if i.val + 1 = n then s x.1 else 0), t (x.2.1 0))
  map_add' x y := by
    refine Prod.ext (add_zero _).symm (Prod.ext (funext fun i => ?_) (map_add t _ _))
    dsimp
    split <;> simp
  map_smul' a x := by
    refine Prod.ext (smul_zero _).symm (Prod.ext (funext fun i => ?_) (map_smul t _ _))
    dsimp
    split <;> simp

def component (x : A) (j : ℕ) : B :=
  (differential n D E ^ (n - j)) (homotopy n s t ((differential n d e ^ j) x))

theorem component_first (x : A) (j : ℕ) :
    (component d e D E s t x j).1 = if j = 0 then D (s x.1) else 0 := by
  let y := (differential n d e ^ j) x
  have hn := NeZero.ne n
  by_cases hj : n ≤ j
  · rw [component, Nat.sub_eq_zero_of_le hj, pow_zero, one_apply_eq_self,
      ite_eq_right (by omega)]
    rfl
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show n - j ≠ 0 by omega)
  rw [component, hm, pow_first D E _ m (by omega)]
  change D (if m + 1 = n then s y.1 else 0) = _
  by_cases h : j = 0
  · subst j
    simp [y, show m + 1 = n by omega]
  rw [ite_eq_right (by omega), map_zero, ite_eq_right h]

theorem component_last (x : A) (j : ℕ) (hj : j ≤ n) :
    (component d e D E s t x j).2.2 = if j = n then t (e x.2.2) else 0 := by
  rw [component, pow_last]
  by_cases h : j = n
  · subst j
    rw [ite_eq_left (Nat.sub_self n), ite_eq_left rfl]
    change t (((differential n d e ^ n) x).2.1 0) = _
    rw [pow_middle]
    simp
  rw [ite_eq_right (by omega), ite_eq_right h]

theorem component_middle (x : A) (i : Fin n) (j : ℕ) (hj : j ≤ n) :
    (component d e D E s t x j).2.1 i =
      (if j = i.val then E (t (x.2.1 i)) else 0) +
      (if j = i.val + 1 then s (d (x.2.1 i)) else 0) := by
  let y := (differential n d e ^ j) x
  rw [component, pow_middle]
  by_cases h : i.val < j
  · rw [dite_eq_left (by omega), ite_eq_right (by omega : ¬ j = i.val), zero_add]
    change (if i.val + (n - j) + 1 = n then s y.1 else 0) = _
    by_cases h' : j = i.val + 1
    · subst j
      rw [ite_eq_left (by omega), ite_eq_left rfl]
      unfold y
      rw [pow_first d e _ _ i.isLt]
    rw [ite_eq_right (by omega), ite_eq_right h']
  rw [dite_eq_right (by omega), ite_eq_right (by omega : ¬ j = i.val + 1), add_zero]
  by_cases h' : j = i.val
  · subst j
    rw [ite_eq_left (by omega), ite_eq_left rfl]
    change E (t (((differential n d e ^ i.val) x).2.1 0)) = _
    rw [pow_middle]
    simp [i.isLt]
  rw [ite_eq_right (by omega), ite_eq_right h']

theorem homotopy_formula [Fact (n + 1).Prime] [CharP k (n + 1)] (x : A) :
    ((commutatorMap (differential n d e) (differential n D E) ^ n)
      (homotopy n s t)) x =
      (D (s x.1), (fun i => E (t (x.2.1 i)) + s (d (x.2.1 i))), t (e x.2.2)) := by
  rw [commutatorMap_pow_pred]
  change ∑ j ∈ Finset.range (n + 1), component d e D E s t x j = _
  refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) ?_)
  · simp [Prod.fst_sum, component_first]
  · rw [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply]
    have h := Finset.sum_congr (s₁ := Finset.range (n + 1)) rfl
      (fun j hj => component_middle d e D E s t x i j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    rw [h, Finset.sum_add_distrib]
    simp [show i.val < n + 1 by omega, i.isLt]
  · rw [Prod.snd_sum, Prod.snd_sum]
    have h := Finset.sum_congr (s₁ := Finset.range (n + 1)) rfl
      (fun j hj => component_last d e D E s t x j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    rw [h]
    simp

end B0188.Expansion
