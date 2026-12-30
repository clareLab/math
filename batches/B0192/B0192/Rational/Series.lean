module

public import B0192.Rational.Algebra
public import B0192.Rational.Logarithm
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Int.LeastGreatest

@[expose] public section

namespace B0192

noncomputable section

variable {V : Type*} [Group V]

def coeffAdd : Option (RationalTerm V) → Option (RationalTerm V) → Option (RationalTerm V)
  | some a, some b => some (a.append b)
  | some a, none => some a
  | none, b => b

def coeffMul : Option (RationalTerm V) → Option (RationalTerm V) → Option (RationalTerm V)
  | some a, some b => some (a.mul b)
  | _, _ => none

def coeffSumRange (F : ℕ → Option (RationalTerm V)) : ℕ → Option (RationalTerm V)
  | 0 => none
  | k + 1 => coeffAdd (coeffSumRange F k) (F k)

def coeffTree : Option (RationalTerm V) → NatOrdinal
  | some a => a.tree
  | none => 0

omit [Group V] in
@[simp] theorem coeffAdd_none_left (x : Option (RationalTerm V)) : coeffAdd none x = x := rfl

omit [Group V] in
@[simp] theorem coeffAdd_none_right (x : Option (RationalTerm V)) : coeffAdd x none = x := by
  cases x <;> rfl

@[simp] theorem coeffMul_none_left (x : Option (RationalTerm V)) : coeffMul none x = none := rfl

@[simp] theorem coeffMul_none_right (x : Option (RationalTerm V)) : coeffMul x none = none := by
  cases x <;> rfl

theorem coeffTree_add (x y : Option (RationalTerm V)) :
    coeffTree (coeffAdd x y) = coeffTree x + coeffTree y := by
  cases x with
  | none => exact (zero_add _).symm
  | some a =>
    cases y with
    | none => exact (add_zero _).symm
    | some b => exact RationalTerm.tree_append a b

theorem coeffTree_mul (x y : Option (RationalTerm V)) :
    coeffTree (coeffMul x y) = coeffTree x * coeffTree y := by
  cases x with
  | none => exact (zero_mul _).symm
  | some a =>
    cases y with
    | none => exact (mul_zero _).symm
    | some b => exact RationalTerm.tree_mul a b

theorem coeffTree_sumRange (F : ℕ → Option (RationalTerm V)) :
    ∀ k, coeffTree (coeffSumRange F k) = ∑ l ∈ Finset.range k, coeffTree (F l)
  | 0 => rfl
  | k + 1 => by
    rw [coeffSumRange, coeffTree_add, coeffTree_sumRange F k, Finset.sum_range_succ]

theorem coeffTree_eq_zero {x : Option (RationalTerm V)} : coeffTree x = 0 ↔ x = none := by
  cases x with
  | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | some a => exact ⟨fun h => absurd h a.tree_ne_zero, fun h => absurd h (Option.some_ne_none a)⟩

omit [Group V] in
theorem coeffSumRange_eq_none {F : ℕ → Option (RationalTerm V)} :
    ∀ k, (∀ l < k, F l = none) → coeffSumRange F k = none
  | 0, _ => rfl
  | k + 1, h => by
    rw [coeffSumRange, coeffSumRange_eq_none k fun l hl => h l (Nat.lt_succ_of_lt hl),
      h k (Nat.lt_succ_self k)]
    rfl

omit [Group V] in
theorem coeffSumRange_eq_single {F : ℕ → Option (RationalTerm V)} {l₀ : ℕ}
    (h : ∀ l, l ≠ l₀ → F l = none) : ∀ k, l₀ < k → coeffSumRange F k = F l₀
  | 0, h0 => absurd h0 (Nat.not_lt_zero _)
  | k + 1, hk => by
    rw [coeffSumRange]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hlt | heq
    · rw [coeffSumRange_eq_single h k hlt, h k (Nat.ne_of_gt hlt), coeffAdd_none_right]
    · rw [coeffSumRange_eq_none k fun l hl => h l (by omega), coeffAdd_none_left, heq]

def twistCoeff (γ : MulAut V) (k : ℤ) (x : Option (RationalTerm V)) : Option (RationalTerm V) :=
  x.map (RationalTerm.mapUnits (γ ^ k).toMonoidHom)

theorem coeffTree_twist (γ : MulAut V) (k : ℤ) (x : Option (RationalTerm V)) :
    coeffTree (twistCoeff γ k x) = coeffTree x := by
  cases x with
  | none => rfl
  | some a => exact RationalTerm.tree_mapUnits _ a

structure RationalLaurentSeries (V : Type*) where
  coeff : ℤ → Option (RationalTerm V)
  order : ℤ
  coeff_of_lt : ∀ n < order, coeff n = none

namespace RationalLaurentSeries

def single (a : RationalTerm V) (k : ℤ) : RationalLaurentSeries V where
  coeff n := if n = k then some a else none
  order := k
  coeff_of_lt _ hn := ite_eq_right (ne_of_lt hn)

def add (S T : RationalLaurentSeries V) : RationalLaurentSeries V where
  coeff n := coeffAdd (S.coeff n) (T.coeff n)
  order := min S.order T.order
  coeff_of_lt n hn := by
    rw [S.coeff_of_lt n (lt_of_lt_of_le hn (min_le_left _ _)),
      T.coeff_of_lt n (lt_of_lt_of_le hn (min_le_right _ _))]
    rfl

def mulCoeff (γ : MulAut V) (S T : RationalLaurentSeries V) (k : ℕ) : Option (RationalTerm V) :=
  coeffSumRange (fun l => coeffMul (S.coeff (S.order + l))
    (twistCoeff γ (S.order + l) (T.coeff (T.order + (k - l : ℕ))))) (k + 1)

def mul (γ : MulAut V) (S T : RationalLaurentSeries V) : RationalLaurentSeries V where
  coeff n := if n < S.order + T.order then none else mulCoeff γ S T (n - S.order - T.order).toNat
  order := S.order + T.order
  coeff_of_lt _ hn := ite_eq_left hn

def inverseCoeff (γ : MulAut V) (ν : V) (S : RationalLaurentSeries V) (N : ℤ)
    (d : RationalTerm V) : ℕ → Option (RationalTerm V)
  | 0 => some (d.star.mapUnits (γ ^ (-N)).toMonoidHom)
  | j + 1 => coeffMul (coeffSumRange (fun i => if _h : i < j + 1 then
      coeffMul (inverseCoeff γ ν S N d i) (twistCoeff γ (i - N)
        ((S.coeff (N + ((j + 1 - i : ℕ) : ℤ))).map (RationalTerm.mulLeft ν))) else none) (j + 1))
      (some (d.star.mapUnits (γ ^ (((j + 1 : ℕ) : ℤ) - N)).toMonoidHom))
termination_by j => j

def starSeries (γ : MulAut V) (ν : V) (S : RationalLaurentSeries V) (N : ℤ)
    (d : RationalTerm V) : RationalLaurentSeries V where
  coeff n := if n < -N then none else inverseCoeff γ ν S N d (n + N).toNat
  order := -N
  coeff_of_lt _ hn := ite_eq_left hn

end RationalLaurentSeries

section Star

variable {E : Type*} [DivisionRing E] (φ : V →* Eˣ)

def coeffValue : Option (RationalTerm V) → Option E
  | some a => a.value φ
  | none => some 0

theorem exists_leadIndex (S : RationalLaurentSeries V)
    (h : ∃ n, coeffValue φ (S.coeff n) ≠ some 0) :
    ∃ N, coeffValue φ (S.coeff N) ≠ some 0 ∧ ∀ n < N, coeffValue φ (S.coeff n) = some 0 := by
  obtain ⟨N, hN, hmin⟩ := Int.exists_least_of_bdd ⟨S.order, fun n hn => by
    by_contra hlt
    exact hn (by rw [S.coeff_of_lt n (not_le.1 hlt)]; rfl)⟩ h
  exact ⟨N, hN, fun n hn => not_not.1 fun h' => absurd (hmin n h') (not_le.2 hn)⟩

def leadIndex (S : RationalLaurentSeries V) (h : ∃ n, coeffValue φ (S.coeff n) ≠ some 0) : ℤ :=
  Classical.choose (exists_leadIndex φ S h)

theorem leadIndex_spec (S : RationalLaurentSeries V) (h : ∃ n, coeffValue φ (S.coeff n) ≠ some 0) :
    coeffValue φ (S.coeff (leadIndex φ S h)) ≠ some 0 ∧
      ∀ n < leadIndex φ S h, coeffValue φ (S.coeff n) = some 0 :=
  Classical.choose_spec (exists_leadIndex φ S h)

theorem isSome_coeff_leadIndex (S : RationalLaurentSeries V)
    (h : ∃ n, coeffValue φ (S.coeff n) ≠ some 0) : (S.coeff (leadIndex φ S h)).isSome := by
  have h1 := (leadIndex_spec φ S h).1
  cases hc : S.coeff (leadIndex φ S h) with
  | none => rw [hc] at h1; exact absurd rfl h1
  | some _ => rfl

open Classical in
def seriesStar (γ : MulAut V) (ν : V) (S : RationalLaurentSeries V) :
    Option (RationalLaurentSeries V) :=
  if h : (∀ n, coeffValue φ (S.coeff n) ≠ none) ∧ ∃ n, coeffValue φ (S.coeff n) ≠ some 0 then
    some (RationalLaurentSeries.starSeries γ ν S (leadIndex φ S h.2)
      ((S.coeff (leadIndex φ S h.2)).get (isSome_coeff_leadIndex φ S h.2)))
  else none

end Star

section Expansion

variable {E : Type*} [DivisionRing E] (φ : V →* Eˣ) (γ : MulAut V) (ν : V)

def optionAdd : Option (RationalLaurentSeries V) → Option (RationalLaurentSeries V) →
    Option (RationalLaurentSeries V)
  | some S, some T => some (S.add T)
  | _, _ => none

def optionMul : Option (RationalLaurentSeries V) → Option (RationalLaurentSeries V) →
    Option (RationalLaurentSeries V)
  | some S, some T => some (S.mul γ T)
  | _, _ => none

def optionStar : Option (RationalLaurentSeries V) → Option (RationalLaurentSeries V)
  | some S => seriesStar φ γ ν S
  | none => none

mutual

def RationalTerm.expansion :
    RationalTerm (V ⋊[zpowersHom (MulAut V) γ] Multiplicative ℤ) →
      Option (RationalLaurentSeries V)
  | .mono m => RationalMonomial.expansion m
  | .add m t => optionAdd (RationalMonomial.expansion m) (RationalTerm.expansion t)

def RationalMonomial.expansion :
    RationalMonomial (V ⋊[zpowersHom (MulAut V) γ] Multiplicative ℤ) →
      Option (RationalLaurentSeries V)
  | .unit u => some (RationalLaurentSeries.single (RationalTerm.ofUnit u.left) u.right.toAdd)
  | .atom f m => optionMul γ (optionStar φ γ ν (RationalTerm.expansion f))
      (RationalMonomial.expansion m)

end

end Expansion

end

end B0192
