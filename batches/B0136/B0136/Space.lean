module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0136

abbrev Plane : Type := ZMod 2 × ZMod 2

abbrev Space : Type := ZMod 2 × Plane

def dot (u v : Space) : ZMod 2 := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

def sign (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

theorem sign_add (a b : ZMod 2) : sign (a + b) = sign a * sign b := by
  revert a b
  decide

theorem sign_zero : sign 0 = 1 := rfl

theorem sign_one : sign 1 = -1 := rfl

theorem intCast_sign (a : ZMod 2) : ((sign a : ℤ) : ZMod 2) = 1 := by
  unfold sign
  split_ifs
  · simp
  · simp only [Int.cast_neg, Int.cast_one]
    decide

theorem dot_add_right (u v w : Space) : dot u (v + w) = dot u v + dot u w := by
  simp only [dot, Prod.fst_add, Prod.snd_add]
  ring

theorem dot_zero_right (u : Space) : dot u 0 = 0 := by
  simp [dot]

def toSpace (g : Multiplicative (Fin 3 → ZMod 2)) : Space :=
  (Multiplicative.toAdd g 0, Multiplicative.toAdd g 1, Multiplicative.toAdd g 2)

theorem toSpace_mul (g h : Multiplicative (Fin 3 → ZMod 2)) :
    toSpace (g * h) = toSpace g + toSpace h := rfl

theorem toSpace_one : toSpace 1 = 0 := rfl

theorem toSpace_injective : Function.Injective toSpace := by
  intro g h hgh
  simp only [toSpace, Prod.mk.injEq] at hgh
  obtain ⟨h0, h1, h2⟩ := hgh
  apply Multiplicative.toAdd.injective
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem toSpace_eq_zero_iff (g : Multiplicative (Fin 3 → ZMod 2)) : toSpace g = 0 ↔ g = 1 := by
  rw [← toSpace_one]
  exact toSpace_injective.eq_iff

theorem toSpace_surjective : Function.Surjective toSpace := by
  intro t
  refine ⟨Multiplicative.ofAdd ![t.1, t.2.1, t.2.2], ?_⟩
  rfl

theorem sum_sign_mul_sign : ∀ u v : Space,
    ∑ t : Space, sign (dot u t) * sign (dot v t) = if u = v then 8 else 0 := by
  decide

theorem sum_toSpace_sign_mul_sign (u v : Space) :
    ∑ g : Multiplicative (Fin 3 → ZMod 2), sign (dot u (toSpace g)) * sign (dot v (toSpace g)) =
      if u = v then 8 else 0 := by
  rw [← sum_sign_mul_sign u v]
  exact Function.Bijective.sum_comp ⟨toSpace_injective, toSpace_surjective⟩
    (fun t => sign (dot u t) * sign (dot v t))

def coordinateMap (t c : Space) : Space :=
  let w : Space := if t.1 = 1 then (1, 0, 0) else if t.2.1 = 1 then (0, 1, 0) else (0, 0, 1)
  let u : Space := if t.1 = 1 then (t.2.1, 1, 0) else (1, 0, 0)
  let v : Space :=
    if t.1 = 1 then (t.2.2, 0, 1) else if t.2.1 = 1 then (0, t.2.2, 1) else (0, 1, 0)
  c.1 • w + c.2.1 • u + c.2.2 • v

theorem coordinateMap_bijective : ∀ t, Function.Bijective (coordinateMap t) := by
  decide

theorem dot_coordinateMap : ∀ t, t ≠ 0 → ∀ c, dot (coordinateMap t c) t = c.1 := by
  decide

noncomputable def coordinateEquiv (t : Space) : Space ≃ Space :=
  Equiv.ofBijective _ (coordinateMap_bijective t)

theorem coordinateEquiv_apply (t c : Space) : coordinateEquiv t c = coordinateMap t c := rfl

theorem exists_dot_ne : ∀ u v : Space, u ≠ v → ∃ t : Space, dot u t ≠ dot v t := by
  decide

end B0136
