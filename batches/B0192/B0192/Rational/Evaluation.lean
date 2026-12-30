module

public import B0192.Rational.Term
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.Group.Hom.Defs

@[expose] public section

namespace B0192

class RationalSemiring (U : outParam (Type*)) [Group U] (R : Type*) [AddCommMonoid R] [Monoid R]
    where
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c
  right_distrib : ∀ a b c : R, (a + b) * c = a * c + b * c
  unitHom : U →* R
  star : R → R
  star_unit_mul_unit : ∀ (u v : U) (r : R),
    star (unitHom u * r * unitHom v) = unitHom v⁻¹ * star r * unitHom u⁻¹

namespace RationalSemiring

variable {U : Type*} [Group U] {R : Type*} [AddCommMonoid R] [Monoid R] [RationalSemiring U R]

theorem star_unit_mul (u : U) (r : R) :
    RationalSemiring.star (unitHom (R := R) u * r) = RationalSemiring.star r * unitHom u⁻¹ := by
  have h := star_unit_mul_unit (R := R) u 1 r
  rwa [map_one, mul_one, inv_one, map_one, one_mul] at h

theorem star_mul_unit (v : U) (r : R) :
    RationalSemiring.star (r * unitHom (R := R) v) = unitHom v⁻¹ * RationalSemiring.star r := by
  have h := star_unit_mul_unit (R := R) 1 v r
  rwa [map_one, one_mul, inv_one, map_one, mul_one] at h

end RationalSemiring

open RationalSemiring

variable {U : Type*} [Group U] {R : Type*} [AddCommMonoid R] [Monoid R] [RationalSemiring U R]

mutual

def RationalTerm.eval : RationalTerm U → R
  | .mono m => m.eval
  | .add m t => m.eval + t.eval

def RationalMonomial.eval : RationalMonomial U → R
  | .unit u => unitHom u
  | .atom f m => RationalSemiring.star f.eval * m.eval

end

namespace RationalTerm

theorem eval_eq_sum : ∀ t : RationalTerm U, (t.eval : R) = (t.toMultiset.map fun m => m.eval).sum
  | .mono m => by
    change (m.eval : R) = (({m} : Multiset _).map fun m => m.eval).sum
    rw [Multiset.map_singleton, Multiset.sum_singleton]
  | .add m t => by
    change (m.eval + t.eval : R) = ((m ::ₘ t.toMultiset).map fun m => m.eval).sum
    rw [Multiset.map_cons, Multiset.sum_cons, eval_eq_sum t]

theorem eval_map_mul_left (φ : RationalMonomial U → RationalMonomial U) (a : R)
    (h : ∀ m, ((φ m).eval : R) = a * m.eval) :
    ∀ t : RationalTerm U, ((t.map φ).eval : R) = a * t.eval
  | .mono m => h m
  | .add m t => by
    change ((φ m).eval + (t.map φ).eval : R) = a * (m.eval + t.eval)
    rw [h m, eval_map_mul_left φ a h t, RationalSemiring.left_distrib]

theorem eval_map_mul_right (φ : RationalMonomial U → RationalMonomial U) (a : R)
    (h : ∀ m, ((φ m).eval : R) = m.eval * a) :
    ∀ t : RationalTerm U, ((t.map φ).eval : R) = t.eval * a
  | .mono m => h m
  | .add m t => by
    change ((φ m).eval + (t.map φ).eval : R) = (m.eval + t.eval) * a
    rw [h m, eval_map_mul_right φ a h t, RationalSemiring.right_distrib]

end RationalTerm

namespace RationalMonomial

theorem eval_mulRight (v : U) : ∀ m : RationalMonomial U,
    ((m.mulRight v).eval : R) = m.eval * unitHom v
  | .unit u => map_mul unitHom u v
  | .atom f m => by
    change (RationalSemiring.star f.eval * (m.mulRight v).eval : R) =
      RationalSemiring.star f.eval * m.eval * unitHom v
    rw [eval_mulRight v m, mul_assoc]

end RationalMonomial

namespace RationalTerm

theorem eval_mulRight (v : U) (t : RationalTerm U) :
    ((t.mulRight v).eval : R) = t.eval * unitHom v :=
  eval_map_mul_right _ _ (RationalMonomial.eval_mulRight v) t

end RationalTerm

namespace RationalMonomial

theorem eval_mulLeft (u : U) (m : RationalMonomial U) :
    ((m.mulLeft u).eval : R) = unitHom u * m.eval := by
  cases m with
  | unit a => exact map_mul unitHom u a
  | atom f m =>
    change (RationalSemiring.star (f.mulRight u⁻¹).eval * m.eval : R) =
      unitHom u * (RationalSemiring.star f.eval * m.eval)
    rw [RationalTerm.eval_mulRight, star_mul_unit, inv_inv, mul_assoc]

theorem eval_mul : ∀ m m' : RationalMonomial U, ((m.mul m').eval : R) = m.eval * m'.eval
  | .unit u, m' => eval_mulLeft u m'
  | .atom f m, m' => by
    change (RationalSemiring.star f.eval * (m.mul m').eval : R) =
      RationalSemiring.star f.eval * m.eval * m'.eval
    rw [eval_mul m m', mul_assoc]

end RationalMonomial

namespace RationalTerm

theorem eval_mulLeft (u : U) (t : RationalTerm U) :
    ((t.mulLeft u).eval : R) = unitHom u * t.eval :=
  eval_map_mul_left _ _ (RationalMonomial.eval_mulLeft u) t

theorem eval_append : ∀ t t' : RationalTerm U, ((t.append t').eval : R) = t.eval + t'.eval
  | .mono _, _ => rfl
  | .add m t, t' => by
    change (m.eval + (t.append t').eval : R) = m.eval + t.eval + t'.eval
    rw [eval_append t t', add_assoc]

theorem eval_mul : ∀ t t' : RationalTerm U, ((t.mul t').eval : R) = t.eval * t'.eval
  | .mono m, t' => eval_map_mul_left _ _ (fun m' => RationalMonomial.eval_mul m m') t'
  | .add m t, t' => by
    change (((t'.map (m.mul ·)).append (t.mul t')).eval : R) = (m.eval + t.eval) * t'.eval
    rw [eval_append, eval_map_mul_left _ _ (fun m' => RationalMonomial.eval_mul m m') t',
      eval_mul t t', RationalSemiring.right_distrib]

theorem eval_star (t : RationalTerm U) : (t.star.eval : R) = RationalSemiring.star t.eval := by
  change (RationalSemiring.star t.eval * unitHom 1 : R) = RationalSemiring.star t.eval
  rw [map_one, mul_one]

theorem eval_ofUnit (u : U) : ((ofUnit u).eval : R) = unitHom u :=
  rfl

end RationalTerm

namespace RationalMonomial

theorem eval_eq_of_relOf {Q : RationalTerm U → RationalTerm U → Prop}
    (hQ : ∀ t t', Q t t' → (t.eval : R) = t'.eval) :
    ∀ {m m' : RationalMonomial U}, RelOf Q m m' → (m.eval : R) = m'.eval
  | .unit _, .unit _, h => congrArg unitHom h
  | .unit _, .atom _ _, h => h.elim
  | .atom _ _, .unit _, h => h.elim
  | .atom f m, .atom f' m', ⟨w, h1, h2⟩ => by
    have e1 := hQ _ _ h1
    have e2 := eval_eq_of_relOf hQ h2
    rw [RationalTerm.eval_mulLeft] at e1
    rw [eval_mulLeft] at e2
    change (RationalSemiring.star f.eval * m.eval : R) = RationalSemiring.star f'.eval * m'.eval
    rw [← e1, ← e2, star_unit_mul, inv_inv, mul_assoc, ← mul_assoc (unitHom w),
      ← map_mul (unitHom (R := R)) w w⁻¹,
      mul_inv_cancel, map_one, one_mul]
termination_by structural _ m' => m'

end RationalMonomial

namespace RationalTerm

theorem eval_eq_of_relOf {Q : RationalTerm U → RationalTerm U → Prop}
    (hQ : ∀ t t', Q t t' → (t.eval : R) = t'.eval) {t t' : RationalTerm U} (h : relOf Q t t') :
    (t.eval : R) = t'.eval := by
  rw [eval_eq_sum, eval_eq_sum]
  have h' : Multiset.Rel (fun m m' : RationalMonomial U => (m.eval : R) = m'.eval)
      t.toMultiset t'.toMultiset :=
    h.mono fun _ _ _ _ hm => RationalMonomial.eval_eq_of_relOf hQ hm
  have h'' := (Multiset.rel_map (p := (· = ·)) (f := fun m : RationalMonomial U => (m.eval : R))
    (g := fun m : RationalMonomial U => (m.eval : R))).2 h'
  rw [Multiset.rel_eq.1 h'']

theorem eval_eq_of_relLevel : ∀ (n : ℕ) {t t' : RationalTerm U}, relLevel n t t' →
    (t.eval : R) = t'.eval
  | 0, _, _, h => eval_eq_of_relOf (fun _ _ h' => h'.elim) h
  | n + 1, _, _, h => eval_eq_of_relOf (fun _ _ h' => eval_eq_of_relLevel n h') h

theorem eval_eq_of_equiv {t t' : RationalTerm U} (h : Equiv t t') : (t.eval : R) = t'.eval :=
  h.elim fun n hn => eval_eq_of_relLevel n hn

end RationalTerm

structure RationalSemiringHom (U : Type*) [Group U] (R R' : Type*) [AddCommMonoid R] [Monoid R]
    [RationalSemiring U R] [AddCommMonoid R'] [Monoid R'] [RationalSemiring U R'] where
  toFun : R → R'
  map_add : ∀ a b, toFun (a + b) = toFun a + toFun b
  map_mul : ∀ a b, toFun (a * b) = toFun a * toFun b
  map_unitHom : ∀ u : U, toFun (unitHom u) = unitHom u
  map_star : ∀ a, toFun (RationalSemiring.star a) = RationalSemiring.star (toFun a)

variable {R' : Type*} [AddCommMonoid R'] [Monoid R'] [RationalSemiring U R']

mutual

theorem RationalTerm.map_eval (φ : RationalSemiringHom U R R') :
    ∀ t : RationalTerm U, φ.toFun (t.eval : R) = (t.eval : R')
  | .mono m => RationalMonomial.map_eval φ m
  | .add m t => by
    change φ.toFun (m.eval + t.eval) = (m.eval + t.eval : R')
    rw [φ.map_add, RationalMonomial.map_eval φ m, RationalTerm.map_eval φ t]

theorem RationalMonomial.map_eval (φ : RationalSemiringHom U R R') :
    ∀ m : RationalMonomial U, φ.toFun (m.eval : R) = (m.eval : R')
  | .unit u => φ.map_unitHom u
  | .atom f m => by
    change φ.toFun (RationalSemiring.star f.eval * m.eval) =
      (RationalSemiring.star f.eval * m.eval : R')
    rw [φ.map_mul, φ.map_star, RationalTerm.map_eval φ f, RationalMonomial.map_eval φ m]

end

end B0192
