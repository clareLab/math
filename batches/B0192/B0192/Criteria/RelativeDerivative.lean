module

public import B0192.Complex.FreeProduct
public import B0192.Tree.OneRelatorProduct.Theorems
public import B0192.CrossedProduct.GroupAlgebra

public section

namespace B0192

open MonoidAlgebra

universe u

variable {P A B G k : Type u} [Group P] [Group A] [Group B] [Group G] [Field k]
  {l : A →* P} {r : B →* P} {t : P} (q : P →* G)

theorem IsHNN.exists_derivative (h : IsHNN l t (fun _ _ => False))
    (u : MonoidAlgebra k G) :
    ∃ d : P → MonoidAlgebra k G, (∀ a b, d (a * b) = d a + of k G (q a) * d b) ∧
      (∀ a, d (l a) = 0) ∧ d t = u := by
  let m := (of k G).comp q
  let f (g : P) (y : MonoidAlgebra k G) : Equiv.Perm (MonoidAlgebra k G) :=
    { toFun := fun x => y + m g * x
      invFun := fun x => m g⁻¹ * (x - y)
      left_inv := fun x => by
        dsimp only
        rw [add_sub_cancel_left, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
      right_inv := fun x => by
        dsimp only
        rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
        abel }
  let i : A →* Equiv.Perm (MonoidAlgebra k G) :=
    MonoidHom.mk' (fun a => f (l a) 0) (by
      intro a b
      apply Equiv.ext
      intro x
      change 0 + m (l (a * b)) * x = 0 + m (l a) * (0 + m (l b) * x)
      rw [zero_add, zero_add, zero_add, map_mul, map_mul, mul_assoc])
  obtain ⟨ρ, hi, ht⟩ := h.lift _ i (f t u) (by simp)
  let S (g : P) := ∀ x, ρ g x = ρ g 0 + m g * x
  have hm (a b : P) (ha : S a) (hb : S b) : S (a * b) := by
    intro x
    rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ha, ha (ρ b 0), hb x,
      mul_add, add_assoc, map_mul, mul_assoc]
  have hl (a : A) : S (l a) := by
    intro x
    rw [hi]
    change 0 + m (l a) * x = (0 + m (l a) * 0) + m (l a) * x
    rw [mul_zero, add_zero]
  have hu : S t := by
    intro x
    rw [ht]
    change u + m t * x = (u + m t * 0) + m t * x
    rw [mul_zero, add_zero]
  have hv : S t⁻¹ := by
    intro x
    rw [map_inv, ht]
    change m t⁻¹ * (x - u) = m t⁻¹ * (0 - u) + m t⁻¹ * x
    rw [← mul_add, sub_add_eq_add_sub, zero_add]
  have ha := h.induction S (by intro x; simp) (fun g a hg => hm g _ hg (hl a))
    (fun g hg => hm g _ hg hu) (fun g hg => hm g _ hg hv)
  refine ⟨fun g => ρ g 0, fun a b => ?_, fun a => ?_, ?_⟩
  · dsimp only
    rw [map_mul, Equiv.Perm.mul_apply]
    exact ha a (ρ b 0)
  · dsimp only
    rw [hi]
    exact (show 0 + m (l a) * 0 = 0 by rw [mul_zero, add_zero])
  dsimp only
  rw [ht]
  exact (show u + m t * 0 = u by rw [mul_zero, add_zero])

variable {q} {d : P → MonoidAlgebra k G}
  (hd : ∀ a b, d (a * b) = d a + of k G (q a) * d b)

include hd

theorem derivative_conjugate_zero {w z : P} (hc : IsConj w z) (hw : q w = 1)
    (hz : d w = 0) : d z = 0 := by
  obtain ⟨a, rfl⟩ := isConj_iff.mp hc
  have h1 : d 1 = 0 := by simpa only [one_mul, map_one, left_eq_add] using hd 1 1
  rw [hd, hd, hz, mul_zero, add_zero, map_mul, hw, mul_one, ← hd, mul_inv_cancel, h1]

theorem derivative_on_zpowers (ht : d t = 1 - of k G (q t)) :
    ∀ x ∈ Subgroup.zpowers t, d x = 1 - of k G (q x) := by
  rw [Subgroup.zpowers_eq_closure]
  intro x hx
  have h1 : d 1 = 0 := by simpa only [one_mul, map_one, left_eq_add] using hd 1 1
  induction hx using Subgroup.closure_induction with
  | mem a ha => exact (Set.mem_singleton_iff.mp ha).symm ▸ ht
  | one => rw [map_one, map_one, sub_self, h1]
  | mul a b _ _ ha hb =>
    rw [hd, ha, hb, map_mul, map_mul, mul_sub, mul_one]
    abel
  | inv a _ ha =>
    have h := hd a⁻¹ a
    rw [inv_mul_cancel, h1, ha, mul_sub, mul_one, ← map_mul, ← map_mul,
      inv_mul_cancel, map_one] at h
    exact (eq_neg_iff_add_eq_zero.mpr h.symm).trans (neg_sub _ _)

variable (hl : ∀ a, d (l a) = 0) (hr : ∀ b, d (r b) = 1 - of k G (q (r b)))

include hl hr

theorem derivative_alternating_cons (x : A × B) (L : List (A × B)) (g : G) :
    let a := g * q (l x.1)
    let b := a * q (r x.2)
    of k G g * d (alternatingProduct l r (x :: L)) =
      of k G a - of k G b + of k G b * d (alternatingProduct l r L) := by
  intro a b
  simp only [alternatingProduct_cons, hd, hl, hr, zero_add, a, b, map_mul,
    mul_add, mul_sub, mul_one, mul_assoc]

theorem derivative_coeff_of_notMem (L : List (A × B)) (g z : G)
    (hz : z ∉ syllablePrefixes (q.comp l) (q.comp r) g L) :
    (of k G g * d (alternatingProduct l r L)).coeff z = 0 := by
  classical
  induction L generalizing g with
  | nil =>
    have h1 : d 1 = 0 := by simpa only [one_mul, map_one, left_eq_add] using hd 1 1
    rw [alternatingProduct_nil, h1, mul_zero, coeff_zero, Finsupp.zero_apply]
  | cons x L ih =>
    simp only [syllablePrefixes, MonoidHom.comp_apply, List.mem_cons, not_or] at hz
    rw [derivative_alternating_cons hd hl hr]
    let a := g * q (l x.1)
    let b := a * q (r x.2)
    change (Finsupp.single a (1 : k)) z - (Finsupp.single b (1 : k)) z +
      (of k G b * d (alternatingProduct l r L)).coeff z = 0
    have ha : z ≠ a := hz.1
    have hb : z ≠ b := hz.2.1
    rw [Finsupp.single_eq_of_ne ha, Finsupp.single_eq_of_ne hb, sub_zero, zero_add]
    exact ih b hz.2.2

theorem derivative_ne_zero_of_nodup (L : List (A × B)) (hn : 0 < L.length)
    (hp : (syllablePrefixes (q.comp l) (q.comp r) 1 L).Nodup) :
    d (alternatingProduct l r L) ≠ 0 := by
  classical
  obtain ⟨x, L, rfl⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.mp hn)
  simp only [syllablePrefixes, MonoidHom.comp_apply, List.nodup_cons,
    List.mem_cons, not_or] at hp
  let a := 1 * q (l x.1)
  let b := a * q (r x.2)
  have he := derivative_coeff_of_notMem hd hl hr L b a hp.1.2
  intro h
  have hh := derivative_alternating_cons hd hl hr x L 1
  rw [h, mul_zero] at hh
  have hh' : (0 : MonoidAlgebra k G) = of k G a - of k G b +
      of k G b * d (alternatingProduct l r L) := hh
  have hc := congrArg (fun y : MonoidAlgebra k G => y.coeff a) hh'
  have hab : a ≠ b := hp.1.1
  change (0 : k) = (Finsupp.single a (1 : k)) a - (Finsupp.single b (1 : k)) a +
    (of k G b * d (alternatingProduct l r L)).coeff a at hc
  rw [he, add_zero, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hab, sub_zero] at hc
  exact zero_ne_one hc

end B0192
