module

public import B0192.Tree.RegularAction
public import B0192.Tree.FiberRepresentation
public import Mathlib.GroupTheory.Coset.Defs

@[expose] public section

namespace B0192.TreeAction

open MulAction

universe u

variable {P : Type u} [Group P]

structure StabilizerQuotient (T : TreeAction P) where
  N : T.V → Subgroup P
  le : ∀ x, N x ≤ stabilizer P x
  conj : ∀ (a : P) {x y}, a • x = y → ∀ g ∈ N x, a * g * a⁻¹ ∈ N y
  edge : ∀ x y, T.graph.Adj x y → ∀ g ∈ N x, g • y = y → g = 1

namespace StabilizerQuotient

variable {T : TreeAction P} (D : T.StabilizerQuotient)

abbrev Fiber (x : T.V) := (P ⧸ D.N x) × (ℕ → P)

def translate (a : P) {x y : T.V} (h : a • x = y) (z : D.Fiber x) : D.Fiber y :=
  (Quotient.liftOn' z.1 (fun t => (↑(t * a⁻¹) : P ⧸ D.N y)) (by
    intro b c he
    rw [QuotientGroup.leftRel_apply] at he
    apply QuotientGroup.eq.mpr
    rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_assoc a]
    exact D.conj a h _ he), z.2)

theorem translate_one (x : T.V) (h : (1 : P) • x = x) (z : D.Fiber x) :
    D.translate 1 h z = z := by
  obtain ⟨z, w⟩ := z
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
  change ((↑(g * (1 : P)⁻¹) : P ⧸ D.N x), w) = _
  rw [inv_one, mul_one]

theorem translate_mul (a b : P) {x y z : T.V} (h : a • x = y) (k : b • y = z)
    (e : (b * a) • x = z) (m : D.Fiber x) :
    D.translate (b * a) e m = D.translate b k (D.translate a h m) := by
  obtain ⟨u, w⟩ := m
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective u
  change ((↑(g * (b * a)⁻¹) : P ⧸ D.N z), w) = ((↑(g * a⁻¹ * b⁻¹) : P ⧸ D.N z), w)
  rw [mul_inv_rev, mul_assoc]

theorem translate_one_of_eq (a : P) (ha : a = 1) {x : T.V} (h : a • x = x)
    (z : D.Fiber x) : D.translate a h z = z := by
  subst a
  exact D.translate_one _ h z

theorem translate_inv (a : P) {x y : T.V} (h : a • x = y) (k : a⁻¹ • y = x) (m : D.Fiber x) :
    D.translate a⁻¹ k (D.translate a h m) = m := by
  rw [← D.translate_mul a a⁻¹ h k (by simp)]
  exact D.translate_one_of_eq _ (inv_mul_cancel _) _ _

end StabilizerQuotient

end B0192.TreeAction

namespace B0192.TreeAction.StabilizerQuotient

universe u

variable {P : Type u} [Group P] {T : TreeAction P} (D : T.StabilizerQuotient)

def transport (a : P) {x y : T.V} (h : a • x = y) : D.Fiber x ≃ D.Fiber y where
  toFun := D.translate a h
  invFun := D.translate a⁻¹ (show a⁻¹ • y = x by rw [← h, inv_smul_smul])
  left_inv := D.translate_inv _ _ _
  right_inv := by
    intro m
    rw [← D.translate_mul _ _ _ _ (by simp)]
    exact D.translate_one_of_eq _ (mul_inv_cancel _) _ _

def action : T.FiberAction (MonoidHom.id P) (fun x => D.Fiber x → ℤ) where
  act a x y h :=
    { toFun := fun f z => f ((D.transport a h).symm z)
      invFun := fun f z => f (D.transport a h z)
      left_inv := fun f => funext fun z => congrArg f ((D.transport a h).symm_apply_apply z)
      right_inv := fun f => funext fun z => congrArg f ((D.transport a h).apply_symm_apply z)
      map_add' := fun _ _ => rfl }
  one x h f := funext fun z => congrArg f
    (D.translate_one_of_eq _ (inv_one) (x := x) (by simp) z)
  mul a b x y z h k e f := by
    funext w
    change f ((D.transport (b * a) e).symm w) =
      f ((D.transport a h).symm ((D.transport b k).symm w))
    apply congrArg f
    apply (D.transport (b * a) e).injective
    rw [Equiv.apply_symm_apply]
    have heq (u) : D.transport (b * a) e u = D.transport b k (D.transport a h u) :=
      D.translate_mul a b h k e u
    rw [heq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem translate_eq_iff (a : P) {x : T.V} (h : a • x = x) (m : D.Fiber x) :
    D.translate a h m = m ↔ a ∈ D.N x := by
  obtain ⟨z, w⟩ := m
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
  change ((↑(g * a⁻¹) : P ⧸ D.N x), w) = ((↑g : P ⧸ D.N x), w) ↔ _
  rw [Prod.mk.injEq, eq_self, and_true, QuotientGroup.eq, mul_inv_rev, inv_inv,
    inv_mul_cancel_right]

theorem action_eq_iff (a : P) {x : T.V} (h : a • x = x) :
    (∀ m, D.action.act a (x := x) (y := x) h m = m) ↔ a ∈ D.N x := by
  classical
  constructor
  · intro hm
    let z : D.Fiber x := (↑(1 : P), fun _ => 1)
    let f (w : D.Fiber x) : ℤ := if w = z then 1 else 0
    have hh := congrFun (hm f) (D.transport a h z)
    change f ((D.transport a h).symm (D.transport a h z)) = f (D.transport a h z) at hh
    rw [Equiv.symm_apply_apply] at hh
    apply (D.translate_eq_iff a h z).mp
    by_contra hn
    have he : D.transport a h z ≠ z := hn
    simp [f, he] at hh
  intro ha m
  funext z
  change m ((D.transport a h).symm z) = m z
  exact congrArg m ((D.transport a h).symm_apply_eq.mpr ((D.translate_eq_iff a h z).mpr ha).symm)

end B0192.TreeAction.StabilizerQuotient

namespace B0192.TreeAction.StabilizerQuotient

open MulAction

universe u

variable {P : Type u} [Group P] {T : TreeAction P} (D : T.StabilizerQuotient)

@[instance_reducible]
def cosetAction (x : T.V) (E : Subgroup P) (h : E ≤ stabilizer P x) :
    MulAction E (P ⧸ D.N x) where
  smul a z := (D.translate a.val (x := x) (y := x) (h a.2) (z, fun _ => 1)).1
  one_smul z := congrArg Prod.fst (D.translate_one x (h E.one_mem) (z, fun _ => 1))
  mul_smul a b z := congrArg Prod.fst
    (D.translate_mul b.val a.val (x := x) (y := x) (z := x) (h b.2) (h a.2) (h (a * b).2)
      (z, fun _ => 1))

theorem exists_equiv_edge {x y : T.V} (h : T.graph.Adj x y)
    (E : Subgroup P) (hx : E ≤ stabilizer P x) (hy : E ≤ stabilizer P y) :
    ∃ e : E × (ℕ → P) ≃ D.Fiber x, ∀ (a g : E) z,
      e (a * g, z) = D.transport a.val (x := x) (y := x) (hx a.2) (e (g, z)) := by
  let _ := D.cosetAction x E hx
  have ht (z : P ⧸ D.N x) (a b : E) (he : a • z = b • z) : a = b := by
    let k := b⁻¹ * a
    have hk : k • z = z := by unfold k; rw [mul_smul, he, inv_smul_smul]
    have hm : k.val ∈ D.N x := (D.translate_eq_iff k.val (x := x) (hx k.2)
      (z, fun _ => 1)).mp (Prod.ext hk rfl)
    have h1 : k = 1 := Subtype.ext (D.edge _ _ h _ hm (hy k.2))
    exact (inv_mul_eq_one.mp h1).symm
  have ho : Function.Injective (fun z : P ⧸ D.N x => z.out) := Quotient.out_injective
  obtain ⟨e, he⟩ := exists_equiv_regular_action _ ho ht
  exact ⟨e, he⟩

theorem exists_edge_bijection {x y : T.V} (h : T.graph.Adj x y) :
    ∃ e : D.Fiber x ≃ D.Fiber y, ∀ (a : P) (hx : a • x = x) (hy : a • y = y) z,
      e (D.transport a hx z) = D.transport a hy (e z) := by
  let E := stabilizer P x ⊓ stabilizer P y
  obtain ⟨f, hf⟩ := D.exists_equiv_edge h E inf_le_left inf_le_right
  obtain ⟨g, hg⟩ := D.exists_equiv_edge h.symm E inf_le_right inf_le_left
  refine ⟨f.symm.trans g, fun a hx hy z => ?_⟩
  let b : E := ⟨a, hx, hy⟩
  obtain ⟨⟨k, t⟩, rfl⟩ := f.surjective z
  change g (f.symm (D.transport b.val hx (f (k, t)))) =
    D.transport b.val hy (g (f.symm (f (k, t))))
  rw [← hf b, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hg]

end B0192.TreeAction.StabilizerQuotient
