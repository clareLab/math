module

public import B0192.Tree.ConnectedTransversal
public import B0192.Tree.Immersion
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.Coset.Defs

@[expose] public section

namespace B0192.TreeAction

open SimpleGraph MulAction

universe u

variable {H : Type u} {F : Type*} [Group H] [Group F] (T : TreeAction H)
  {R : Set T.V} (B : R → Subgroup F)

def cosetDevelopment : SimpleGraph (Σ r : R, F ⧸ B r) where
  Adj z z' := T.graph.Adj z.1.val z'.1.val ∧
    ∃ g : F, z.2 = (g : F ⧸ B z.1) ∧ z'.2 = (g : F ⧸ B z'.1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.choose, h.2.choose_spec.2, h.2.choose_spec.1⟩⟩
  loopless := ⟨fun _ h => T.graph.loopless.irrefl _ h.1⟩

variable (f : F →* H) (hb : ∀ r : R, ∀ g ∈ B r, f g • r.val = r.val)

def cosetImmersion (hb : ∀ r : R, ∀ g ∈ B r, f g • r.val = r.val) :
    T.cosetDevelopment B →g T.graph where
  toFun z := Quotient.liftOn' z.2 (fun g => f g • z.1.val) fun a b hab => by
    rw [QuotientGroup.leftRel_apply] at hab
    have hh := hb z.1 _ hab
    rw [map_mul, map_inv, mul_smul, inv_smul_eq_iff] at hh
    exact hh.symm
  map_rel' := by
    rintro ⟨r, q⟩ ⟨s, p⟩ ⟨h, g, he, he'⟩
    dsimp only at he he'
    subst q p
    exact T.map_adj (f g) h

theorem locallyInjective_cosetImmersion (hr : T.IsPartialTransversal R)
    (ht : ∀ x y, T.graph.Adj x y → ∀ g : H, g • x = x → g • y = y → g = 1)
    (hi : ∀ r : R, ∀ g ∈ B r, f g = 1 → g = 1) :
    IsLocallyInjective (T.cosetImmersion B f hb) := by
  rintro ⟨r, q⟩ ⟨s, a⟩ ⟨t, b⟩ ⟨h, g, hq, ha⟩ ⟨_, k, hp, hk⟩ he
  dsimp only at ha hk
  subst a b
  change f g • s.val = f k • t.val at he
  have hs : s = t := Subtype.ext (hr.1 _ s.2 _ t.2 ((f k)⁻¹ * f g) (by
    rw [mul_smul, he, inv_smul_smul]))
  subst t
  have hm : g⁻¹ * k ∈ B r := QuotientGroup.eq.mp (hq.symm.trans hp)
  have heq : f (g⁻¹ * k) = 1 := by
    apply ht _ _ h _ (hb r _ hm)
    rw [map_mul, map_inv, mul_smul, ← he, inv_smul_smul]
  rw [inv_mul_eq_one.mp (hi r _ hm heq)]

theorem preconnected_cosetDevelopment (hr : T.IsPartialTransversal R)
    (hg : Subgroup.closure {g : F | ∃ r : R, g ∈ B r} = ⊤) :
    (T.cosetDevelopment B).Preconnected := by
  obtain ⟨o⟩ := hr.2.nonempty
  let z (g : F) (r : R) : Σ r : R, F ⧸ B r := ⟨r, g⟩
  have step (g : F) (r s : R) : (T.cosetDevelopment B).Reachable (z g r) (z g s) := by
    let i : T.graph.induce R →g T.cosetDevelopment B :=
      ⟨z g, fun h => ⟨h, g, rfl, rfl⟩⟩
    exact (hr.2.preconnected r s).map i
  have jump (x y : F) (r : R) (hy : y ∈ B r) : z (x * y) r = z x r := by
    apply congrArg (Sigma.mk r)
    rw [QuotientGroup.eq, mul_inv_rev, inv_mul_cancel_right, inv_mem_iff]
    exact hy
  have hall (v) : (T.cosetDevelopment B).Reachable (z 1 o) v := by
    obtain ⟨s, q⟩ := v
    induction q using QuotientGroup.induction_on with
    | H g =>
      change (T.cosetDevelopment B).Reachable (z 1 o) (z g s)
      have hm : g ∈ Subgroup.closure {g : F | ∃ r : R, g ∈ B r} := by
        rw [hg]
        exact Subgroup.mem_top _
      induction hm using Subgroup.closure_induction_right generalizing s with
      | one => exact step 1 o s
      | mul_right x _ y hy ih =>
        obtain ⟨r, hy⟩ := hy
        have h := step (x * y) r s
        rw [jump _ _ _ hy] at h
        exact (ih r).trans h
      | mul_inv_cancel x _ y hy ih =>
        obtain ⟨r, hy⟩ := hy
        have h := step (x * y⁻¹) r s
        rw [jump _ _ _ ((B r).inv_mem hy)] at h
        exact (ih r).trans h
  exact fun v w => (hall v).symm.trans (hall w)

theorem injective_of_stabilizers (hr : T.IsPartialTransversal R)
    (ht : ∀ x y, T.graph.Adj x y → ∀ g : H, g • x = x → g • y = y → g = 1)
    (hi : ∀ r : R, ∀ g ∈ B r, f g = 1 → g = 1)
    (hg : Subgroup.closure {g : F | ∃ r : R, g ∈ B r} = ⊤)
    (hs : ∀ r : R, ∀ g ∈ B r, f g • r.val = r.val) : Function.Injective f := by
  have hinj := injective_of_isLocallyInjective (T.preconnected_cosetDevelopment B hr hg)
    T.isTree.isAcyclic _ (T.locallyInjective_cosetImmersion B f hs hr ht hi)
  obtain ⟨o⟩ := hr.2.nonempty
  intro a b hab
  let g := a⁻¹ * b
  have h : f g = 1 := by simp [g, hab]
  have he : T.cosetImmersion B f hs ⟨o, (g : F ⧸ B o)⟩ =
      T.cosetImmersion B f hs ⟨o, ((1 : F) : F ⧸ B o)⟩ := by
    change f g • o.val = f 1 • o.val
    rw [h, map_one]
  have hh := hinj he
  rw [Sigma.mk.inj_iff] at hh
  have hq := eq_of_heq hh.2
  rw [QuotientGroup.eq, mul_one, inv_mem_iff] at hq
  exact inv_mul_eq_one.mp (hi o g hq h)

end B0192.TreeAction
