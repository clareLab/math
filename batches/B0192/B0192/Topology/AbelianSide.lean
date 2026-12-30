module

public import B0192.Topology.SeparatingSurface
public import B0192.LocallyIndicable.Basic
public import Mathlib.Algebra.Category.Grp.Injective

public section

namespace B0192

universe u

variable {G A B C : Type u} [Group G] [Group A] [Group B] [Group C]

theorem extend_integral_character (i : C →* A) (hi : Function.Injective i)
    (ha : ∀ a b : A, a * b = b * a) (χ : C →* Multiplicative ℤ) :
    ∃ p : A →* Multiplicative ℚ, ∀ c, (p (i c)).toAdd = ((χ c).toAdd : ℚ) := by
  let _ : CommGroup A := { (inferInstance : Group A) with mul_comm := ha }
  let _ : CommGroup C := { (inferInstance : Group C) with
    mul_comm := fun a b => hi (by rw [map_mul, map_mul, ha]) }
  let j := (MonoidHom.toAdditive i).toIntLinearMap
  let q : Additive C →+ ℚ :=
    { toFun := fun c => ((χ c.toMul).toAdd : ℚ)
      map_zero' := by simp
      map_add' := fun a b => by simp }
  let _ : Module.Injective ℤ ℚ := (Module.Baer.of_divisible ℚ).injective
  obtain ⟨p, hp⟩ := Module.Injective.extension_property ℤ ℚ (Additive C) (Additive A)
    j (fun _ _ h => hi h) q.toIntLinearMap
  refine ⟨MonoidHom.mk' (fun a => Multiplicative.ofAdd (p (Additive.ofMul a)))
    (fun a b => by rw [ofMul_mul, map_add, ofAdd_add]), fun c => ?_⟩
  exact DFunLike.congr_fun hp (Additive.ofMul c)

namespace IsGroupPushout

variable {i : C →* A} {j : C →* B} {l : A →* G} {r : B →* G}
  (h : IsGroupPushout i j l r)

include h

theorem character_of_abelian_side [IsMulFG G] (hi : Function.Injective i)
    (ha : ∀ a b : A, a * b = b * a)
    (χ : B →* Multiplicative ℤ) (hs : Function.Surjective χ) :
    ∃ ψ : G →* Multiplicative ℤ, Function.Surjective ψ := by
  obtain ⟨p, hp⟩ := extend_integral_character i hi ha (χ.comp j)
  let D := ULift.{u} (Multiplicative ℚ)
  let a : A →* D := MonoidHom.mk' (fun x => ULift.up (p x))
    (fun x y => by rw [map_mul]; rfl)
  let b : B →* D := MonoidHom.mk' (fun x =>
    ULift.up (Multiplicative.ofAdd ((χ x).toAdd : ℚ))) (fun x y => by
      rw [map_mul, toAdd_mul, Int.cast_add, ofAdd_add]; rfl)
  obtain ⟨q, _, hq⟩ := h.lift D a b (fun c => congrArg
    (fun z : ℚ => ULift.up (Multiplicative.ofAdd z)) (hp c))
  obtain ⟨x, hx⟩ := hs (Multiplicative.ofAdd 1)
  obtain ⟨S, hS⟩ := Group.isMulFG_iff.mp (inferInstance : IsMulFG G)
  refine exists_surjective_of_isAddOn_top S hS (fun g => (q g).down.toAdd)
    (fun x _ y _ => congrArg (fun z : D => z.down.toAdd) (map_mul q x y)) (r x) ?_
  rw [hq]
  change ((χ x).toAdd : ℚ) ≠ 0
  simp [hx]

theorem virtual_character_of_abelian_edge [Group.ResiduallyFinite G] [IsMulFG G]
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hc : ∀ a b : C, a * b = b * a)
    (ha : ∃ χ : A →* Multiplicative ℤ, Function.Surjective χ)
    (hb : ∃ χ : B →* Multiplicative ℤ, Function.Surjective χ) :
    ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧
      ∃ χ : N →* Multiplicative ℤ, Function.Surjective χ := by
  have ht (hχ : ∃ χ : G →* Multiplicative ℤ, Function.Surjective χ) :
      ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧
        ∃ χ : N →* Multiplicative ℤ, Function.Surjective χ := by
    obtain ⟨χ, hχ⟩ := hχ
    let e : (⊤ : Subgroup G) ≃* G := Subgroup.topEquiv
    exact ⟨⊤, inferInstance, inferInstance, χ.comp e.toMonoidHom, hχ.comp e.surjective⟩
  by_cases hA : ∀ a b : A, a * b = b * a
  · obtain ⟨χ, hs⟩ := hb
    exact ht (h.character_of_abelian_side hi hA χ hs)
  by_cases hB : ∀ a b : B, a * b = b * a
  · obtain ⟨χ, hs⟩ := ha
    exact ht (h.symm.character_of_abelian_side hj hB χ hs)
  push Not at hA hB
  obtain ⟨a, a', ha'⟩ := hA
  obtain ⟨b, b', hb'⟩ := hB
  obtain ⟨hl, hr⟩ := h.injective hi hj
  exact h.exists_finiteIndex_character hc
    ⟨a, a', by rw [← map_mul, ← map_mul]; exact fun e => ha' (hl e)⟩
    ⟨b, b', by rw [← map_mul, ← map_mul]; exact fun e => hb' (hr e)⟩

end IsGroupPushout

end B0192
