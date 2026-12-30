module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Tactic.Abel

public section

namespace B0192

variable {R A B C E F : Type*} [Ring R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]

theorem exists_lift_of_range_le [Module.Projective R A] (f : A →ₗ[R] C) (g : B →ₗ[R] C)
    (h : f.range ≤ g.range) : ∃ t : A →ₗ[R] B, ∀ x, g (t x) = f x := by
  let u := f.codRestrict g.range (fun x => h (LinearMap.mem_range_self f x))
  obtain ⟨t, ht⟩ := Module.projective_lifting_property g.rangeRestrict u
    (LinearMap.range_eq_top.mp g.range_rangeRestrict)
  exact ⟨t, fun x => congrArg Subtype.val (DFunLike.congr_fun ht x)⟩

variable [Module.Projective R A] [Module.Projective R B]
  [Module.Projective R E] [Module.Projective R F]

theorem exists_second_syzygy_maps (f : A →ₗ[R] B) (p : B →ₗ[R] C) (g : F →ₗ[R] E)
    (q : E →ₗ[R] C) (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hf : f.range = p.ker) (hg : g.range = q.ker) :
    ∃ (w : A →ₗ[R] F) (t : f.ker →ₗ[R] g.ker) (l : g.ker →ₗ[R] f.ker)
      (a : A →ₗ[R] f.ker), ∀ x : f.ker, (t x).val = w x.val ∧ a x.val + l (t x) = x := by
  obtain ⟨u, hu⟩ := exists_lift_of_range_le p q
    (by rw [LinearMap.range_eq_top.mpr hq]; exact le_top)
  obtain ⟨v, hv⟩ := exists_lift_of_range_le q p
    (by rw [LinearMap.range_eq_top.mpr hp]; exact le_top)
  have h₁ (x) : p (f x) = 0 := by
    rw [← LinearMap.mem_ker, ← hf]
    exact LinearMap.mem_range_self f x
  have h₂ (x) : q (g x) = 0 := by
    rw [← LinearMap.mem_ker, ← hg]
    exact LinearMap.mem_range_self g x
  obtain ⟨w, hw⟩ := exists_lift_of_range_le (u.comp f) g (by
    rw [hg]
    rintro _ ⟨x, rfl⟩
    exact (hu _).trans (h₁ x))
  obtain ⟨z, hz⟩ := exists_lift_of_range_le (v.comp g) f (by
    rw [hf]
    rintro _ ⟨x, rfl⟩
    exact (hv _).trans (h₂ x))
  obtain ⟨b, hb⟩ := exists_lift_of_range_le (LinearMap.id - v.comp u) f (by
    rw [hf]
    rintro _ ⟨x, rfl⟩
    change p (x - v (u x)) = 0
    rw [map_sub, hv, hu, sub_self])
  let t := (w.comp f.ker.subtype).codRestrict g.ker (by
    intro x
    change g (w x.val) = 0
    rw [hw, LinearMap.comp_apply, LinearMap.mem_ker.mp x.2, map_zero])
  let l := (z.comp g.ker.subtype).codRestrict f.ker (by
    intro x
    change f (z x.val) = 0
    rw [hz, LinearMap.comp_apply, LinearMap.mem_ker.mp x.2, map_zero])
  let a := (LinearMap.id - z.comp w - b.comp f).codRestrict f.ker (by
    intro x
    change f (x - z (w x) - b (f x)) = 0
    rw [map_sub, map_sub, hz, LinearMap.comp_apply, hw, hb]
    exact sub_self _)
  refine ⟨w, t, l, a, fun x => ⟨rfl, Subtype.ext ?_⟩⟩
  change x.val - z (w x.val) - b (f x.val) + z (w x.val) = x.val
  rw [LinearMap.mem_ker.mp x.2, map_zero, sub_zero, sub_add_cancel]

theorem second_syzygy_transfer {D : Type*} [AddCommGroup D] [Module R D]
    (φ : R →ₗ[R] D) (f : A →ₗ[R] B) (p : B →ₗ[R] C) (g : F →ₗ[R] E)
    (q : E →ₗ[R] C) (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hf : f.range = p.ker) (hg : g.range = q.ker) [Module.Projective R g.ker]
    (he : ∀ l : g.ker →ₗ[R] R, ∃ d : F →ₗ[R] D, ∀ x : g.ker, d x.val = φ (l x)) :
    Module.Projective R f.ker ∧
      ∀ l : f.ker →ₗ[R] R, ∃ d : A →ₗ[R] D, ∀ x : f.ker, d x.val = φ (l x) := by
  obtain ⟨w, t, l, a, ht⟩ := exists_second_syzygy_maps f p g q hp hq hf hg
  constructor
  · apply Module.Projective.of_split (f.ker.subtype.prod t) (a.coprod l)
    exact LinearMap.ext fun x => (ht x).2
  intro b
  obtain ⟨d, hd⟩ := he (b.comp l)
  refine ⟨(φ.comp (b.comp a)) + d.comp w, fun x => ?_⟩
  change φ (b (a x.val)) + d (w x.val) = φ (b x)
  rw [← (ht x).1, hd, LinearMap.comp_apply, ← map_add, ← map_add, (ht x).2]

end B0192
