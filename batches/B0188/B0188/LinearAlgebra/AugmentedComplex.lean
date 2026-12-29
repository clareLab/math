module

public import Mathlib.Algebra.Module.Injective
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public section

noncomputable section

namespace B0188

open LinearMap

universe u v w

variable {R : Type u} [Ring R]

theorem exists_comp_of_injective {X Y Z : Type v} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    (hi : Module.Injective R Z) (f : X →ₗ[R] Y) (g : X →ₗ[R] Z) (hk : ker f ≤ ker g) :
    ∃ h : Y →ₗ[R] Z, ∀ x, h (f x) = g x := by
  let l := (ker f).liftQ g hk
  let a := l ∘ₗ f.quotKerEquivRange.symm.toLinearMap
  obtain ⟨h, hh⟩ := hi.out (range f).subtype (range f).subtype_injective a
  refine ⟨h, fun x => ?_⟩
  have he : h (f x) = l (f.quotKerEquivRange.symm ⟨f x, mem_range_self f x⟩) :=
    hh ⟨f x, mem_range_self f x⟩
  rw [he, quotKerEquivRange_symm_apply_image]
  rfl

structure AugmentedComplex (R : Type u) [Ring R] where
  X : ℕ → Type v
  [add : ∀ i, AddCommGroup (X i)]
  [scalar : ∀ i, Module R (X i)]
  d : ∀ i, X (i + 1) →ₗ[R] X i
  exact_zero : ∀ i x, d i (d (i + 1) x) = 0

namespace AugmentedComplex

attribute [instance] add scalar

variable {C D E : AugmentedComplex.{u,v} R}

def cycles (C : AugmentedComplex R) : ∀ i, Submodule R (C.X i)
  | 0 => ⊤
  | i + 1 => ker (C.d i)

theorem mem_cycles (C : AugmentedComplex R) (i : ℕ) (x : C.X (i + 1)) :
    C.d i x ∈ C.cycles i := by
  cases i with
  | zero => exact Submodule.mem_top
  | succ i => exact mem_ker.mpr (C.exact_zero i x)

structure Transition (C D : AugmentedComplex.{u,v} R) where
  map : ∀ i, C.X i →ₗ[R] D.X i
  comm : ∀ i x, map i (C.d i x) = D.d i (map (i + 1) x)
  bijective : Function.Bijective (map 0)

def Transition.comp (f : Transition D E) (g : Transition C D) : Transition C E where
  map i := f.map i ∘ₗ g.map i
  comm i x := by simp only [comp_apply, g.comm, f.comm]
  bijective := f.bijective.comp g.bijective

def Transition.Vanishes (f : Transition C D) : Prop :=
  ∀ i, ∀ x ∈ C.cycles i, f.map i x ∈ range (D.d i)

theorem exists_lift_of_transition (f : Transition D E) (g : Transition C D)
    (hg : g.Vanishes) (i : ℕ) (hi : Module.Injective R (E.X (i + 1)))
    (s : D.X (i + 1) →ₗ[R] E.X (i + 2))
    (hs : ∀ x ∈ D.cycles (i + 1), E.d (i + 1) (s x) = f.map (i + 1) x) :
    ∃ t : C.X i →ₗ[R] E.X (i + 1), ∀ x ∈ C.cycles i, E.d i (t x) = (f.comp g).map i x := by
  let l := f.map (i + 1) - E.d (i + 1) ∘ₗ s
  have hk : ker (D.d i) ≤ ker l := fun x hx =>
    mem_ker.mpr (sub_eq_zero.mpr (hs x hx).symm)
  obtain ⟨h, hh⟩ := exists_comp_of_injective hi (D.d i) l hk
  refine ⟨h ∘ₗ g.map i, fun x hx => ?_⟩
  obtain ⟨y, hy⟩ := hg i x hx
  change E.d i (h (g.map i x)) = f.map i (g.map i x)
  rw [← hy, hh, f.comm]
  change E.d i (f.map (i + 1) y - E.d (i + 1) (s y)) = _
  rw [map_sub, E.exact_zero, sub_zero]

variable {ι : Type w} (F : ι → AugmentedComplex.{u,v} R)
  (hf : ∀ a, ∃ (b : ι) (f : Transition (F b) (F a)), f.Vanishes)

include hf in
theorem exists_lift (a : ι) (hi : ∀ i, Module.Injective R ((F a).X (i + 1)))
    (n : ℕ) (hn : ∀ i ≥ n, ∀ x, (F a).d i x = 0) (m i : ℕ) (h : i + m = n) :
    ∃ (b : ι) (f : Transition (F b) (F a)) (s : (F b).X i →ₗ[R] (F a).X (i + 1)),
      ∀ x ∈ (F b).cycles i, (F a).d i (s x) = f.map i x := by
  induction m generalizing i with
  | zero =>
    obtain ⟨b, f, hv⟩ := hf a
    refine ⟨b, f, 0, fun x hx => ?_⟩
    obtain ⟨y, hy⟩ := hv i x hx
    rw [← hy, hn i (by omega), hn i (by omega)]
  | succ m ih =>
    obtain ⟨b, f, s, hs⟩ := ih (i + 1) (by omega)
    obtain ⟨c, g, hg⟩ := hf b
    exact ⟨c, f.comp g, exists_lift_of_transition f g hg i (hi i) s hs⟩

include hf in
theorem exists_section (a : ι) (hi : ∀ i, Module.Injective R ((F a).X (i + 1)))
    (n : ℕ) (hn : ∀ i ≥ n, ∀ x, (F a).d i x = 0) :
    ∃ s : (F a).X 0 →ₗ[R] (F a).X 1, ∀ x, (F a).d 0 (s x) = x := by
  obtain ⟨b, f, s, hs⟩ := exists_lift F hf a hi n hn n 0 (Nat.zero_add _)
  let e := LinearEquiv.ofBijective (f.map 0) f.bijective
  refine ⟨s ∘ₗ e.symm.toLinearMap, fun x => ?_⟩
  exact (hs (e.symm x) Submodule.mem_top).trans (e.apply_symm_apply x)

end AugmentedComplex

end B0188
