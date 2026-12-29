module

public import B0176.LinearAlgebra.LinearSystem
public import Mathlib.Algebra.Module.Projective

@[expose] public section

open B0176

namespace B0188

open LinearMap

variable {k X Y Z : Type*} [Field k]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]

theorem exists_lift_of_range_le (f : X →ₗ[k] Z) (g : Y →ₗ[k] Z) (h : range f ≤ range g) :
    ∃ l : X →ₗ[k] Y, g ∘ₗ l = f ∧ ker f ≤ ker l := by
  let i := Submodule.inclusion h
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g.rangeRestrict i g.surjective_rangeRestrict
  refine ⟨s ∘ₗ f.rangeRestrict, LinearMap.ext fun x => ?_, fun x hx => ?_⟩
  · exact congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict x))
  · have hz : f.rangeRestrict x = 0 := Subtype.ext (mem_ker.mp hx)
    rw [mem_ker, comp_apply, hz, map_zero]

variable {U V W : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

theorem exists_chain_homotopy (d : Y →ₗ[k] X) (e : Z →ₗ[k] Y)
    (D : V →ₗ[k] U) (E : W →ₗ[k] V)
    (f : X →ₗ[k] U) (g : Y →ₗ[k] V) (l : Z →ₗ[k] W)
    (hd : ∀ z, d (e z) = 0) (hD : ∀ w, D (E w) = 0)
    (hg : ∀ y, D (g y) = f (d y)) (hl : ∀ z, E (l z) = g (e z))
    (h₀ : range f ≤ range D) (h₁ : ∀ y ∈ ker d, g y ∈ range E) (h₂ : ker e ≤ ker l) :
    ∃ (s : X →ₗ[k] V) (t : Y →ₗ[k] W),
      D ∘ₗ s = f ∧ s ∘ₗ d + E ∘ₗ t = g ∧ t ∘ₗ e = l := by
  obtain ⟨s, hs, _⟩ := exists_lift_of_range_le f D h₀
  obtain ⟨a, ha⟩ := exists_comp_eq_of_ker_le e l h₂
  let b := g - s ∘ₗ d - E ∘ₗ a
  have hb : ∀ z, b (e z) = 0 := by
    intro z
    have h : a (e z) = l z := LinearMap.congr_fun ha z
    change g (e z) - s (d (e z)) - E (a (e z)) = 0
    rw [h, hd, map_zero, sub_zero, hl, sub_self]
  have hker : range (b ∘ₗ (ker d).subtype) ≤ range E := by
    rintro _ ⟨y, rfl⟩
    change g y.val - s (d y.val) - E (a y.val) ∈ range E
    rw [mem_ker.mp y.property, map_zero, sub_zero]
    exact Submodule.sub_mem _ (h₁ y.val y.property) (mem_range_self _ _)
  obtain ⟨r, hr, hkr⟩ := exists_lift_of_range_le _ _ hker
  obtain ⟨v, hv⟩ := LinearMap.exists_extend r
  have he : ker d ≤ ker (b - E ∘ₗ v) := by
    intro y hy
    let x : ker d := ⟨y, hy⟩
    have hh : v y = r x := LinearMap.congr_fun hv x
    change b y - E (v y) = 0
    rw [hh]
    exact sub_eq_zero.mpr (LinearMap.congr_fun hr x).symm
  obtain ⟨c, hc⟩ := exists_comp_eq_of_ker_le d _ he
  have hc' (y : Y) : c (d y) = b y - E (v y) := LinearMap.congr_fun hc y
  have hD' (y : Y) : D (c (d y)) = 0 := by
    rw [hc', map_sub, hD, sub_zero]
    change D (g y - s (d y) - E (a y)) = 0
    rw [map_sub, map_sub, hD, hg, show D (s (d y)) = f (d y) from LinearMap.congr_fun hs (d y),
      sub_self, sub_zero]
  obtain ⟨u, hu⟩ := exists_comp_eq_of_ker_le d d.rangeRestrict (by
    intro y hy
    exact mem_ker.mpr (Subtype.ext (mem_ker.mp hy)))
  let j := c ∘ₗ (range d).subtype ∘ₗ u
  refine ⟨s + j, a + v, ?_, ?_, ?_⟩
  · refine LinearMap.ext fun x => ?_
    change D (s x + c (u x).val) = f x
    obtain ⟨y, hy⟩ := (u x).property
    rw [map_add, ← hy, hD', add_zero]
    exact LinearMap.congr_fun hs x
  · refine LinearMap.ext fun y => ?_
    change s (d y) + c (u (d y)).val + E (a y + v y) = g y
    rw [show (u (d y)).val = d y from congrArg Subtype.val (LinearMap.congr_fun hu y),
      hc', map_add]
    change s (d y) + (g y - s (d y) - E (a y) - E (v y)) + (E (a y) + E (v y)) = g y
    abel
  · refine LinearMap.ext fun z => ?_
    let x : ker d := ⟨e z, mem_ker.mpr (hd z)⟩
    have h : v (e z) = r x := LinearMap.congr_fun hv x
    have hz : r x = 0 := mem_ker.mp (hkr (mem_ker.mpr (hb z)))
    change a (e z) + v (e z) = l z
    rw [h, hz, add_zero]
    exact LinearMap.congr_fun ha z

end B0188
