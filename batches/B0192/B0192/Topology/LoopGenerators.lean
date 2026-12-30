module

public import B0192.Topology.TwoComponents

public section

namespace B0192.FundamentalInclusion

open Set LoopCoordinates

universe u

variable {X : Type u} [TopologicalSpace X] {o b : X} {U V : Set X}
  {r s : ∀ a : X, Path o a}

theorem loop_generation (ho : o ∈ U) (hv : o ∈ V) (hu : IsOpen U) (hv' : IsOpen V)
    (hc : U ∪ V = univ) (hr : StaysIn r U) (hs : StaysIn s V) (he : r o = Path.refl o)
    (ha : (ambient hv).range ≤ (ambient ho).range)
    (L : Subgroup (FundamentalGroup X o)) (hl : (ambient ho).range ≤ L)
    (ht : ∀ a, comparison r s a ∈ L) (g : FundamentalGroup X o) : g ∈ L := by
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective g.asHom
  let a : Paths o := fun x => .mk (r x)
  let W (i : Bool) := if i then U else V
  have hw (i) : IsOpen (W i) := by
    cases i
    · exact hv'
    exact hu
  have hh (i : Bool) {x y : X} (q : Path x y) (hq : ∀ z, q z ∈ W i) :
      coord a (.mk q) ∈ L := by
    cases i
    · have hq' : ∀ z, q z ∈ V := hq
      have hy : coord (fun z => .mk (s z)) (.mk q) ∈ L :=
        hl (ha ⟨_, ambient_localCoord hv hs q hq'⟩)
      have hm := L.mul_mem (L.mul_mem (ht y) hy) (L.inv_mem (ht x))
      rw [← coord_comparison, mul_inv_cancel_right] at hm
      exact hm
    exact hl ⟨_, ambient_localCoord ho hr q hq⟩
  have hg := coord_mem_of_cover a L W hw hh p (by
    intro z
    have hz : p z ∈ U ∪ V := hc.symm ▸ mem_univ _
    rcases hz with h | h
    · exact mem_iUnion.mpr ⟨true, h⟩
    exact mem_iUnion.mpr ⟨false, h⟩)
  rw [coord_loop a (by simp [a, he]), hp] at hg
  exact hg

theorem two_component_induction (ho : o ∈ U) (hv : o ∈ V) (hu : IsOpen U) (hv' : IsOpen V)
    (hc : U ∪ V = univ) (hr : StaysIn r U) (hs : StaysIn s V) (he : r o = Path.refl o)
    (ha : (ambient hv).range ≤ (ambient ho).range)
    (ht : ∀ a, comparison r s a = comparison r s b ∨ comparison r s a = 1)
    (P : FundamentalGroup X o → Prop) (h1 : P 1)
    (hl : ∀ g (x : (ambient ho).range), P g → P (g * x.val))
    (hp : ∀ g, P g → P (g * comparison r s b))
    (hn : ∀ g, P g → P (g * (comparison r s b)⁻¹)) (g : FundamentalGroup X o) : P g := by
  let L : Subgroup (FundamentalGroup X o) :=
    { carrier := {x | ∀ z, P (z * x) ↔ P z}
      one_mem' := fun z => by rw [mul_one]
      mul_mem' := by
        intro x y hx hy z
        exact (mul_assoc z x y) ▸ ((hy (z * x)).trans (hx z))
      inv_mem' := by
        intro x hx z
        have h := hx (z * x⁻¹)
        rw [inv_mul_cancel_right] at h
        exact h.symm }
  have hL : (ambient ho).range ≤ L := by
    intro x hx z
    refine ⟨fun h => ?_, hl z ⟨x, hx⟩⟩
    simpa using hl (z * x) ⟨x⁻¹, (ambient ho).range.inv_mem hx⟩ h
  have ht' : comparison r s b ∈ L := by
    intro z
    refine ⟨fun h => ?_, hp z⟩
    simpa using hn _ h
  have hg := loop_generation ho hv hu hv' hc hr hs he ha L hL (by
    intro a
    rcases ht a with h | h
    · exact h.symm ▸ ht'
    exact h.symm ▸ L.one_mem) g
  have h := (show ∀ z, P (z * g) ↔ P z from hg) 1
  simpa only [one_mul] using h.mpr h1

end B0192.FundamentalInclusion
