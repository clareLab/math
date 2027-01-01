module

public import B0198.RamifiedCharacters.Algebra.AffineDifferenceSpan
import Mathlib.LinearAlgebra.Projection

public section

namespace B0198.RamifiedCharacters

theorem generating_span : Statements.GeneratingSpan := by
  intro K G I V _ _ _ _ _ ρ one mul split c hc gen w
  obtain ⟨b⟩ := ‹Nonempty I›
  let L := affineDifferenceSpan ρ c w
  obtain ⟨stable, _, _, val, _⟩ := affine_difference_span ρ one mul c hc w b
  obtain ⟨U, compl, keep⟩ := split L stable
  let p := U.projection L compl
  have fix (x : V) (hx : x ∈ U) : p x = x :=
    Submodule.projection_apply_of_mem_left compl hx
  have vanish (x : V) : p x = 0 ↔ x ∈ L := Submodule.projection_apply_eq_zero_iff compl
  have mem (x : V) : p x ∈ U := Submodule.projection_apply_mem compl x
  have idem (x : V) : p (p x) = p x := fix _ (mem x)
  have commute (g : G) (x : V) : p (ρ g x) = ρ g (p x) := by
    have m : x - p x ∈ L := (vanish _).mp (by rw [map_sub, idem, sub_self])
    have hv := (vanish _).mpr (stable g _ m)
    rwa [map_sub, map_sub, fix _ (keep g _ (mem x)), sub_eq_zero] at hv
  have killed : p = 0 := by
    refine gen p idem commute ⟨p (w b), ?_⟩
    intro g
    have h := (vanish _).mpr (val g)
    rwa [map_sub, map_sub, commute, sub_eq_zero] at h
  exact top_unique fun x _ => (vanish x).mp (by rw [killed]; rfl)

end B0198.RamifiedCharacters
