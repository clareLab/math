module

public import B0198.RamifiedCharacters.Arithmetic.FixedSquareRoots
public import B0198.RamifiedCharacters.Arithmetic.SubgroupQuadraticCharacter
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type

public section

namespace B0198.RamifiedCharacters

theorem odd_inertia_quotients : Statements.OddInertiaQuotients := by
  classical
  intro F L _ _ _ _ _ p P odd prime lies u hu H sub roots Q _ _ π cp sp
  by_contra hn
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 2 (Nat.not_odd_iff_even.mp hn).two_dvd
  have nx : x ≠ 1 := by
    intro e
    simp [e] at hx
  have xx : x * x = 1 := by rw [← sq, ← hx, pow_orderOf_eq_one]
  let D : Subgroup Q :=
    { carrier := {a | a = 1 ∨ a = x}
      one_mem' := Or.inl rfl
      mul_mem' := by
        rintro a b (rfl | rfl) (rfl | rfl) <;> simp [xx]
      inv_mem' := by
        rintro a (rfl | rfl)
        · exact Or.inl (inv_one)
        · exact Or.inr (inv_eq_of_mul_eq_one_right xx) }
  let J := (D.comap π).map H.subtype
  have le : J ≤ H := by
    rintro _ ⟨a, _, rfl⟩
    exact a.property
  let i := Subgroup.inclusion le
  let f := π.comp i
  have mem (a : J) : f a = 1 ∨ f a = x := by
    obtain ⟨b, hb, eq⟩ := a.property
    have e : i a = b := Subtype.ext eq.symm
    rw [MonoidHom.comp_apply, e]
    exact hb
  let : TopologicalSpace Binary := ⊥
  have : DiscreteTopology Binary := ⟨rfl⟩
  let c (a : J) : Binary := if f a = 1 then 0 else 1
  have ci : Continuous i := continuous_subtype_val.subtype_mk fun a => le a.property
  have cc : Continuous c :=
    ((cp.comp_continuous ci).comp (fun q => if q = 1 then (0 : Binary) else 1)).continuous
  have add (a b : J) : c (a * b) = c a + c b := by
    unfold c
    rw [map_mul]
    rcases mem a with ha | ha <;> rcases mem b with hb | hb <;>
      simp [ha, hb, nx, xx]; decide
  let χ : binaryCharacters (∅ : Set J) := ⟨c, cc, add, by simp⟩
  obtain ⟨z, _, spec⟩ := subgroup_quadratic_character F L J χ
  obtain ⟨a, ha⟩ := sp x
  let b : J := ⟨a.val, a, show π a ∈ D from Or.inr ha, rfl⟩
  have zero : c b = 0 := (spec b).2.mp (fixed_square_roots F L p P odd prime lies u hu
    a.val (sub a.property) (roots a.val a.property) z (spec b).1)
  have fb : f b = x := ha
  simp [c, fb, nx] at zero

end B0198.RamifiedCharacters
