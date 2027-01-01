module

public import B0198.RamifiedCharacters.Arithmetic.TameQuotient
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.LocallyConstant.Basic

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField
open scoped Pointwise

theorem unramified_cyclic_character : Statements.UnramifiedCyclicCharacter := by
  classical
  intro F L _ _ _ _ _ p P odd prime lies D y hy n
  have : CompactSpace D := isCompact_iff_compactSpace.mp
    (decomposition_closed (F := F) P).isCompact
  let I := P.inertia D
  have : IsClosed (I : Set D) := inertia_closed P
  have : ZeroDimensionalSpace (D ⧸ I) := quotient_zero_dimensional I
  let π := QuotientGroup.mk' I
  have per : infiniteTwoPart (π y) := by
    apply quotient_period I y
    intro m
    obtain ⟨U, op, sub, test⟩ :=
      (frobenius_modulo_inertia F L p P odd prime lies y.val hy).2 m
    exact ⟨U.comap D.subtype, op.preimage continuous_subtype_val, fun _ h => sub h, test⟩
  obtain ⟨U, op, one, dv⟩ := per n
  obtain ⟨H, sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one op one
  let f := QuotientGroup.mk' H.toSubgroup
  let q := f.comp π
  have cq : Continuous q := (show Continuous f from continuous_quotient_mk').comp
    (show Continuous π from continuous_quotient_mk')
  have lq : IsLocallyConstant q := (IsLocallyConstant.of_discrete id).comp_continuous cq
  have div : 2 ^ n ∣ orderOf (q y) := by
    apply dv
    apply sub
    apply (QuotientGroup.eq_one_iff _).mp
    change f (π y ^ orderOf (q y)) = 1
    rw [map_pow]
    exact pow_orderOf_eq_one (q y)
  have kill (g : D) (hg : g.val ∈ P.inertia Gal(L/F)) : q g = 1 := by
    have e : π g = 1 := (QuotientGroup.eq_one_iff _).mpr hg
    rw [MonoidHom.comp_apply, e, map_one]
  have span (g : D) : ∃ k : ℕ, q g = q y ^ k := by
    obtain ⟨s, hs, t, ht, eq⟩ :=
      (decomposition_by_frobenius F L p P prime lies y.val hy g.val).mp g.property
    have e := procyclic_image D.subtype continuous_subtype_val y
    obtain ⟨b, hb, eb⟩ : t ∈ D.subtype '' (procyclicSubgroup y : Set D) := e.symm ▸ ht
    let a : D := ⟨s, Ideal.inertia_le_stabilizer _ hs⟩
    have ab : g = a * b := Subtype.ext (eq.trans (congrArg (s * ·) eb.symm))
    rw [ab, map_mul, kill a hs, one_mul]
    rw [procyclic_closure] at hb
    obtain ⟨_, he, k, rfl⟩ := mem_closure_iff.mp hb _ (lq {q b}) rfl
    exact ⟨k, (show q (y ^ k) = q b from he).symm.trans (map_pow q y k)⟩
  choose r hr using span
  let a (g : D) : ZMod (2 ^ n) := r g
  have value (g : D) (k : ℕ) (e : q g = q y ^ k) : a g = k := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    exact (pow_eq_pow_iff_modEq.mp ((hr g).symm.trans e)).of_dvd div
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp lq g] with h e
    exact value h (r g) (e.trans (hr g))
  · intro g h
    simpa only [Nat.cast_add] using value (g * h) (r g + r h)
      (by rw [map_mul, hr g, hr h, pow_add])
  · intro g hg
    simpa using value g 0 (by rw [pow_zero, kill g hg])
  · simpa using value y 1 (pow_one _).symm

end B0198.RamifiedCharacters
