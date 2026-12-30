module

public import B0193.Arithmetic.OrdinaryClassGroup
public import B0193.Arithmetic.InertiaAbelianization
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.GroupTheory.Abelianization.Defs

public section

namespace B0193

theorem lattice_inertia : Statements.LatticeInertia := by
  intro p d hp K Ω _ _ _ _ _ π cπ sπ hd
  let G := Ω ≃ₐ[K] Ω
  let S := ordinaryRelations K Ω
  let N := abelianProPKernel p S
  let D := Multiplicative (Fin d → PadicInt p)
  let : T2Space D := inferInstanceAs (T2Space (Fin d → PadicInt p))
  by_contra! h
  have hs : S ⊆ π.ker := by
    rintro g (hg | hg)
    · exact h g hg
    · exact (real_splitting K Ω g hg).2 _ π
  have hn : N ≤ π.ker := by
    let L : ClosedSubgroup G :=
      ⟨π.ker, (isClosed_singleton (x := (1 : D))).preimage cπ⟩
    change N ≤ L.toSubgroup
    rw [ProfiniteGrp.closedSubgroup_eq_sInf_open L]
    intro x hx
    rw [Subgroup.mem_sInf]
    rintro V ⟨ho, hl⟩
    have hc := (Group.Abelianization.commutator_le_ker π).trans hl
    have hk : abelianProPKernel p (π.ker.subtype ⁻¹' S) ≤ V.comap π.ker.subtype :=
      fun g _ => hl g.property
    have he := abelian_exponent p d G π cπ sπ (π.ker.subtype ⁻¹' S) V ho hc hk
    exact Subgroup.mem_iInf.mp hx ⟨V, ho, hc, fun _ hw => hl (hs hw), he⟩
  obtain ⟨e⟩ := ordinary_class_group p K Ω
  let : Finite (G ⧸ N) := Finite.of_injective e e.injective
  let k := Nat.card (G ⧸ N)
  obtain ⟨g, hg⟩ := sπ (.ofAdd (fun _ => 1))
  have hz : g ^ k ∈ N := by
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' N (g ^ k) = 1
    rw [map_pow]
    exact pow_card_eq_one'
  have he := MonoidHom.mem_ker.mp (hn hz)
  rw [map_pow, hg, ← ofAdd_nsmul] at he
  have he' : (k : PadicInt p) = 0 := by
    have he'' := congrFun (congrArg Multiplicative.toAdd he) ⟨0, hd⟩
    simpa [Pi.smul_apply, nsmul_eq_mul] using he''
  exact (Nat.cast_ne_zero.mpr (show k ≠ 0 from Nat.card_pos.ne')) he'

end B0193
