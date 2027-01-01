module

public import B0198.RamifiedCharacters.Defs
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Data.Nat.Factorization.Basic

public section

namespace B0198.RamifiedCharacters

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]

theorem procyclic_closure (x : E) :
    (procyclicSubgroup x : Set E) = closure (Set.range (fun n : ℕ => x ^ n)) := by
  rw [procyclicSubgroup, Subgroup.topologicalClosure_coe, Subgroup.coe_zpowers,
    closure_range_zpow_eq_pow]

theorem procyclic_lifting : Statements.ProcyclicLifting := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ _ π cont ker x hx
  have trivial (z : E) (hz : z ∈ (procyclicSubgroup x : Set E)) (h : π z = 1) : z = 1 := by
    by_contra ne
    obtain ⟨H, sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (isClosed_singleton (X := E) (x := z)).isOpen_compl
      (show (1 : E) ∈ ({z} : Set E)ᶜ from Ne.symm ne)
    let f := QuotientGroup.mk' H.toSubgroup
    have cf : Continuous f := continuous_quotient_mk'
    obtain ⟨r, m, odd, eq⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos (f x)).ne'
    obtain ⟨U, op, one, dv⟩ := hx r
    have op' : IsOpen (f ⁻¹' {f z}) := (isOpen_discrete _).preimage cf
    rw [procyclic_closure] at hz
    obtain ⟨_, ⟨hu, hf⟩, k, rfl⟩ := mem_closure_iff.mp hz _
      ((op.preimage cont).inter op') ⟨by simpa only [Set.mem_preimage, h] using one, rfl⟩
    change f (x ^ k) = f z at hf
    rw [map_pow] at hf
    change π (x ^ k) ∈ U at hu
    rw [map_pow] at hu
    have hm : f z ^ m = 1 := by
      rw [← hf, ← pow_mul]
      apply orderOf_dvd_iff_pow_eq_one.mp
      rw [eq]
      exact mul_dvd_mul_right (dv k hu) m
    obtain ⟨a, rfl⟩ := odd
    rw [pow_succ, pow_mul, ← map_pow, ker z h, map_one, one_pow, one_mul] at hm
    exact sub (QuotientGroup.eq_one_iff _ |>.mp hm) rfl
  intro a ha b hb eq
  exact div_eq_one.mp (trivial (a / b) ((procyclicSubgroup x).div_mem ha hb)
    (by rw [map_div, eq, div_self']))

end B0198.RamifiedCharacters
