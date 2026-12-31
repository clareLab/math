module

public import B0198.Cohomology.Descent
import Mathlib.Topology.Algebra.ClopenNhdofOne

public section

namespace B0198.Cohomology

open Filter

variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [TotallyDisconnectedSpace G] [AddCommGroup A] [DistribMulAction G A]
  {c : G → G → A}

theorem right_period (H : Subgroup G) [CompactSpace H] (hc : IsTwoCocycle c) :
    ∃ U : Subgroup H, IsOpen (U : Set H) ∧
      ∀ (g : G) (h u : H), u ∈ U → c g (h * u : H) = c g h := by
  let d (p : (G × H) × H) := c p.1.1 (p.1.2 * p.2 : H) - c p.1.1 p.1.2
  have hd : IsLocallyConstant d := by
    unfold d
    apply IsLocallyConstant.sub
    · have h : Continuous (fun p : (G × H) × H => (p.1.1, ((p.1.2 * p.2 : H) : G))) := by
        fun_prop
      exact hc.1.comp_continuous h
    · exact hc.1.comp_continuous ((continuous_fst.comp continuous_fst).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))
  have ht : Set.univ ×ˢ ({1} : Set H) ⊆ {p | d p = 0} := by
    rintro ⟨p, u⟩ ⟨_, hu⟩
    change u = 1 at hu
    simp [d, hu]
  obtain ⟨_, V, _, ov, hu, hv, he⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton (hd.isOpen_fiber 0) ht
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ov
    (hv (Set.mem_singleton _))
  exact ⟨U.toSubgroup, U.isOpen, fun g h u e =>
    sub_eq_zero.mp (he (a := ((g, h), u)) ⟨hu trivial, hU e⟩)⟩

theorem inverse_odd {m n : ℕ} (hm : Odd m) (ha : ∀ a : A, (2 ^ n : ℕ) • a = 0)
    (a : A) : Nat.gcdA m (2 ^ n) • (m • a) = a := by
  have h := hm.coprime_two_right.pow_right n
  have e := congrArg (fun z : ℤ => z • a) (Nat.gcd_eq_gcd_ab m (2 ^ n))
  simp only [h.gcd_eq_one, Nat.cast_one, one_smul, add_smul, mul_comm (m : ℤ),
    mul_comm ((↑(2 ^ n : ℕ)) : ℤ), mul_smul, natCast_zsmul, ha, smul_zero, add_zero] at e
  exact e.symm

end B0198.Cohomology
