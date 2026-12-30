module

public import B0193.Statements.Main
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Separation.Connected

public section

namespace B0193

open Submodule

variable {R M : Type} [CommRing R] [TopologicalSpace R] [CompactSpace R]
  [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [CompactSpace M] [ContinuousSMul R M]

omit [CompactSpace M] in
theorem open_submodule (U : AddSubgroup M) (ho : IsOpen (U : Set M)) :
    ∃ W : Submodule R M, IsOpen (W : Set M) ∧ (W : Set M) ⊆ U := by
  let W : Submodule R M :=
    { carrier := {x | ∀ r : R, r • x ∈ U}
      zero_mem' := fun r => by simp
      add_mem' := fun hx hy r => by rw [smul_add]; exact U.add_mem (hx r) (hy r)
      smul_mem' := fun a _ hx r => by rw [smul_smul]; exact hx _ }
  refine ⟨W, ?_, fun x hx => by simpa using hx (1 : R)⟩
  have hs : (Set.univ : Set R) ×ˢ ({0} : Set M) ⊆
      (fun z : R × M => z.1 • z.2) ⁻¹' (U : Set M) := by
    rintro ⟨r, x⟩ ⟨_, hx⟩
    obtain rfl : x = 0 := hx
    simp
  obtain ⟨A, B, _, hb, ha, hz, h⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton
      (ho.preimage continuous_smul) hs
  apply W.toAddSubgroup.isOpen_of_mem_nhds (g := 0)
  exact Filter.mem_of_superset (hb.mem_nhds (hz (Set.mem_singleton _))) fun x hx r =>
    h (a := (r, x)) ⟨ha (Set.mem_univ _), hx⟩

omit [TopologicalSpace R] [CompactSpace R] [ContinuousSMul R M] in
theorem eq_top_of_open (W : Submodule R M) (ho : IsOpen (W : Set M))
    (h : W ⊔ Ring.jacobson R • (⊤ : Submodule R M) = ⊤) : W = ⊤ := by
  have : Finite (M ⧸ W) := AddSubgroup.quotient_finite_of_isOpen W.toAddSubgroup ho
  have : Module.Finite R (M ⧸ W) := Module.Finite.of_finite
  have hm := congrArg (Submodule.map W.mkQ) h
  have hw : W.map W.mkQ = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨x, hx, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero W).mpr hx
  rw [Submodule.map_sup, map_smul'', Submodule.map_top, W.range_mkQ, hw, bot_sup_eq] at hm
  have hz := eq_bot_of_le_smul_of_le_jacobson (Ring.jacobson R)
    (⊤ : Submodule R (M ⧸ W)) Module.Finite.fg_top hm.ge le_rfl
  refine eq_top_iff.mpr fun x _ => ?_
  exact (Submodule.Quotient.mk_eq_zero W).mp
    (show W.mkQ x ∈ (⊥ : Submodule R (M ⧸ W)) from hz.le mem_top)

theorem compact_generation : Statements.CompactGeneration := by
  intro R M _ _ _ _ _ _ _ _ _ _ _ _ s hs
  let N := span R (s : Set M)
  have hc : IsClosed (N : Set M) := (isCompact_of_fg (N := N) ⟨s, rfl⟩).isClosed
  let H : ClosedAddSubgroup M := ⟨N.toAddSubgroup, hc⟩
  change N = ⊤
  refine eq_top_iff.mpr fun x _ => ?_
  change x ∈ H.toAddSubgroup
  rw [ProfiniteGrp.closedAddSubgroup_eq_sInf_open H]
  apply AddSubgroup.mem_sInf.mpr
  intro U hU
  obtain ⟨W, hw, hle⟩ := open_submodule (R := R) U hU.1
  have hw' : IsOpen ((N ⊔ W : Submodule R M) : Set M) :=
    AddSubgroup.isOpen_mono (H₁ := W.toAddSubgroup)
      (H₂ := (N ⊔ W).toAddSubgroup) (show W ≤ N ⊔ W from le_sup_right) hw
  have ht := eq_top_of_open (N ⊔ W) hw' (top_unique <|
    hs.ge.trans (sup_le_sup_right (show N ≤ N ⊔ W from le_sup_left) _))
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp
    (show x ∈ N ⊔ W by rw [ht]; exact mem_top)
  exact U.add_mem (hU.2 ha) (hle hb)

end B0193
