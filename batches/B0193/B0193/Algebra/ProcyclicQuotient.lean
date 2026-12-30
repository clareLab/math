module

public import B0193.Algebra.ProcyclicProjection
import Mathlib.NumberTheory.Padics.RingHoms

public section

open scoped commutatorElement

namespace B0193

theorem procyclic_quotient : Statements.ProcyclicQuotient := by
  intro p hp Y G ι _ _ _ _ _ _ _ _ _ _ _ _ e s g c y he hs hc hn hb hg J N
  obtain ⟨ht, f, hf, hsurj, heq⟩ := procyclic_projection e s g c y he hs hc hn hb hg
  refine ⟨ht, f, hf, hsurj, heq, le_antisymm ?_ ?_⟩
  · let D := N.topologicalClosure
    have hD : IsClosed (D : Set G) := Subgroup.isClosed_topologicalClosure _
    have hgen : Subgroup.closure (insert g (Set.range fun i => e (.ofAdd (y i)) * g)) ≤ D :=
      le_trans (show _ ≤ N from le_sup_right) (Subgroup.le_topologicalClosure _)
    have hgd : g ∈ D := hgen (Subgroup.subset_closure (Set.mem_insert _ _))
    have hsd (a : PadicInt p) : s a ∈ D := by
      refine PadicInt.denseRange_natCast.induction_on a (hD.preimage hs) ?_
      intro n
      rw [hn]
      exact D.pow_mem hgd n
    have hspan (x : Y) (hx : x ∈ Submodule.span (PadicInt p) (Set.range y)) :
        e (.ofAdd x) ∈ D := by
      induction hx using Submodule.span_induction with
      | zero => exact e.map_one.symm ▸ D.one_mem
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        have h : e (.ofAdd (y i)) * g ∈ D :=
          hgen (Subgroup.subset_closure (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
        simpa using D.mul_mem h (D.inv_mem hgd)
      | add x z _ _ hx hz =>
        rw [ofAdd_add, map_mul]
        exact D.mul_mem hx hz
      | smul a x _ hx =>
        refine PadicInt.denseRange_natCast.induction_on a ?_ ?_
        · exact hD.preimage
            (he.comp (continuous_ofAdd.comp (continuous_id.smul continuous_const)))
        · intro n
          rw [Nat.cast_smul_eq_nsmul, ofAdd_nsmul, map_pow]
          exact D.pow_mem hx n
    intro w hw
    obtain ⟨⟨x, a⟩, rfl⟩ := hb.surjective w
    change f (e (.ofAdd x) * s a) = 1 at hw
    rw [heq] at hw
    have hx : x ∈ J := (Submodule.Quotient.mk_eq_zero J).mp hw
    obtain ⟨_, ⟨u, rfl⟩, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
    apply D.mul_mem _ (hsd a)
    rw [ofAdd_add, map_mul]
    refine D.mul_mem ?_ (hspan v hv)
    have hcomm : commutator G ≤ D :=
      le_trans (show _ ≤ N from le_sup_left) (Subgroup.le_topologicalClosure _)
    have h : ⁅g, e (.ofAdd u)⁆ ∈ D := hcomm
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
    change e (.ofAdd (c u - u)) ∈ D
    rw [ofAdd_sub, map_div]
    simpa [commutatorElement_def, hg u, div_eq_mul_inv] using h
  · let : T2Space (Multiplicative (Y ⧸ J)) := ht
    refine Subgroup.topologicalClosure_minimal _ ?_ (isClosed_eq hf continuous_const)
    apply sup_le
    · rw [commutator_def]
      apply Subgroup.commutator_le.mpr
      intro x _ z _
      change f ⁅x, z⁆ = 1
      simp [commutatorElement_def, mul_assoc]
    · have h1 : s 1 = g := by simpa using hn 1
      rw [Subgroup.closure_le]
      rintro w (rfl | ⟨i, rfl⟩)
      · change f w = 1
        simpa [h1] using heq 0 1
      · change f (e (.ofAdd (y i)) * g) = 1
        rw [← h1, heq]
        exact (Submodule.Quotient.mk_eq_zero J).mpr
          (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self i)))

end B0193
