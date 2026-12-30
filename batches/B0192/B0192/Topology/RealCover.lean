module

public import B0192.Topology.OrderedFiber
public import B0192.Topology.Covering
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Order.IntermediateValue

public section

namespace B0192

open Set unitInterval

universe v

variable {B : Type v} [TopologicalSpace B] {q : ℝ → B}

theorem strictMono_monodromy_real (hq : IsCoveringMap q) {x : B}
    (γ : Path.Homotopic.Quotient x x) : StrictMono (hq.monodromy γ) := by
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
  let l (a : q ⁻¹' {x}) := hq.liftPath p a.val (p.source.trans a.2.symm)
  have he (a) : l a 0 = a.val := hq.liftPath_zero ..
  intro a b hab
  change l a 1 < l b 1
  by_contra! h
  have hm : (0 : ℝ) ∈ Icc (l a 0 - l b 0) (l a 1 - l b 1) := by
    rw [he, he]
    exact ⟨sub_nonpos.mpr hab.le, sub_nonneg.mpr h⟩
  obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 ((l a).continuous.sub (l b).continuous) hm
  have hh : q ∘ l a = q ∘ l b := (hq.liftPath_lifts ..).trans (hq.liftPath_lifts ..).symm
  have hz := congrFun (hq.eq_of_comp_eq (l a).continuous (l b).continuous hh t
    (sub_eq_zero.mp ht)) 0
  rw [he, he] at hz
  exact hab.ne (Subtype.ext hz)

theorem exists_injective_character_of_real_cover [T1Space B] (hq : IsCoveringMap q) (t : ℝ) :
    ∃ χ : FundamentalGroup B (q t) →* Multiplicative ℤ, Function.Injective χ := by
  let S := q ⁻¹' {q t}
  let x : S := ⟨t, rfl⟩
  have hc : IsClosed S := isClosed_singleton.preimage hq.continuous
  let _ : DiscreteTopology S := (hq (q t)).discreteTopology_fiber
  have hf (a b : S) : (Ico a b).Finite := by
    have hh : IsCompact ((Subtype.val : S → ℝ) ⁻¹' Icc a.val b.val) :=
      hc.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc
    exact hh.finite_of_discrete.subset (fun _ h => ⟨h.1, h.2.le⟩)
  let _ := hq.fundamentalGroupMulAction (q t)
  refine exists_character_of_ordered_action hf x (fun g => strictMono_monodromy_real hq g.asHom)
    (fun g h => ?_)
  let H := MulAction.stabilizer (FundamentalGroup B (q t)) x
  obtain ⟨e⟩ := covering_group_equiv hq t
  let _ : Subsingleton H := e.surjective.subsingleton
  exact congrArg H.subtype (Subsingleton.elim (⟨g, h⟩ : H) 1)

end B0192
