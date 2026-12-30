module

public import B0191.Hyperlinear.FixedVectors
public import B0191.Hyperlinear.Normalizers
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.GroupTheory.Coset.Defs

@[expose] public section

namespace B0191

open Filter Topology SoficGroups Statements
open scoped InnerProductSpace

variable {G : Type} [Group G]

theorem closure_kazhdanPair (Q : KazhdanPair.{0,0} G) :
    Subgroup.closure (Q.generators : Set G) = ⊤ := by
  classical
  let L := Subgroup.closure (Q.generators : Set G)
  let v (g : G) : lp (fun _ : G ⧸ L => ℂ) 2 := lp.single 2 (g : G ⧸ L) 1
  have hi : HasInvariantGram (fun _ => v) := by
    intro a g h
    have he : ((a * g : G) : G ⧸ L) = ↑(a * h) ↔ (g : G ⧸ L) = ↑h := by
      rw [QuotientGroup.eq, QuotientGroup.eq, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    have hh : ⟪v (a * g), v (a * h)⟫_ℂ = ⟪v g, v h⟫_ℂ := by
      simp only [v, lp.inner_single_left, lp.single_apply, Pi.single_apply, he]
    simp only [hh, sub_self]
    exact tendsto_const_nhds
  obtain ⟨E, _, _, _, π, x, hx⟩ := exists_average_limit (fun _ => v) (fun g => ‖v g‖)
    (fun _ _ => le_rfl) hi
  let S := insert (1 : G) Q.generators
  have hd (g : G) : ‖π g x - π 1 x‖ = ‖v g - v 1‖ :=
    tendsto_nhds_unique (hx S 0 0 g 1) tendsto_const_nhds
  obtain ⟨s, hs, hb⟩ := kazhdan_average_distance π S Q (Finset.mem_insert_self _ _)
    (Finset.subset_insert _ _) x
  have hm : s ∈ L := by
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact L.one_mem
    · exact Subgroup.subset_closure hs
  have he : ((1 : G) : G ⧸ L) = ↑s := QuotientGroup.eq.mpr (by simpa using hm)
  have hz : π s x = x := by
    have hv : v 1 = v s := congrArg (fun i : G ⧸ L => lp.single
      (E := fun _ => ℂ) 2 i 1) he
    have ht := hd s
    rw [hv, sub_self, norm_zero, norm_eq_zero, sub_eq_zero, map_one] at ht
    exact ht
  apply top_unique
  intro g _
  have hh : Q.kazhdanConstant * ‖π g x - π 1 x‖ ≤ 0 := by
    simpa only [Function.iterate_zero_apply, hz, sub_self, norm_zero, mul_zero] using hb 0 0 g 1
  rw [hd] at hh
  have hv : v g = v 1 := sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hh Q.positive) (norm_nonneg _)))
  have he' : ((1 : G) : G ⧸ L) = ↑g := by
    by_contra hn
    have hc := congrArg (fun f : lp (fun _ : G ⧸ L => ℂ) 2 => f (↑(1 : G))) hv
    simp [v, hn] at hc
  simpa using QuotientGroup.eq.mp he'

theorem fg_of_hasPropertyT (h : B0062.Statements.HasPropertyT G) : Group.FG G := by
  obtain ⟨Q⟩ := B0062.kazhdanPair_of_hasPropertyT h
  exact Group.fg_iff.mpr ⟨_, closure_kazhdanPair Q, Finset.finite_toSet _⟩

theorem exists_finset_generating_of_closure [Group.FG G] {A : Set G}
    (hA : Subgroup.closure A = ⊤) :
    ∃ S : Finset G, (↑S : Set G) ⊆ A ∧ Subgroup.closure (S : Set G) = ⊤ := by
  classical
  have hf (g : G) : ∃ S : Finset G, (↑S : Set G) ⊆ A ∧ g ∈ Subgroup.closure (S : Set G) := by
    have hg : g ∈ Subgroup.closure A := by rw [hA]; exact Subgroup.mem_top _
    induction hg using Subgroup.closure_induction with
    | mem g h =>
      exact ⟨{g}, by simpa, Subgroup.subset_closure (by simp)⟩
    | one => exact ⟨∅, by simp, Subgroup.one_mem _⟩
    | inv g _ ih =>
      obtain ⟨S, h, h'⟩ := ih
      exact ⟨S, h, Subgroup.inv_mem _ h'⟩
    | mul g k _ _ ih ik =>
      obtain ⟨S, h, h'⟩ := ih
      obtain ⟨T, t, t'⟩ := ik
      refine ⟨S ∪ T, by rw [Finset.coe_union]; exact Set.union_subset h t, ?_⟩
      rw [Finset.coe_union]
      exact Subgroup.mul_mem _ (Subgroup.closure_mono Set.subset_union_left h')
        (Subgroup.closure_mono Set.subset_union_right t')
  choose S hs hm using hf
  obtain ⟨_, F, _, hF⟩ := Group.fg_iff'.mp (inferInstance : Group.FG G)
  refine ⟨F.biUnion S, ?_, top_unique ?_⟩
  · intro g hg
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hg
    exact hs a ha
  rw [← hF, Subgroup.closure_le]
  intro g hg
  exact Subgroup.closure_mono (fun _ hx => Finset.mem_biUnion.mpr ⟨g, hg, hx⟩) (hm g)

theorem exists_infranormal_generators {H : Subgroup G}
    (h : B0062.Statements.HasPropertyT G) (hH : IsInfranormal H) :
    ∃ S : Finset G, (∀ t ∈ S, ∀ a ∈ H, t * a * t⁻¹ ∈ H) ∧
      Subgroup.closure (S : Set G) = ⊤ := by
  let := fg_of_hasPropertyT h
  obtain ⟨S, hs, ht⟩ := exists_finset_generating_of_closure hH
  exact ⟨S, fun _ ht => hs ht, ht⟩

end B0191
