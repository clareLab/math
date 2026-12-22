module

public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace B0050

open Module Finset

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V] {ι : Type*}

def IndependentModulo (S : Submodule F V) (W : ι → Submodule F V) (J : Finset ι) : Prop :=
  ∀ w : ι → V, (∀ k ∈ J, w k ∈ W k) → ∑ k ∈ J, w k ∈ S → ∀ k ∈ J, w k = 0

theorem IndependentModulo.mono {S S' : Submodule F V} {W : ι → Submodule F V} {J J' : Finset ι}
    (h : IndependentModulo S W J) (hJ : J' ⊆ J) (hS : S' ≤ S) : IndependentModulo S' W J' := by
  classical
  intro w hw hs k hk
  have h' := h (fun k => if k ∈ J' then w k else 0) (fun j hj => by
      by_cases hj' : j ∈ J'
      · simpa [hj'] using hw j hj'
      · simp [hj'])
    (by
      rw [sum_ite_mem, inter_eq_right.mpr hJ]
      exact hS hs) k (hJ hk)
  simpa [hk] using h'

theorem IndependentModulo.congr {S : Submodule F V} {W W' : ι → Submodule F V} {J : Finset ι}
    (h : IndependentModulo S W J) (hW : ∀ k ∈ J, W' k = W k) : IndependentModulo S W' J :=
  fun w hw hs => h w (fun k hk => hW k hk ▸ hw k hk) hs

theorem IndependentModulo.insert_of_disjoint [DecidableEq ι] {S : Submodule F V}
    {W : ι → Submodule F V} {J : Finset ι} {k : ι} (hk : k ∉ J) (h : IndependentModulo S W J)
    (hd : Disjoint (S ⊔ ⨆ j ∈ J, W j) (W k)) : IndependentModulo S W (insert k J) := by
  intro w hw hs j hj
  rw [sum_insert hk] at hs
  have hwk : w k = 0 := by
    have hmem : w k ∈ S ⊔ ⨆ j ∈ J, W j := by
      rw [show w k = (w k + ∑ j ∈ J, w j) - ∑ j ∈ J, w j by abel]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left hs)
        (Submodule.mem_sup_right (Submodule.sum_mem_biSup fun j hj => hw j (mem_insert_of_mem hj)))
    exact (Submodule.disjoint_def.mp hd) _ hmem (hw k (mem_insert_self k J))
  rw [hwk, zero_add] at hs
  rcases mem_insert.mp hj with rfl | hj
  · exact hwk
  · exact h w (fun j hj => hw j (mem_insert_of_mem hj)) hs j hj

theorem IndependentModulo.disjoint_of_insert [DecidableEq ι] {S : Submodule F V}
    {W : ι → Submodule F V} {J : Finset ι} {k : ι} (hk : k ∉ J)
    (h : IndependentModulo S W (insert k J)) : Disjoint (S ⊔ ⨆ j ∈ J, W j) (W k) := by
  rw [Submodule.disjoint_def]
  intro x hx hxk
  obtain ⟨s, hs, y, hy, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum W y).mp hy
  let w : ι → V := Function.update (fun i => (μ i : V)) k (-(s + y))
  have hwJ : ∀ j ∈ J, w j = μ j := fun j hj => by
    simp only [w]
    rw [Function.update_of_ne (fun h : j = k => hk (h ▸ hj))]
  have h0 := h w (fun j hj => by
      rcases mem_insert.mp hj with rfl | hj
      · simp only [w, Function.update_self]
        exact Submodule.neg_mem _ hxk
      · rw [hwJ j hj]
        exact (μ j).2)
    (by
      rw [sum_insert hk, sum_congr rfl hwJ, hμ]
      simp only [w, Function.update_self]
      rw [show -(s + y) + y = -s by abel]
      exact Submodule.neg_mem _ hs) k (mem_insert_self k J)
  simp only [w, Function.update_self, neg_eq_zero] at h0
  exact h0

theorem IndependentModulo.finrank_eq [FiniteDimensional F V] {S : Submodule F V}
    {W : ι → Submodule F V} {J : Finset ι} (h : IndependentModulo S W J) :
    finrank F ↥(S ⊔ ⨆ j ∈ J, W j) = finrank F S + ∑ j ∈ J, finrank F (W j) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    rw [show (⨆ j ∈ (∅ : Finset ι), W j) = ⊥ from
      bot_unique (iSup₂_le fun j hj => absurd hj (Finset.notMem_empty j)), sup_bot_eq]
    simp
  | insert k J hk ih =>
    have hJ := h.mono (subset_insert k J) le_rfl
    have hd := h.disjoint_of_insert hk
    rw [Finset.iSup_insert, sum_insert hk,
      show S ⊔ (W k ⊔ ⨆ j ∈ J, W j) = (S ⊔ ⨆ j ∈ J, W j) ⊔ W k by
        rw [sup_comm (W k), ← sup_assoc]]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (S ⊔ ⨆ j ∈ J, W j) (W k)
    rw [disjoint_iff.mp hd, finrank_bot, add_zero, ih hJ] at hsup
    rw [hsup]
    ring

theorem exists_maximal_independentModulo [DecidableEq ι] (S : Submodule F V)
    (W : ι → Submodule F V) (C : Finset ι) :
    ∃ J ⊆ C, IndependentModulo S W J ∧
      ∀ k ∈ C, k ∉ J → ¬Disjoint (S ⊔ ⨆ j ∈ J, W j) (W k) := by
  classical
  obtain ⟨J, hJ, hmax⟩ := exists_max_image (C.powerset.filter (IndependentModulo S W)) card
    ⟨∅, mem_filter.mpr ⟨empty_mem_powerset C, fun _ _ _ k hk => absurd hk (notMem_empty k)⟩⟩
  rw [mem_filter, mem_powerset] at hJ
  refine ⟨J, hJ.1, hJ.2, fun k hk hkJ hd => ?_⟩
  have := hmax (insert k J) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hk hJ.1),
    hJ.2.insert_of_disjoint hkJ hd⟩)
  rw [card_insert_of_notMem hkJ] at this
  omega

theorem invariant_sup_biSup {A : Module.End F V} (S : Submodule F V) (hS : ∀ x ∈ S, A x ∈ S)
    (W : ι → Submodule F V) (hW : ∀ i, ∀ x ∈ W i, A x ∈ W i) (J : Finset ι) :
    ∀ x ∈ S ⊔ ⨆ j ∈ J, W j, A x ∈ S ⊔ ⨆ j ∈ J, W j := by
  intro x hx
  obtain ⟨s, hs, y, hy, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨μ, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum W y).mp hy
  rw [map_add, map_sum]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (hS s hs))
    (Submodule.mem_sup_right (Submodule.sum_mem_biSup fun j _ => hW j _ (μ j).2))

end B0050
