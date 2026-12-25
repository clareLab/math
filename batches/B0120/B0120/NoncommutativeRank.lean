module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import B0120.Statements.Main

@[expose] public section

namespace B0120

open Module

variable {K X Y ι : Type*} [Field K] [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

theorem ncRank_le (M : ι → X →ₗ[K] Y) (U : Submodule K X) :
    ncRank M ≤ finrank K X - finrank K U + finrank K ↥(⨆ i, U.map (M i)) :=
  ciInf_le (OrderBot.bddBelow _) U

theorem exists_ncRank_eq (M : ι → X →ₗ[K] Y) :
    ∃ U : Submodule K X, ncRank M = finrank K X - finrank K U + finrank K ↥(⨆ i, U.map (M i)) := by
  obtain ⟨U, hU⟩ := Nat.sInf_mem (Set.range_nonempty
    (fun U : Submodule K X => finrank K X - finrank K U + finrank K ↥(⨆ i, U.map (M i))))
  exact ⟨U, hU.symm⟩

theorem le_ncRank (M : ι → X →ₗ[K] Y) {n : ℕ}
    (h : ∀ U : Submodule K X, n ≤ finrank K X - finrank K U + finrank K ↥(⨆ i, U.map (M i))) :
    n ≤ ncRank M :=
  le_ciInf h

variable [FiniteDimensional K X]

theorem finrank_map_add_finrank_inf_ker (f : X →ₗ[K] Y) (P : Submodule K X) :
    finrank K ↥(P.map f) + finrank K ↥(P ⊓ LinearMap.ker f) = finrank K P := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict P)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  exact h

variable [FiniteDimensional K Y]

omit [FiniteDimensional K X] [FiniteDimensional K Y] in
theorem ncRank_le_finrank_iSup (M : ι → X →ₗ[K] Y) :
    ncRank M ≤ finrank K ↥(⨆ i, LinearMap.range (M i)) := by
  have h := ncRank_le M ⊤
  have e : (⨆ i, (⊤ : Submodule K X).map (M i)) = ⨆ i, LinearMap.range (M i) := by
    simp only [Submodule.map_top]
  rw [e, finrank_top, Nat.sub_self, zero_add] at h
  exact h

omit [FiniteDimensional K X] in
theorem finrank_range_restrict_add_mapQ_le (N : X →ₗ[K] Y) (U : Submodule K X)
    (W : Submodule K Y) (h : ∀ x ∈ U, N x ∈ W) :
    finrank K ↥(LinearMap.range (N.restrict h)) + finrank K ↥(LinearMap.range (U.mapQ W N h)) ≤
      finrank K ↥(LinearMap.range N) := by
  have e1 : (LinearMap.range (N.restrict h)).map W.subtype = U.map N := by
    rw [← LinearMap.range_comp]
    have : W.subtype ∘ₗ N.restrict h = N ∘ₗ U.subtype := by ext; rfl
    rw [this, LinearMap.range_comp, Submodule.range_subtype]
  have e2 : LinearMap.range (U.mapQ W N h) = (LinearMap.range N).map W.mkQ := by
    rw [← LinearMap.range_comp, ← Submodule.mapQ_mkQ U W N, LinearMap.range_comp,
      Submodule.range_mkQ, Submodule.map_top]
  have e3 := finrank_map_add_finrank_inf_ker W.mkQ (LinearMap.range N)
  rw [Submodule.ker_mkQ] at e3
  have e4 : U.map N ≤ LinearMap.range N ⊓ W :=
    le_inf (LinearMap.map_le_range) (Submodule.map_le_iff_le_comap.2 h)
  have e5 := Submodule.finrank_mono e4
  rw [← Submodule.finrank_map_subtype_eq W (LinearMap.range (N.restrict h)), e1, e2]
  omega

section Decomposition

variable [Fintype ι] (M : ι → X →ₗ[K] Y) (U : Submodule K X)

omit [FiniteDimensional K X] [FiniteDimensional K Y] [Fintype ι] in
theorem mem_iSup_map (i : ι) : ∀ x ∈ U, M i x ∈ ⨆ j, U.map (M j) := fun _ hx =>
  Submodule.mem_iSup_of_mem i (Submodule.mem_map_of_mem hx)

omit [FiniteDimensional K X] [FiniteDimensional K Y] in
theorem restrict_sum (c : ι → K) (h : ∀ x ∈ U, (∑ i, c i • M i) x ∈ ⨆ j, U.map (M j)) :
    (∑ i, c i • M i).restrict h = ∑ i, c i • (M i).restrict (mem_iSup_map M U i) := by
  ext x
  simp [LinearMap.restrict_apply]

omit [FiniteDimensional K X] [FiniteDimensional K Y] in
theorem mapQ_sum (c : ι → K) (h : ∀ x ∈ U, (∑ i, c i • M i) x ∈ ⨆ j, U.map (M j)) :
    U.mapQ (⨆ j, U.map (M j)) (∑ i, c i • M i) h =
      ∑ i, c i • U.mapQ (⨆ j, U.map (M j)) (M i) (mem_iSup_map M U i) := by
  refine Submodule.linearMap_qext _ ?_
  ext x
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
    Submodule.mapQ_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply]
  rw [← Submodule.mkQ_apply, map_sum]
  simp [Submodule.mkQ_apply]

omit [FiniteDimensional K X] in
theorem finrank_range_sum_le (c : ι → K) :
    finrank K ↥(LinearMap.range (∑ i, c i • (M i).restrict (mem_iSup_map M U i))) +
      finrank K ↥(LinearMap.range
        (∑ i, c i • U.mapQ (⨆ j, U.map (M j)) (M i) (mem_iSup_map M U i))) ≤
      finrank K ↥(LinearMap.range (∑ i, c i • M i)) := by
  have h : ∀ x ∈ U, (∑ i, c i • M i) x ∈ ⨆ j, U.map (M j) := fun x hx => by
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (mem_iSup_map M U i x hx)
  have := finrank_range_restrict_add_mapQ_le (∑ i, c i • M i) U _ h
  rwa [restrict_sum M U c h, mapQ_sum M U c h] at this

omit [FiniteDimensional K Y] in
theorem ncRank_restrict (hU : ncRank M =
    finrank K X - finrank K U + finrank K ↥(⨆ i, U.map (M i))) :
    ncRank (fun i => (M i).restrict (mem_iSup_map M U i)) = finrank K ↥(⨆ i, U.map (M i)) := by
  refine le_antisymm ?_ ?_
  · have h := ncRank_le (fun i => (M i).restrict (mem_iSup_map M U i)) ⊤
    simp only [finrank_top, Nat.sub_self, zero_add] at h
    exact h.trans (Submodule.finrank_le _)
  · refine le_ncRank _ fun U'' => ?_
    have h := ncRank_le M (U''.map U.subtype)
    have e : (⨆ i, U''.map ((M i).restrict (mem_iSup_map M U i))).map
        (⨆ j, U.map (M j)).subtype = ⨆ i, (U''.map U.subtype).map (M i) := by
      rw [Submodule.map_iSup]
      refine iSup_congr fun i => ?_
      rw [← Submodule.map_comp, ← Submodule.map_comp]
      rfl
    rw [← e, Submodule.finrank_map_subtype_eq, Submodule.finrank_map_subtype_eq] at h
    have h1 := Submodule.finrank_le U''
    have h2 := Submodule.finrank_le U
    omega

omit [Fintype ι] in
theorem ncRank_mapQ (hU : ncRank M =
    finrank K X - finrank K U + finrank K ↥(⨆ i, U.map (M i))) :
    ncRank (fun i => U.mapQ (⨆ j, U.map (M j)) (M i) (mem_iSup_map M U i)) =
      finrank K (X ⧸ U) := by
  refine le_antisymm ?_ ?_
  · have h := ncRank_le (fun i => U.mapQ (⨆ j, U.map (M j)) (M i) (mem_iSup_map M U i)) ⊥
    have e : (⨆ i, (⊥ : Submodule K (X ⧸ U)).map
        (U.mapQ (⨆ j, U.map (M j)) (M i) (mem_iSup_map M U i))) = ⊥ := by simp
    rw [e, finrank_bot, finrank_bot] at h
    simpa using h
  · refine le_ncRank _ fun U' => ?_
    have h := ncRank_le M (U'.comap U.mkQ)
    have hUU₃ : U ≤ U'.comap U.mkQ := fun x hx => by
      simp [(Submodule.Quotient.mk_eq_zero U).2 hx]
    have f1 := finrank_map_add_finrank_inf_ker U.mkQ (U'.comap U.mkQ)
    rw [Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective U), Submodule.ker_mkQ,
      inf_eq_right.2 hUU₃] at f1
    have hWZ : (⨆ j, U.map (M j)) ≤ ⨆ i, (U'.comap U.mkQ).map (M i) :=
      iSup_mono fun i => Submodule.map_mono hUU₃
    have f2 := finrank_map_add_finrank_inf_ker (⨆ j, U.map (M j)).mkQ
      (⨆ i, (U'.comap U.mkQ).map (M i))
    rw [Submodule.ker_mkQ, inf_eq_right.2 hWZ] at f2
    have e : (⨆ i, (U'.comap U.mkQ).map (M i)).map (⨆ j, U.map (M j)).mkQ =
        ⨆ i, U'.map (U.mapQ (⨆ j, U.map (M j)) (M i) (mem_iSup_map M U i)) := by
      rw [Submodule.map_iSup]
      refine iSup_congr fun i => ?_
      rw [← Submodule.map_comp, ← Submodule.mapQ_mkQ U _ (M i), Submodule.map_comp,
        Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective U)]
    rw [e] at f2
    have f3 := Submodule.finrank_quotient_add_finrank U
    have h1 := Submodule.finrank_le (U'.comap U.mkQ)
    have h2 := Submodule.finrank_le U'
    omega

end Decomposition

end B0120
