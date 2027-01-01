module

public import B0198.Arithmetic.RayMean

@[expose] public section

namespace B0198.Arithmetic

open NumberField InfinitePlace mixedEmbedding Units.dirichletUnitTheorem Module
open scoped Classical

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

noncomputable def placeCounts (K : Type*) [Field K] [NumberField K] : ℕ × ℕ × ℕ :=
  (nrRealPlaces K, nrComplexPlaces K, mult (w₀ : InfinitePlace K))

structure PlaceEquiv (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] where
  equiv : InfinitePlace L ≃ InfinitePlace K
  real : ∀ w, w.IsReal ↔ (equiv w).IsReal
  base : equiv w₀ = w₀

theorem placeEquiv_exists (h : placeCounts K = placeCounts L) :
    Nonempty (PlaceEquiv K L) := by
  simp only [placeCounts, Prod.mk.injEq] at h
  obtain ⟨hr, hc, hb⟩ := h
  let r : {w : InfinitePlace L // IsReal w} ≃ {w : InfinitePlace K // IsReal w} :=
    Fintype.equivOfCardEq hr.symm
  let c : {w : InfinitePlace L // ¬ IsReal w} ≃ {w : InfinitePlace K // ¬ IsReal w} :=
    Fintype.equivOfCardEq (by simp only [not_isReal_iff_isComplex]; exact hc.symm)
  let e := (Equiv.sumCompl (IsReal (K := L))).symm.trans
    ((Equiv.sumCongr r c).trans (Equiv.sumCompl (IsReal (K := K))))
  have he (w) : w.IsReal ↔ (e w).IsReal := by
    by_cases hw : IsReal w
    · simp [e, Equiv.sumCompl_symm_apply_of_pos hw, hw, (r ⟨w, hw⟩).property]
    · simp [e, Equiv.sumCompl_symm_apply_of_neg hw, hw, (c ⟨w, hw⟩).property]
  have h₀ : (e w₀).IsReal ↔ (w₀ : InfinitePlace K).IsReal := by
    rw [← he]
    unfold mult at hb
    split_ifs at hb <;> first | contradiction | omega | tauto
  refine ⟨e.trans (Equiv.swap (e w₀) w₀), fun w => ?_, Equiv.swap_apply_left _ _⟩
  change w.IsReal ↔ (Equiv.swap (e w₀) w₀ (e w)).IsReal
  rw [he]
  by_cases hw : e w = e w₀
  · rw [hw, Equiv.swap_apply_left]
    exact h₀
  by_cases hw' : e w = w₀
  · rw [hw', Equiv.swap_apply_right]
    exact h₀.symm
  rw [Equiv.swap_apply_of_ne_of_ne hw hw']

namespace PlaceEquiv

variable (e : PlaceEquiv K L)

noncomputable def realEquiv (e : PlaceEquiv K L) :
    {w : InfinitePlace L // IsReal w} ≃ {w : InfinitePlace K // IsReal w} :=
  e.equiv.subtypeEquiv e.real

noncomputable def complexEquiv (e : PlaceEquiv K L) :
    {w : InfinitePlace L // IsComplex w} ≃ {w : InfinitePlace K // IsComplex w} :=
  e.equiv.subtypeEquiv fun w => by rw [← not_isReal_iff_isComplex, e.real,
    not_isReal_iff_isComplex]

noncomputable def logEquiv (e : PlaceEquiv K L) :
    {w : InfinitePlace L // w ≠ w₀} ≃ {w : InfinitePlace K // w ≠ w₀} :=
  e.equiv.subtypeEquiv fun w => by rw [← e.base, ne_eq, ne_eq, e.equiv.injective.eq_iff]

theorem mult_eq (w : InfinitePlace L) : mult (e.equiv w) = mult w := by
  unfold mult
  simp only [e.real]

theorem degree_eq (e : PlaceEquiv K L) : finrank ℚ K = finrank ℚ L := by
  rw [← sum_mult_eq, ← sum_mult_eq, ← e.equiv.sum_comp]
  exact Finset.sum_congr rfl fun w _ => e.mult_eq w

end PlaceEquiv

end B0198.Arithmetic
