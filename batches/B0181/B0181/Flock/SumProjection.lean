module

public import B0181.Flock.SumStep
public import B0181.Flock.GateEquations

@[expose] public section

open B0178

namespace B0181

variable {α β K : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  [Field K] {M : Matroid α} {N : Matroid β} {p : ℕ}

theorem mem_flockCharacteristicSet_of_mapEquiv (e : α ≃ β)
    (h : p ∈ flockCharacteristicSet (M.mapEquiv e)) : p ∈ flockCharacteristicSet M := by
  have : Fact p.Prime := ⟨h.1⟩
  obtain ⟨L, _, _, _, σ, r, V, hV, hσ, hM⟩ := exists_finite_isFlock_of_mapEquiv e h
  obtain ⟨ν, c, hν, hc, h⟩ := (exists_isFlock_iff_matrixCriterion M σ).mp ⟨r, V, hV, hσ, hM⟩
  exact mem_flockCharacteristicSet_of_finite_matrixCriterion hν hc h

theorem flockCharacteristicSet_mapEquiv (M : Matroid α) (e : α ≃ β) :
    flockCharacteristicSet (M.mapEquiv e) = flockCharacteristicSet M := by
  apply Set.Subset.antisymm (fun _ => mem_flockCharacteristicSet_of_mapEquiv e)
  intro p h
  apply mem_flockCharacteristicSet_of_mapEquiv e.symm
  have he : (M.mapEquiv e).mapEquiv e.symm = M := by
    refine Matroid.ext_isBase ?_ (fun B _ => ?_)
    · simp [Matroid.mapEquiv_ground_eq]
    · simp [Matroid.mapEquiv_isBase_iff]
  rwa [he]

omit [DecidableEq α] in
theorem finrank_of_support {U : (α → ℤ) → Submodule K (α → K)}
    (h : ∀ B : Set α, M.IsBase B ↔ ∃ z, Function.Bijective (restrictTo (U z) B)) (z : α → ℤ) :
    Module.finrank K (U z) = M.eRank.toNat := by
  obtain ⟨B, hb⟩ := exists_bijective_restrictTo (U z)
  rw [finrank_eq_ncard_of_bijective hb, ← ((h B).mpr ⟨z, hb⟩).encard_eq_eRank]
  rfl

theorem mem_flockCharacteristicSet_of_sum (h : p ∈ flockCharacteristicSet (M.sum N)) :
    p ∈ flockCharacteristicSet M := by
  obtain ⟨hp, L, _, _, _, r, V, hV, hS⟩ := h
  let X := fun a => leftSpace (V a)
  let Y := fun a => rightSpace (V a)
  have he (a) : V a = sumSpace (X a) (Y a) :=
    eq_sumSpace_of_isBase (M := M) (N := N) (fun B hb => (hS B).mpr ⟨a, hb⟩)
  have hleft (a b : α ⊕ β → ℤ) (hab : ∀ i, a (.inl i) = b (.inl i)) : X a = X b := by
    refine eq_of_inl_eq (fun z i => ?_) hab
    have H := hV.2.1 z (.inr i)
    rw [he z, he (z + _)] at H
    exact ((sumSpace_step_right_iff i).mp H).1
  let U := fun a : α → ℤ => X (Sum.elim a 0)
  have hU (B : Set α) : M.IsBase B ↔ ∃ z, Function.Bijective (restrictTo (U z) B) := by
    constructor
    · intro hb
      obtain ⟨C, hc⟩ := N.exists_isBase
      let D := Sum.inl '' B ∪ Sum.inr '' C
      have hl : Sum.inl ⁻¹' D = B := by ext; simp [D]
      have hr : Sum.inr ⁻¹' D = C := by ext; simp [D]
      obtain ⟨a, ha⟩ := (hS D).mp (by rwa [Matroid.sum_isBase_iff, hl, hr, and_iff_right hb])
      have H : Function.Bijective (restrictTo (V a) D) := ha
      rw [he, bijective_sumSpace_iff, hl] at H
      refine ⟨a ∘ Sum.inl, ?_⟩
      unfold U
      rw [hleft (Sum.elim (a ∘ Sum.inl) 0) a (fun _ => rfl)]
      exact H.1
    · rintro ⟨z, hz⟩
      let a := Sum.elim z (0 : β → ℤ)
      obtain ⟨C, hc⟩ := exists_bijective_restrictTo (Y a)
      let D := Sum.inl '' B ∪ Sum.inr '' C
      have hl : Sum.inl ⁻¹' D = B := by ext; simp [D]
      have hr : Sum.inr ⁻¹' D = C := by ext; simp [D]
      have H : Function.Bijective (restrictTo (V a) D) := by
        rw [he, bijective_sumSpace_iff, hl, hr]
        exact ⟨hz, hc⟩
      have hb := (hS D).mpr ⟨a, H⟩
      rw [Matroid.sum_isBase_iff, hl] at hb
      exact hb.1
  refine ⟨hp, L, inferInstance, inferInstance, inferInstance, _, U,
    ⟨finrank_of_support hU, fun z i => ?_, fun z w => ?_⟩, hU⟩
  · let a := Sum.elim z (0 : β → ℤ)
    have H := hV.2.1 a (.inl i)
    rw [he a, he (a + _)] at H
    have heq : X (a + Pi.single (.inl i) 1) = U (z + Pi.single i 1) :=
      hleft _ _ fun j => by simp [a, Pi.single_apply]
    rw [heq] at H
    exact ((sumSpace_step_left_iff i).mp H).1
  · let a := Sum.elim z (0 : β → ℤ)
    have H := hV.2.2 a (Sum.elim w 0)
    rw [he a, he (a + 1), show X (a + 1) = U (z + 1) from hleft _ _ (fun j => rfl)] at H
    have hz : (fun j => Sum.elim w (0 : β → L) j ^ p) ∘ Sum.inr = (0 : β → L) := by
      funext j
      exact zero_pow hp.ne_zero
    exact ⟨fun h => (H.mp ⟨h, (Y _).zero_mem⟩).1, fun h =>
      (H.mpr ⟨h, hz.symm ▸ (Y a).zero_mem⟩).1⟩

theorem flockCharacteristicSet_sum_subset (M : Matroid α) (N : Matroid β) :
    flockCharacteristicSet (M.sum N) ⊆ flockCharacteristicSet M ∩ flockCharacteristicSet N := by
  intro p hp
  refine ⟨mem_flockCharacteristicSet_of_sum hp, ?_⟩
  have he : (M.sum N).mapEquiv (Equiv.sumComm α β) = N.sum M := by
    refine Matroid.ext_isBase ?_ (fun B _ => ?_)
    · ext (a | b) <;> simp [Matroid.mapEquiv_ground_eq]
    · rw [Matroid.mapEquiv_isBase_iff, Matroid.sum_isBase_iff, Matroid.sum_isBase_iff]
      simp [Set.preimage, and_comm]
  rw [← flockCharacteristicSet_mapEquiv _ (Equiv.sumComm α β), he] at hp
  exact mem_flockCharacteristicSet_of_sum hp

end B0181
