module

public import B0175.Entropy.ThreeValues

@[expose] public section

namespace B0175

variable {Λ A : Type*} [Group Λ] [AddCommGroup A] {d : ℕ} (L : ℕ → Subgroup Λ)

open Classical in
noncomputable def blockConfiguration (c : Λ) : (L 0 → Fin d → A) →+ (Λ → ℕ → A) where
  toFun y h n := if hh : c⁻¹ * h ∈ L 0 then
    (if hn : n < d then y ⟨c⁻¹ * h, hh⟩ ⟨n, hn⟩ else 0) else 0
  map_zero' := by
    funext h n
    simp
  map_add' y y' := by
    funext h n
    dsimp only [Pi.add_apply]
    split_ifs <;> simp

variable {L}

theorem blockConfiguration_apply_mem (c : Λ) (y : L 0 → Fin d → A) (l : L 0) (t : Fin d) :
    blockConfiguration L c y (c * l) t = y l t := by
  simp [blockConfiguration]

theorem blockConfiguration_apply_notMem (c : Λ) (y : L 0 → Fin d → A) {h : Λ}
    (hh : c⁻¹ * h ∉ L 0) (n : ℕ) : blockConfiguration L c y h n = 0 := by
  simp [blockConfiguration, hh]

theorem blockConfiguration_mem {Y : ∀ k, AddSubgroup (L k → Fin d → A)}
    (hY : ∀ l₀ : L 0, ∀ y ∈ Y 0, (fun l => y (l₀ * l)) ∈ Y 0) (c : Λ) {y : L 0 → Fin d → A}
    (hy : y ∈ Y 0) : blockConfiguration L c y ∈ productSubshift d L Y := by
  classical
  intro k g'
  by_cases hk : k = 0
  · subst hk
    by_cases hg : c⁻¹ * g' ∈ L 0
    · have e : (fun l : L 0 => blockCoordinates d 0 (blockConfiguration L c y (g' * l))) =
          fun l => y (⟨c⁻¹ * g', hg⟩ * l) := by
        funext l t
        have hm : c⁻¹ * (g' * l) ∈ L 0 := by
          rw [← mul_assoc]
          exact mul_mem hg l.2
        have e2 : (⟨c⁻¹ * (g' * l), hm⟩ : L 0) = ⟨c⁻¹ * g', hg⟩ * l :=
          Subtype.ext (mul_assoc _ _ _).symm
        simp only [blockCoordinates_apply, zero_mul, zero_add, blockConfiguration,
          AddMonoidHom.coe_mk, ZeroHom.coe_mk, dite_eq_left hm, dite_eq_left t.2, e2, Fin.eta]
      rw [e]
      exact hY _ _ hy
    · have e : (fun l : L 0 => blockCoordinates d 0 (blockConfiguration L c y (g' * l))) = 0 := by
        funext l t
        have hm : c⁻¹ * (g' * l) ∉ L 0 := by
          intro hm
          apply hg
          have := mul_mem hm (inv_mem l.2)
          simpa [mul_assoc] using this
        simp only [blockCoordinates_apply, blockConfiguration_apply_notMem c y hm]
        rfl
      rw [e]
      exact zero_mem _
  · have e : (fun l : L k => blockCoordinates d k (blockConfiguration L c y (g' * l))) = 0 := by
      funext l t
      have hn : ¬(k * d + t < d) := by
        have : d ≤ k * d := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hk)
        omega
      simp [blockCoordinates_apply, blockConfiguration, hn]
    rw [e]
    exact zero_mem _

theorem eq_zero_of_blockConfiguration_mem {g c : Λ} (hc : c⁻¹ * g * c ∉ L 0) {n : ℕ}
    (hn : d ≤ n) {y : L 0 → Fin d → A}
    (hy : blockConfiguration L c y ∈ coordinateShiftFixedPoints g A n) : y = 0 := by
  funext l t
  have h : blockConfiguration L c y (g⁻¹ * (g * (c * l))) t =
      blockConfiguration L c y (g * (c * l)) t := hy (g * (c * l)) ⟨t, lt_of_lt_of_le t.2 hn⟩
  rw [inv_mul_cancel_left, blockConfiguration_apply_mem] at h
  rw [h, blockConfiguration_apply_notMem]
  · rfl
  · intro hm
    apply hc
    have := mul_mem hm (inv_mem l.2)
    simpa [mul_assoc] using this

theorem relIndex_coordinateShiftFixedPoints_productSubshift
    {Y : ∀ k, AddSubgroup (L k → Fin d → A)}
    (hY : ∀ l₀ : L 0, ∀ y ∈ Y 0, (fun l => y (l₀ * l)) ∈ Y 0) [Infinite (Y 0)] {g c : Λ}
    (hc : c⁻¹ * g * c ∉ L 0) {n : ℕ} (hn : d ≤ n) :
    (coordinateShiftFixedPoints g A n).relIndex (productSubshift d L Y) = 0 := by
  have hinf : Infinite (productSubshift d L Y ⧸
      (coordinateShiftFixedPoints g A n).addSubgroupOf (productSubshift d L Y)) := by
    refine Infinite.of_injective (fun y : Y 0 =>
      (QuotientAddGroup.mk ⟨blockConfiguration L c y, blockConfiguration_mem hY c y.2⟩ :
        productSubshift d L Y ⧸
          (coordinateShiftFixedPoints g A n).addSubgroupOf (productSubshift d L Y))) ?_
    intro y y' h
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at h
    have h' : blockConfiguration L c (-(y : L 0 → Fin d → A) + (y' : L 0 → Fin d → A)) ∈
        coordinateShiftFixedPoints g A n := by
      simpa using h
    have h0 := eq_zero_of_blockConfiguration_mem hc hn h'
    exact Subtype.ext (neg_add_eq_zero.1 h0)
  exact Nat.card_eq_zero_of_infinite

theorem shiftFixedPoints_le_coordinateShiftFixedPoints (g : Λ) (n : ℕ) :
    shiftFixedPoints g (ℕ → A) ≤ coordinateShiftFixedPoints g A n :=
  fun _ hx h i => congrFun (hx h) i

end B0175
