module

public import B0178.Flock.Exchange

@[expose] public section

open B0178

namespace B0181

variable {α K : Type} [Fintype α] [DecidableEq α] [Field K]
  {V : (α → ℤ) → Submodule K (α → K)} {r : ℕ}

omit [Fintype α] in
theorem sum_indicator_inter (B J : Finset α) :
    ∑ i ∈ B, (J : Set α).indicator (1 : α → ℤ) i = ((B ∩ J).card : ℤ) := by
  simp only [Set.indicator, Finset.mem_coe, Pi.one_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [show B.filter (fun i => i ∈ J) = B ∩ J by ext; simp]

theorem card_inter_le_projectionRank (hV : IsFlock K r V) {a : α → ℤ} {B : Finset α}
    (hB : Function.Bijective (restrictTo (V a) ↑B)) (J : Finset α) :
    (B ∩ J).card ≤ projectionRank V a J := by
  have h := potential_add_sum_le hV hB (a + (J : Set α).indicator 1)
  simp only [Pi.add_apply, add_sub_cancel_left, sum_indicator_inter, potential_add_indicator hV,
    add_le_add_iff_left, Int.ofNat_le] at h
  exact h

theorem projectionRank_le_card_inter (hV : IsFlock K r V) (a : α → ℤ) (J : Finset α)
    {B : Finset α} (hB : Function.Bijective
      (restrictTo (V (a + (J : Set α).indicator 1)) ↑B)) :
    projectionRank V a J ≤ (B ∩ J).card := by
  have h := potential_add_sum_le hV hB a
  simp only [Pi.add_apply, sub_add_cancel_left, Finset.sum_neg_distrib, sum_indicator_inter,
    potential_add_indicator hV] at h
  omega

theorem projectionRank_le_of_isBase (hV : IsFlock K r V) {M : Matroid α}
    (hM : ∀ B : Set α, M.IsBase B ↔ ∃ a, Function.Bijective (restrictTo (V a) B))
    {J : Finset α} {d : ℕ} (h : ∀ B : Finset α, M.IsBase ↑B → (B ∩ J).card ≤ d)
    (a : α → ℤ) : projectionRank V a J ≤ d := by
  obtain ⟨B, hB⟩ := exists_bijective_restrictTo (V (a + (J : Set α).indicator 1))
  let C := (Set.toFinite B).toFinset
  have hc : (C : Set α) = B := Set.Finite.coe_toFinset _
  have hC : Function.Bijective (restrictTo (V (a + (J : Set α).indicator 1)) ↑C) := hc.symm ▸ hB
  exact (projectionRank_le_card_inter hV a J hC).trans (h C ((hM _).mpr ⟨_, hC⟩))

theorem map_coordinateProjection_antitone (hV : IsFlock K r V) {a b : α → ℤ} (hab : a ≤ b)
    {J : Finset α} (hJ : ∀ j ∈ J, a j = b j) :
    (V b).map (coordinateProjection K (J : Set α)) ≤
      (V a).map (coordinateProjection K (J : Set α)) := by
  apply induction_of_le (P := fun c =>
    (V c).map (coordinateProjection K (J : Set α)) ≤
      (V a).map (coordinateProjection K (J : Set α))) hab le_rfl
  intro c i hac hcb hc
  have hi : i ∉ (J : Set α) := by
    intro hi
    have h₁ := hJ i hi
    have h₂ : c i + 1 ≤ b i := by simpa using hcb i
    have h₃ : a i ≤ c i := hac i
    omega
  have h := Submodule.map_mono (f := coordinateProjection K (J : Set α))
    (show V c ⊓ LinearMap.ker (LinearMap.proj i) ≤ V c from inf_le_left)
  rw [hV.2, ← Submodule.map_comp, coordinateProjection_comp_zeroAt hi] at h
  exact h.trans hc

theorem map_coordinateProjection_eq_of_maximal (hV : IsFlock K r V) {a b : α → ℤ}
    {J : Finset α} (hJ : ∀ j ∈ J, a j = b j) {d : ℕ}
    (h : ∀ c, projectionRank V c J ≤ d) (ha : d ≤ projectionRank V a J)
    (hb : d ≤ projectionRank V b J) :
    (V a).map (coordinateProjection K (J : Set α)) =
      (V b).map (coordinateProjection K (J : Set α)) := by
  have h₁ : ∀ j ∈ J, (a ⊓ b) j = a j := fun j hj => by simp [hJ j hj]
  have h₂ : ∀ j ∈ J, (a ⊓ b) j = b j := fun j hj => (h₁ j hj).trans (hJ j hj)
  have he₁ := map_coordinateProjection_antitone hV inf_le_left h₁
  have he₂ := map_coordinateProjection_antitone hV inf_le_right h₂
  have hd := h (a ⊓ b)
  exact (Submodule.eq_of_le_of_finrank_eq he₁
    (le_antisymm (Submodule.finrank_mono he₁) (hd.trans ha))).trans
      (Submodule.eq_of_le_of_finrank_eq he₂
        (le_antisymm (Submodule.finrank_mono he₂) (hd.trans hb))).symm

end B0181
