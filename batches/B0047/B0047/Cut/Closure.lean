module

public import B0047.Cut.Basic

@[expose] public section

namespace B0047

variable {L : Type} [Fintype L] [DecidableEq L]

theorem isMinCutTable_zero : IsMinCutTable (0 : Finset L → ℝ) := by
  have h : minCut (0 : L ⊕ Empty → L ⊕ Empty → ℝ) = 0 := by
    funext S
    simp only [Pi.zero_apply]
    refine inf'_univ_eq_of _ 0 (fun J => ?_) ⟨∅, ?_⟩
    · simp [cutWeight]
    · simp [cutWeight]
  rw [← h]
  exact isMinCutTable_minCut 0 (fun _ _ => rfl) (fun _ _ => le_rfl)

theorem IsMinCutTable.smul {t : Finset L → ℝ} (ht : IsMinCutTable t) {c : ℝ} (hc : 0 ≤ c) :
    IsMinCutTable (c • t) := by
  obtain ⟨X, _, _, w, hs, hn, rfl⟩ := ht.exists_minCut
  have h : c • minCut w = minCut (c • w) := by
    funext S
    symm
    refine inf'_univ_eq_of _ _ (fun J => ?_) ?_
    · rw [cutWeight_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (minCut_le w S J) hc
    · obtain ⟨J, hJ⟩ := exists_minCut_eq w S
      refine ⟨J, ?_⟩
      rw [cutWeight_smul, hJ, Pi.smul_apply, smul_eq_mul]
  rw [h]
  refine isMinCutTable_minCut _ (fun u v => ?_) (fun u v => ?_)
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [hs u v]
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg hc (hn u v)

theorem IsMinCutTable.add {t₁ t₂ : Finset L → ℝ} (h₁ : IsMinCutTable t₁) (h₂ : IsMinCutTable t₂) :
    IsMinCutTable (t₁ + t₂) := by
  obtain ⟨X₁, _, _, w₁, hs₁, hn₁, rfl⟩ := h₁.exists_minCut
  obtain ⟨X₂, _, _, w₂, hs₂, hn₂, rfl⟩ := h₂.exists_minCut
  have hpre₁ : ∀ (S : Finset L) (J : Finset (X₁ ⊕ X₂)),
      (Finset.univ.filter fun u => Sum.map id Sum.inl u ∈ S.disjSum J) =
        S.disjSum (Finset.univ.filter fun x => Sum.inl x ∈ J) := by
    intro S J
    ext v
    rcases v with a | x <;> simp
  have hpre₂ : ∀ (S : Finset L) (J : Finset (X₁ ⊕ X₂)),
      (Finset.univ.filter fun u => Sum.map id Sum.inr u ∈ S.disjSum J) =
        S.disjSum (Finset.univ.filter fun x => Sum.inr x ∈ J) := by
    intro S J
    ext v
    rcases v with a | x <;> simp
  have h : minCut w₁ + minCut w₂ =
      minCut (pushWeight (Sum.map id Sum.inl) w₁ + pushWeight (Sum.map id Sum.inr) w₂) := by
    funext S
    symm
    refine inf'_univ_eq_of _ _ (fun J => ?_) ?_
    · rw [cutWeight_add, cutWeight_pushWeight, cutWeight_pushWeight, hpre₁, hpre₂,
        Pi.add_apply]
      exact add_le_add (minCut_le w₁ S _) (minCut_le w₂ S _)
    · obtain ⟨J₁, hJ₁⟩ := exists_minCut_eq w₁ S
      obtain ⟨J₂, hJ₂⟩ := exists_minCut_eq w₂ S
      refine ⟨J₁.disjSum J₂, ?_⟩
      have e₁ : (Finset.univ.filter fun x => Sum.inl x ∈ J₁.disjSum J₂) = J₁ := by
        ext
        simp
      have e₂ : (Finset.univ.filter fun x => Sum.inr x ∈ J₁.disjSum J₂) = J₂ := by
        ext
        simp
      rw [cutWeight_add, cutWeight_pushWeight, cutWeight_pushWeight, hpre₁, hpre₂, e₁, e₂, hJ₁,
        hJ₂, Pi.add_apply]
  rw [h]
  refine isMinCutTable_minCut _ (fun u v => ?_) (fun u v => ?_)
  · simp only [Pi.add_apply]
    rw [pushWeight_symm _ hs₁ u v, pushWeight_symm _ hs₂ u v]
  · exact add_nonneg (pushWeight_nonneg _ hn₁ u v) (pushWeight_nonneg _ hn₂ u v)

theorem IsMinCutTable.pullback {L' : Type} [Fintype L'] [DecidableEq L'] {t : Finset L → ℝ}
    (ht : IsMinCutTable t) (ψ : L → L') :
    IsMinCutTable fun S' : Finset L' => t (Finset.univ.filter fun a => ψ a ∈ S') := by
  obtain ⟨X, _, _, w, hs, hn, rfl⟩ := ht.exists_minCut
  have hpre : ∀ (S' : Finset L') (J : Finset X),
      (Finset.univ.filter fun u => Sum.map ψ id u ∈ S'.disjSum J) =
        (Finset.univ.filter fun a => ψ a ∈ S').disjSum J := by
    intro S' J
    ext v
    rcases v with a | x <;> simp
  have h : (fun S' : Finset L' => minCut w (Finset.univ.filter fun a => ψ a ∈ S')) =
      minCut (pushWeight (Sum.map ψ id) w) := by
    funext S'
    unfold minCut
    simp only [cutWeight_pushWeight, hpre]
  rw [h]
  exact isMinCutTable_minCut _ (pushWeight_symm _ hs) (pushWeight_nonneg _ hn)

end B0047
