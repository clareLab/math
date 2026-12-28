module

public import B0176.Valuation.CountableDivisibility

@[expose] public section

noncomputable section

namespace B0176.Series

universe u v w

variable {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

def translations (T : Set Γ) : Set Γ := {d | ∀ t ∈ T, t + d ∈ T}

theorem translations_lower {T : Set Γ} (hT : IsLowerSet T) : IsLowerSet (translations T) :=
  fun _ _ h hd t ht => hT (add_le_add le_rfl h) (hd t ht)

theorem translations_comparable {T S : Set Γ} (hT : IsLowerSet T) (hS : IsLowerSet S) :
    translations T ⊆ translations S ∨ translations S ⊆ translations T := by
  by_contra! h
  obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp h.1
  obtain ⟨y, hy, hy'⟩ := Set.not_subset.mp h.2
  rcases le_total x y with hxy | hyx
  · exact hx' (translations_lower hS hxy hy)
  · exact hy' (translations_lower hT hyx hx)

def translationStabilizer (T : Set Γ) : AddSubgroup Γ where
  carrier := {d | d ∈ translations T ∧ -d ∈ translations T}
  zero_mem' := by simp [translations]
  neg_mem' := fun {x} hx => ⟨hx.2, by rw [neg_neg]; exact hx.1⟩
  add_mem' := by
    intro x y hx hy
    constructor
    · intro t ht
      rw [← add_assoc]
      exact hy.1 _ (hx.1 _ ht)
    · intro t ht
      rw [neg_add, ← add_assoc]
      exact hy.2 _ (hx.2 _ ht)

theorem exists_gap_of_not_cofinalCoset {T : Set Γ} (hT : IsLowerSet T)
    (h : ¬ CofinalCoset T) {b : Γ} (hb : b ∈ T) :
    ∃ c ∈ T, b ≤ c ∧ c - b ∉ translations T := by
  by_contra! hn
  refine h ⟨translationStabilizer T, b, fun δ hδ => ⟨_, hδ.1 _ hb, le_rfl⟩, fun t ht => ?_⟩
  rcases le_total b t with hbt | htb
  · refine ⟨t - b, ⟨hn _ ht hbt, fun x hx => hT ?_ hx⟩, by rw [add_comm, sub_add_cancel]⟩
    exact add_le_of_nonpos_right (neg_nonpos.mpr (sub_nonneg.mpr hbt))
  · exact ⟨0, (translationStabilizer T).zero_mem, by rwa [add_zero]⟩

variable {K : Type u} [Field K] {X : Type w} {m r : ℕ} (P : Mat (Series K X) m r)
  {v : AddValuation K (WithTop Γ)}

theorem leadingIdeal_iff (j : Fin r) (x : K) :
    x ∈ leadingIdeal v P j ↔ x ∈ constantImage P v 0 j := Iff.rfl

theorem leadingThresholds_lower (hsurj : ∀ γ : Γ, ∃ x, v x = γ) (j : Fin r) :
    IsLowerSet (leadingThresholds P v j) := by
  rintro t s hst ⟨a, ha, he⟩
  obtain ⟨b, hb⟩ := hsurj (-s)
  refine ⟨b, (leadingIdeal_iff _ _ _).mpr ?_, hb⟩
  exact (constantImage_module 0 j).mem_of_val_le ((leadingIdeal_iff _ _ _).mp ha)
    (ne_zero_of_val_eq he) (by rw [he, hb]; exact WithTop.coe_le_coe.mpr (neg_le_neg hst))

theorem exists_bound_of_translation (hsurj : ∀ γ : Γ, ∃ x, v x = γ)
    {j : Fin r} {z : K} {γ : Γ} (hz : v z = γ)
    (hγ : γ ∉ translations (leadingThresholds P v j)) :
    ∃ d ∈ leadingIdeal v P j, d ≠ 0 ∧ ∀ x ∈ leadingIdeal v P j, v d ≤ v (z * x) := by
  change ¬ ∀ t ∈ leadingThresholds P v j, t + γ ∈ leadingThresholds P v j at hγ
  push Not at hγ
  obtain ⟨t, ⟨d, hd, he⟩, ht⟩ := hγ
  refine ⟨d, hd, ne_zero_of_val_eq he, fun x hx => ?_⟩
  by_cases hx0 : x = 0
  · rw [hx0, mul_zero, v.map_zero]
    exact le_top
  obtain ⟨α, hα⟩ := WithTop.ne_top_iff_exists.mp ((v.ne_top_iff).mpr hx0)
  rw [v.map_mul, hz, ← hα, he, ← WithTop.coe_add, WithTop.coe_le_coe]
  by_contra! h
  apply ht
  have hlt : t + γ ≤ -α := by
    rw [← zero_sub α, le_sub_iff_add_le, add_assoc]
    have h' := add_le_add (le_refl t) h.le
    simpa using h'
  exact leadingThresholds_lower P hsurj j hlt ⟨x, hx, by rw [neg_neg, hα]⟩

end B0176.Series
