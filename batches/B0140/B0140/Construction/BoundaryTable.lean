module

public import B0047.Cut.Basic
public import B0140.Statements.Main

@[expose] public section

namespace B0140

open B0047

variable {L : Type} [Fintype L] [DecidableEq L]

omit [Fintype L] in
theorem siteLabelWeight_symm (c : ℝ) (u v : Option L ⊕ L) :
    siteLabelWeight c u v = siteLabelWeight c v u := by
  rcases u with (_ | x) | y <;> rcases v with (_ | x') | y' <;> rfl

omit [Fintype L] in
theorem siteLabelWeight_nonneg {c : ℝ} (hc : 0 ≤ c) (u v : Option L ⊕ L) :
    0 ≤ siteLabelWeight c u v := by
  rcases u with (_ | x) | y <;> rcases v with (_ | x') | y' <;> simp only [siteLabelWeight] <;>
    (try split_ifs) <;> simp [hc]

omit [Fintype L] in
theorem siteLabelWeight_eq_zero_of {c : ℝ} {W : Finset (Option L)} {S : Finset L}
    (hW : ∀ x, some x ∈ W ↔ x ∈ S) {u v : Option L ⊕ L} (hu : u ∈ W.disjSum S)
    (hv : v ∉ W.disjSum S) : siteLabelWeight c u v = 0 := by
  rcases u with (_ | x) | y <;> rcases v with (_ | x') | y'
  all_goals simp only [siteLabelWeight]
  all_goals
    split_ifs with h
    · subst h
      simp only [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum, hW] at hu hv
      exact absurd hu hv
    · rfl

theorem cutWeight_siteLabelWeight_zero {c : ℝ} (W : Finset (Option L)) (S : Finset L)
    (hW : ∀ x, some x ∈ W ↔ x ∈ S) : cutWeight (siteLabelWeight c) (W.disjSum S) = 0 :=
  Finset.sum_eq_zero fun _ hu => Finset.sum_eq_zero fun _ hv =>
    siteLabelWeight_eq_zero_of hW hu (Finset.mem_compl.mp hv)

theorem le_cutWeight_siteLabelWeight {c : ℝ} (hc : 0 ≤ c) {W : Finset (Option L)} {S : Finset L}
    {x : L} (hx : ¬ (some x ∈ W ↔ x ∈ S)) : c ≤ cutWeight (siteLabelWeight c) (W.disjSum S) := by
  have hnn : ∀ u v : Option L ⊕ L, 0 ≤ siteLabelWeight c u v := siteLabelWeight_nonneg hc
  have key : ∀ u v : Option L ⊕ L, u ∈ W.disjSum S → v ∉ W.disjSum S → siteLabelWeight c u v = c →
      c ≤ cutWeight (siteLabelWeight c) (W.disjSum S) := by
    intro u v hu hv huv
    calc c = siteLabelWeight c u v := huv.symm
      _ ≤ ∑ v' ∈ (W.disjSum S)ᶜ, siteLabelWeight c u v' :=
        Finset.single_le_sum (fun v' _ => hnn u v') (Finset.mem_compl.mpr hv)
      _ ≤ cutWeight (siteLabelWeight c) (W.disjSum S) :=
        Finset.single_le_sum (f := fun u' => ∑ v' ∈ (W.disjSum S)ᶜ, siteLabelWeight c u' v')
          (fun u' _ => Finset.sum_nonneg fun v' _ => hnn u' v') hu
  by_cases hxW : some x ∈ W
  · have hxS : x ∉ S := fun h => hx ⟨fun _ => h, fun _ => hxW⟩
    exact key (.inl (some x)) (.inr x) (by simp [hxW]) (by simp [hxS]) (by simp [siteLabelWeight])
  · have hxS : x ∈ S := by
      by_contra h
      exact hx ⟨fun h' => absurd h' hxW, fun h' => absurd h' h⟩
    exact key (.inr x) (.inl (some x)) (by simp [hxS]) (by simp [hxW]) (by simp [siteLabelWeight])

theorem minGeneralizedEntropy_siteLabelWeight {c : ℝ} (h : Finset (Option L) → ℝ)
    (hnn : ∀ W, 0 ≤ h W) (hc : ∀ W, h W ≤ c) (S : Finset L) :
    minGeneralizedEntropy (siteLabelWeight c) h S =
      min (h (S.map Function.Embedding.some))
        (h (insert none (S.map Function.Embedding.some))) := by
  have hc0 : 0 ≤ c := (hnn ∅).trans (hc ∅)
  set W₀ := S.map Function.Embedding.some
  have h0 : ∀ x, some x ∈ W₀ ↔ x ∈ S := fun x => by simp [W₀]
  have h1 : ∀ x, some x ∈ insert none W₀ ↔ x ∈ S := fun x => by simp [W₀]
  unfold minGeneralizedEntropy
  refine inf'_univ_eq_of _ _ (fun W => ?_) ?_
  · by_cases hW : ∀ x, some x ∈ W ↔ x ∈ S
    · rw [cutWeight_siteLabelWeight_zero W S hW, zero_add]
      by_cases hn : none ∈ W
      · have e : W = insert none W₀ := by
          ext v
          rcases v with _ | x
          · simp [hn]
          · rw [hW x, h1 x]
        rw [e]
        exact min_le_right _ _
      · have e : W = W₀ := by
          ext v
          rcases v with _ | x
          · simp [hn, W₀]
          · rw [hW x, h0 x]
        rw [e]
        exact min_le_left _ _
    · obtain ⟨x, hx⟩ := not_forall.mp hW
      calc min (h W₀) (h (insert none W₀)) ≤ h W₀ := min_le_left _ _
        _ ≤ c := hc _
        _ ≤ cutWeight (siteLabelWeight c) (W.disjSum S) := le_cutWeight_siteLabelWeight hc0 hx
        _ ≤ cutWeight (siteLabelWeight c) (W.disjSum S) + h W := le_add_of_nonneg_right (hnn W)
  · rcases le_total (h W₀) (h (insert none W₀)) with hle | hle
    · exact ⟨W₀, by rw [cutWeight_siteLabelWeight_zero W₀ S h0, zero_add, min_eq_left hle]⟩
    · exact ⟨insert none W₀, by
        rw [cutWeight_siteLabelWeight_zero _ S h1, zero_add, min_eq_right hle]⟩

end B0140
