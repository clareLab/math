module

public import B0184.Continuity.Prediction

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {Ω A B U : Type} [Fintype Ω] [Fintype A] {μ : Ω → ℝ}

omit [Fintype A] in
theorem entropy_le_joint {X : Ω → A} {Y : Ω → B} (hμ : IsLaw μ) :
    entropy μ X ≤ entropy μ (fun i => (X i, Y i)) := by
  refine (entropy_le_pair hμ.1 Y X).trans_eq ?_
  exact entropy_congr hμ.1 fun _ _ _ _ => by simp [and_comm]

theorem error_bound (hμ : IsLaw μ) (X Y : Ω → A) {d : ℕ} (hc : Fintype.card A ≤ d)
    {t : ℝ} (ht : errorProbability μ X Y ≤ t) :
    entropy μ (fun i => (X i, Y i)) - entropy μ Y ≤ entropyModulus d t := by
  have hn : 0 ≤ errorProbability μ X Y := sum_nonneg fun _ _ => hμ.1 _
  by_cases hd : d ≤ 1
  · have hA := Fintype.card_le_one_iff_subsingleton.mp (hc.trans hd)
    have he : entropy μ (fun i => (X i, Y i)) = entropy μ Y :=
      entropy_congr hμ.1 fun i j _ _ =>
        ⟨fun h => (Prod.mk.inj h).2, fun h => Prod.ext (Subsingleton.elim _ _) h⟩
    rw [he, sub_self]
    exact entropyModulus_nonneg d (hn.trans ht)
  have hd' := not_le.mp hd
  rcases (hn.trans ht).eq_or_lt with h | h
  · have he : ∀ i, 0 < μ i → X i = Y i := by
      intro i hi
      by_contra e
      have hh : μ i ≤ errorProbability μ X Y := by
        unfold errorProbability prob
        exact single_le_sum (f := μ) (fun _ _ => hμ.1 _) (by simp [e])
      linarith
    have hh : entropy μ (fun i => (X i, Y i)) = entropy μ Y :=
      entropy_congr hμ.1 fun i j hi hj => by simp [he i hi, he j hj]
    rw [hh, sub_self, ← h, entropyModulus_zero]
  · have hu := lt_min h (threshold_mem hd').1
    have h1 := (min_le_right t _).trans_lt (threshold_mem hd').2
    rw [entropyModulus_affine hd']
    exact (prediction_entropy hμ X Y hd' hc hu h1).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right ht
        (slope_nonneg hd' hu (min_le_right _ _))) _)

omit [Fintype A] in
theorem conditional_entropy_le (hμ : IsLaw μ) (X Y : Ω → A) (C : Ω → U) :
    entropy μ (fun i => (X i, C i)) - entropy μ (fun i => (Y i, C i)) ≤
      entropy μ (fun i => (X i, Y i)) - entropy μ Y := by
  have hi := condMutualInfo_nonneg hμ X C Y
  have hj := entropy_le_pair hμ.1 Y (fun i => (X i, C i))
  have h1 : entropy μ (fun i => (Y i, X i, C i)) = entropy μ (fun i => (X i, C i, Y i)) :=
    entropy_congr hμ.1 fun _ _ _ _ => by simp only [Prod.mk.injEq]; tauto
  have h2 : entropy μ (fun i => (Y i, C i)) = entropy μ (fun i => (C i, Y i)) :=
    entropy_congr hμ.1 fun _ _ _ _ => by simp [and_comm]
  unfold condMutualInfo at hi
  linarith

omit [Fintype A] in
theorem errorProbability_map {V : Type} (hμ : IsLaw μ) (X Y : Ω → A) (φ : A → V) :
    errorProbability μ (fun i => φ (X i)) (fun i => φ (Y i)) ≤ errorProbability μ X Y := by
  unfold errorProbability prob
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hμ.1 i)
  intro i hi
  simp only [mem_filter] at *
  exact ⟨hi.1, fun e => hi.2 (congrArg φ e)⟩

theorem entropy_continuity (hμ : IsLaw μ) (X Y : Ω → A) (C : Ω → U)
    {d : ℕ} (hc : Fintype.card A ≤ d) {t : ℝ} (ht : errorProbability μ X Y ≤ t) :
    |entropy μ (fun i => (X i, C i)) - entropy μ (fun i => (Y i, C i))| ≤
      entropyModulus d t := by
  have he : errorProbability μ Y X = errorProbability μ X Y := by
    unfold errorProbability
    congr 1
    ext i
    exact ne_comm
  rw [abs_sub_le_iff]
  exact ⟨(conditional_entropy_le hμ X Y C).trans (error_bound hμ X Y hc ht),
    (conditional_entropy_le hμ Y X C).trans (error_bound hμ Y X hc (he.trans_le ht))⟩

end B0184
