module

public import B0176.Valuation.SeparateAffinity

@[expose] public section

noncomputable section

namespace B0176.Series

open Matrix Function

universe u v w

variable {K : Type u} [Field K] {X : Type w} {m r : ℕ} {P : Mat (Series K X) m r}
  {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  {v : AddValuation K (WithTop Γ)} {i j : Fin r}

def Precedes (P : Mat (Series K X) m r) (v : AddValuation K (WithTop Γ)) (j i : Fin r) : Prop :=
  translations (leadingThresholds P v j) ⊆ translations (leadingThresholds P v i)

theorem exists_smaller_of_precedes (hsurj : ∀ γ : Γ, ∃ x, v x = γ) (hi : ¬ HasCommonLift P v i)
    (hji : Precedes P v j i) {a : K} (ha : a ∈ leadingIdeal v P i) (ha0 : a ≠ 0) :
    ∃ b ∈ leadingIdeal v P i, b ≠ 0 ∧ v b ≤ v a ∧
      ∃ d ∈ leadingIdeal v P j, d ≠ 0 ∧ ∀ x ∈ leadingIdeal v P j, v d ≤ v (a * b⁻¹ * x) := by
  obtain ⟨α, hα⟩ := WithTop.ne_top_iff_exists.mp ((v.ne_top_iff).mpr ha0)
  have he : -α ∈ leadingThresholds P v i := ⟨a, ha, by rw [neg_neg, hα]⟩
  obtain ⟨β, ⟨b, hb, hβ⟩, hle, hgap⟩ := exists_gap_of_not_cofinalCoset
    (leadingThresholds_lower P hsurj i) (not_cofinal_of_no_common hsurj hi) he
  have hb0 := ne_zero_of_val_eq hβ
  refine ⟨b, hb, hb0, ?_, ?_⟩
  · rw [← hα, hβ, WithTop.coe_le_coe]
    simpa using neg_le_neg hle
  · have he' : v (a * b⁻¹) = ↑(β - -α) := by
      apply le_antisymm
      all_goals
        apply (WithTop.add_le_add_iff_right ((v.ne_top_iff).mpr hb0)).mp
        rw [← v.map_mul, inv_mul_cancel_right₀ hb0, hβ, ← WithTop.coe_add,
          show β - -α + -β = α by abel, hα]
    exact exists_bound_of_translation P hsurj he' (fun h => hgap (hji h))

variable {base : Fin r → Column K X r} {l : List (Fin r)}
  {f : LiftFamily K X r → K} {N : ℕ}

theorem uniform_bound_step (hf : SeparatelyAffine N f)
    {a b d : K} (ha : a ≠ 0) (hb : b ≠ 0) (hle : v b ≤ v a)
    (hd : ∀ x ∈ leadingIdeal v P j, v d ≤ v (a * b⁻¹ * x))
    (h : ∀ s : ℕ → Column K X r, (∀ n, Lifts P v i a (s n)) →
      EventuallyOn P v base l (fun x => f (update x i s) ∈ leadingIdeal v P j))
    (s t : ℕ → Column K X r) (hs : ∀ n, Lifts P v i b (s n)) (ht : ∀ n, Lifts P v i b (t n))
    (n : ℕ) (hst : ∀ m, m ≠ n → s m = t m) :
    EventuallyOn P v base l (fun x => v d ≤ v (f (update x i t) - f (update x i s))) := by
  have he := h (s + (b * a⁻¹) • (t - s)) (fun k => (hs k).affine (ht k) hb ha hle)
  refine (he.and (h s fun k => (hs k).mono hb hle)).mono (fun x hx => ?_)
  have hdiff : f (update x i (s + (b * a⁻¹) • (t - s))) - f (update x i s) ∈
      leadingIdeal v P j :=
    (constantImage P v 0 j).sub_mem hx.1 hx.2
  have h1 := hd _ hdiff
  rw [hf.2 i x s t n hst, add_sub_cancel_left, ← mul_assoc,
    show a * b⁻¹ * (b * a⁻¹) = 1 by field_simp, one_mul] at h1
  exact h1

theorem uniform_bound_family (hf : SeparatelyAffine N f)
    {a b d : K} (ha : a ≠ 0) (hb : b ≠ 0) (hle : v b ≤ v a)
    (hd : ∀ x ∈ leadingIdeal v P j, v d ≤ v (a * b⁻¹ * x))
    (h : ∀ s : ℕ → Column K X r, (∀ n, Lifts P v i a (s n)) →
      EventuallyOn P v base l (fun x => f (update x i s) ∈ leadingIdeal v P j))
    (s t : ℕ → Column K X r) (hs : ∀ n, Lifts P v i b (s n)) (ht : ∀ n, Lifts P v i b (t n))
    (hbase : EventuallyOn P v base l (fun x => v d ≤ v (f (update x i s)))) :
    EventuallyOn P v base l (fun x => v d ≤ v (f (update x i t))) := by
  let z := fun (n k : ℕ) => if k < n then t k else s k
  have hz : ∀ n k, Lifts P v i b (z n k) := by
    intro n k
    unfold z
    split_ifs
    · exact ht k
    · exact hs k
  have hbound : ∀ n, EventuallyOn P v base l (fun x => v d ≤ v (f (update x i (z n)))) := by
    intro n
    induction n with
    | zero => simpa [z] using hbase
    | succ n ih =>
      have hstep := uniform_bound_step hf ha hb hle hd h _ _ (hz n) (hz (n + 1)) n
        (fun k hne => by unfold z; split_ifs <;> first | rfl | omega)
      refine (hstep.and ih).mono (fun x hx => ?_)
      simpa using v.map_le_add hx.1 hx.2
  refine (hbound N).mono (fun x hx => ?_)
  have he : f (update x i t) = f (update x i (z N)) := by
    refine hf.1 _ _ (fun k n hn => ?_)
    by_cases hki : k = i
    · subst k
      simp [z, hn]
    · rw [update_of_ne hki, update_of_ne hki]
  rwa [he]

end B0176.Series
