module

public import B0184.Continuity.Conditional

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {Ω A B U V : Type} [Fintype Ω] [Fintype A] {μ : Ω → ℝ}

variable {F : Ω → U} {G : Ω → V}

theorem given_support (hμ : IsLaw μ) (F : Ω → U) {i j : Ω}
    (h : 0 < given μ F (F i) j) : 0 < μ j ∧ F j = F i := by
  rw [given_eq] at h
  split_ifs at h with e
  · have hp : 0 < μ j := by
      by_contra hn
      rw [le_antisymm (not_lt.mp hn) (hμ.1 j), zero_div] at h
      exact lt_irrefl _ h
    exact ⟨hp, e⟩
  · exact absurd h (lt_irrefl _)

omit [Fintype A] in
theorem tower (hμ : IsLaw μ) (X : Ω → A) (h : IsFnOf μ G F)
    (i : Ω) (x : A) :
    ∑ j, given μ G (G i) j * posterior μ X F j x = posterior μ X G i x := by
  unfold posterior
  simp only [law_def, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  have hh : ∀ j, given μ G (G i) j * given μ F (F j) k =
      given μ G (G i) k * given μ F (F k) j := by
    intro j
    rw [given_eq, given_eq, given_eq, given_eq]
    rcases (hμ.1 k).eq_or_lt with hz | hz
    · simp [← hz]
    rcases (hμ.1 j).eq_or_lt with hj | hj
    · simp [← hj]
    by_cases hf : F j = F k
    · simp only [h j k hj hz hf, hf, ite_true]
      split_ifs <;> ring
    · simp [hf, Ne.symm hf]
  rw [sum_congr rfl (fun j _ => hh j), ← mul_sum]
  rcases (hμ.1 k).eq_or_lt with hz | hz
  · simp [given_eq, ← hz]
  · rw [(isLaw_given hμ (law_pos hμ.1 F hz)).2, mul_one]

theorem posterior_close (hμ : IsLaw μ) (X : Ω → A) (h : IsFnOf μ G F)
    {τ : ℝ} (ht : 0 < τ)
    (hb : ∀ i j, 0 < μ i → 0 < μ j → G i = G j → ∀ x,
      |posterior μ X F i x - posterior μ X F j x| ≤ τ / Fintype.card A)
    {i : Ω} (hi : 0 < μ i) : tv (posterior μ X F i) (posterior μ X G i) ≤ τ := by
  have hw := isLaw_given hμ (law_pos hμ.1 G hi)
  have hn : (0 : ℝ) < Fintype.card A :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨X i⟩)
  have he : ∀ x, |posterior μ X F i x - posterior μ X G i x| ≤ τ / Fintype.card A := by
    intro x
    let w := given μ G (G i)
    have hh : ∀ y : ℝ, ∑ j, w j * y = y := fun y => by
      rw [← sum_mul, show ∑ j, w j = 1 from hw.2, one_mul]
    rw [← tower hμ X h i x, ← hh (posterior μ X F i x), ← sum_sub_distrib,
      ← hh (τ / Fintype.card A)]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (hw.1 j)]
    rcases (hw.1 j).eq_or_lt with hz | hz
    · simp [w, ← hz]
    obtain ⟨hj, he⟩ := given_support hμ G hz
    exact mul_le_mul_of_nonneg_left (hb i j hi hj he.symm x) hz.le
  have hu := sum_le_sum (s := univ) fun x _ => he x
  rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hn.ne'] at hu
  unfold tv
  linarith

theorem condEntropy_close (hμ : IsLaw μ) (X : Ω → A) (h : IsFnOf μ G F)
    {τ : ℝ} (ht : 0 < τ) {d : ℕ} (hd : Fintype.card A ≤ d)
    (hb : ∀ i j, 0 < μ i → 0 < μ j → G i = G j → ∀ x,
      |posterior μ X F i x - posterior μ X F j x| ≤ τ / Fintype.card A) :
    condEntropy μ X G ≤ condEntropy μ X F + entropyModulus d τ := by
  rw [condEntropy_mean hμ X G, condEntropy_mean hμ X F]
  have he : entropyModulus d τ = ∑ i, μ i * entropyModulus d τ := by
    rw [← sum_mul, hμ.2, one_mul]
  rw [he, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rcases (hμ.1 i).eq_or_lt with hi | hi
  · rw [← hi]; ring_nf; exact le_rfl
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (entropy_transport (posterior_law hμ X F hi)
      (posterior_law hμ X G hi) hd (posterior_close hμ X h ht hb hi)) hi.le

end B0184
