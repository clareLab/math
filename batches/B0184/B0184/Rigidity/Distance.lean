module

public import B0184.Rigidity.Posterior

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {Ω σ τ η : Type} [Fintype Ω] {μ : Ω → ℝ}

theorem given_given (hμ : ∀ ω, 0 ≤ μ ω) (H : Ω → η) (T : Ω → τ) {h : η} {t : τ}
    (hh : 0 < law μ H h) :
    given (given μ H h) T t = given μ (fun ω => (H ω, T ω)) (h, t) := by
  funext ω
  rw [given_eq, given_eq, law_given, given_eq]
  by_cases e1 : T ω = t <;> by_cases e2 : H ω = h
  · simp only [e1, e2, ↓reduceIte]
    rcases (law_nonneg hμ (fun ω => (H ω, T ω)) (h, t)).eq_or_lt with h0 | h0
    · rw [← h0]
      simp
    · field_simp
  · simp [e1, e2]
  · simp [e1, e2]
  · simp [e1, e2]

theorem posterior_given (hμ : ∀ ω, 0 ≤ μ ω) (S : Ω → σ) (T : Ω → τ) (H : Ω → η) {ω : Ω}
    (hω : 0 < μ ω) :
    posterior (given μ H (H ω)) S T ω = posterior μ S (fun ω => (H ω, T ω)) ω := by
  unfold posterior
  rw [given_given hμ H T (law_pos hμ H hω)]

theorem sum_given_tower (hμ : ∀ ω, 0 ≤ μ ω) (H : Ω → η) (φ : Ω → ℝ) :
    ∑ ω, μ ω * ∑ ω', given μ H (H ω) ω' * φ ω' = ∑ ω, μ ω * φ ω := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun ω' _ => ?_
  have e : ∀ ω, μ ω * (given μ H (H ω) ω' * φ ω') =
      (if H ω = H ω' then μ ω else 0) * (μ ω' / law μ H (H ω') * φ ω') := by
    intro ω
    rw [given_eq]
    by_cases h : H ω' = H ω
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte, Ne.symm h]
      ring
  rw [sum_congr rfl fun ω _ => e ω, ← sum_mul, ← sum_filter]
  change law μ H (H ω') * (μ ω' / law μ H (H ω') * φ ω') = μ ω' * φ ω'
  rcases (hμ ω').eq_or_lt with h0 | h0
  · rw [← h0]
    simp
  · have hl := (law_pos hμ H h0).ne'
    field_simp

theorem conditional_tv_le [Fintype σ] (hμ : IsLaw μ) (S : Ω → σ) (T : Ω → τ) (H : Ω → η) :
    2 * ∑ ω, μ ω * tv (posterior μ S (fun ω => (H ω, T ω)) ω) (posterior μ S H ω) ^ 2 ≤
      condMutualInfo μ S T H := by
  rw [← sum_given_tower hμ.1 H, ← info_expected hμ H S T, mul_sum]
  refine sum_le_sum fun ω _ => ?_
  rcases (hμ.1 ω).eq_or_lt with h0 | h0
  · rw [← h0]
    simp
  have hg := isLaw_given hμ (law_pos hμ.1 H h0)
  have hp := posterior_tv hg S T
  have hs : ∑ ω', given μ H (H ω) ω' *
      tv (posterior (given μ H (H ω)) S T ω') (law (given μ H (H ω)) S) ^ 2 =
      ∑ ω', given μ H (H ω) ω' *
        tv (posterior μ S (fun ω => (H ω, T ω)) ω') (posterior μ S H ω') ^ 2 := by
    refine sum_congr rfl fun ω' _ => ?_
    rcases (hg.1 ω').eq_or_lt with g0 | g0
    · rw [← g0, zero_mul, zero_mul]
    obtain ⟨m0, e⟩ := given_support hμ H g0
    rw [← e, posterior_given hμ.1 S T H m0]
    rfl
  rw [hs] at hp
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hp h0.le

theorem conditional_tv_le_product {A B : Type} [Fintype A] [Fintype B] (hμ : IsLaw μ)
    (X : Ω → A) (Y : Ω → B) (F : Ω → η) :
    2 * ∑ ω, μ ω * tv (posterior μ (fun ω => (X ω, Y ω)) F ω)
      (prodWeight (posterior μ X F ω) (posterior μ Y F ω)) ^ 2 ≤ condMutualInfo μ X Y F := by
  rw [← info_expected hμ F X Y, mul_sum]
  refine sum_le_sum fun ω _ => ?_
  rcases (hμ.1 ω).eq_or_lt with h0 | h0
  · rw [← h0]
    simp
  have hg := isLaw_given hμ (law_pos hμ.1 F h0)
  have hQ : IsLaw (posterior μ (fun ω => (X ω, Y ω)) F ω) := isLaw_law hg _
  have hpin := tv_le_product hQ
  have e1 : law (posterior μ (fun ω => (X ω, Y ω)) F ω) Prod.fst = posterior μ X F ω :=
    funext fun x => (law_comp_fintype _ (fun ω => (X ω, Y ω)) Prod.fst x).symm
  have e2 : law (posterior μ (fun ω => (X ω, Y ω)) F ω) Prod.snd = posterior μ Y F ω :=
    funext fun y => (law_comp_fintype _ (fun ω => (X ω, Y ω)) Prod.snd y).symm
  have e3 : M (posterior μ (fun ω => (X ω, Y ω)) F ω) = mutualInfo (given μ F (F ω)) X Y := by
    simp only [M, mutualInfo]
    rw [entropy_eq_of_law_eq hQ.1 hg.1 Prod.fst X fun x =>
        (law_comp_fintype _ (fun ω => (X ω, Y ω)) Prod.fst x).symm,
      entropy_eq_of_law_eq hQ.1 hg.1 Prod.snd Y fun y =>
        (law_comp_fintype _ (fun ω => (X ω, Y ω)) Prod.snd y).symm,
      entropy_eq_of_law_eq hQ.1 hg.1 (fun i => (i.1, i.2)) (fun ω => (X ω, Y ω)) fun p =>
        (law_comp_fintype _ (fun ω => (X ω, Y ω)) (fun i => (i.1, i.2)) p).symm]
  rw [e1, e2, e3] at hpin
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hpin h0.le

theorem mean_le_sqrt (hμ : IsLaw μ) {x : Ω → ℝ} {c : ℝ} (h : 2 * ∑ ω, μ ω * x ω ^ 2 ≤ c) :
    ∑ ω, μ ω * x ω ≤ √(c / 2) := by
  have hw := weighted_square hμ x
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))

end B0184
