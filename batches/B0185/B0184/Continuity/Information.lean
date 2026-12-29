module

public import B0184.Continuity.Average

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {Ω A B U : Type} [Fintype Ω] [Fintype A] {μ : Ω → ℝ}

omit [Fintype A] in
theorem posterior_expectation (hμ : IsLaw μ) (X : Ω → A) (F : Ω → U) (x : A) :
    ∑ i, μ i * posterior μ X F i x = law μ X x := by
  simp only [posterior, law_given]
  rw [sum_mul_div_law hμ.1 F (fun a => law μ (fun i => (F i, X i)) (a, x))]
  exact sum_law_pair hμ.1 F X x

omit [Fintype A] in
theorem posterior_support (hμ : IsLaw μ) (X : Ω → A) (F : Ω → U) (i : Ω) (x : A)
    (h : 0 < posterior μ X F i x) : 0 < law μ X x := by
  unfold posterior at h
  rw [law_given] at h
  have hh : 0 < law μ (fun j => (F j, X j)) (F i, x) := by
    by_contra hn
    rw [le_antisymm (not_lt.mp hn) (law_nonneg hμ.1 _ _), zero_div] at h
    exact lt_irrefl _ h
  exact hh.trans_le (law_le_law hμ.1 fun _ e => (Prod.mk.inj e).2)

theorem information_divergence (hμ : IsLaw μ) (X : Ω → A) (F : Ω → U) :
    mutualInfo μ X F = ∑ i, μ i * divergence (posterior μ X F i) (law μ X) := by
  have he : ∀ i, μ i * divergence (posterior μ X F i) (law μ X) =
      -(μ i * entropy (posterior μ X F i) id) -
        ∑ x, μ i * posterior μ X F i x * log (law μ X x) := by
    intro i
    rcases (hμ.1 i).eq_or_lt with h | h
    · simp [← h]
    rw [divergence_identity (posterior_law hμ X F h) (posterior_support hμ X F i),
      mul_sub, mul_neg, mul_sum]
    simp only [mul_assoc]
  rw [sum_congr rfl fun i _ => he i, sum_sub_distrib, sum_neg_distrib,
    ← condEntropy_mean hμ X F, sum_comm]
  have hh := sum_mul_log_law (isLaw_law hμ X).1 id
  rw [show law (law μ X) id = law μ X by ext; simp [law_def, sum_filter]] at hh
  simp only [id_eq] at hh
  simp only [← sum_mul, posterior_expectation hμ X F, hh]
  rw [← Alphabet.H_id, ← Alphabet.H_law, mutualInfo, condEntropy]
  ring

theorem posterior_tv (hμ : IsLaw μ) (X : Ω → A) (F : Ω → U) :
    2 * ∑ i, μ i * tv (posterior μ X F i) (law μ X) ^ 2 ≤ mutualInfo μ X F := by
  rw [information_divergence hμ, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rcases (hμ.1 i).eq_or_lt with h | h
  · simp [← h]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (tv_le (posterior_law hμ X F h)
    (isLaw_law hμ X) (posterior_support hμ X F i)) h.le

end B0184
