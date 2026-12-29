module

public import B0185.Arrays.Distance

@[expose] public section

noncomputable section

namespace B0185

open B0184

open Finset Real Classical

variable {Ω A B U W : Type} [Fintype Ω] [Fintype A] [Fintype B]

omit [Fintype A] in
theorem given_nonneg {ν : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω) (G : Ω → W) (w : W) (p : Ω) :
    0 ≤ given ν G w p := by
  rw [given_eq]
  split_ifs
  · exact div_nonneg (hν p) (law_nonneg hν _ _)
  · exact le_rfl

theorem posterior_tv_le_error {ν : Ω → ℝ} (hν : IsLaw ν) (X Y : Ω → A) (G : Ω → W) :
    ∑ p, ν p * tv (posterior ν X G p) (posterior ν Y G p) ≤ errorProbability ν X Y := by
  have h := sum_given_tower hν.1 G (fun p => if X p ≠ Y p then (1 : ℝ) else 0)
  have e : errorProbability ν X Y = ∑ p, ν p * (if X p ≠ Y p then (1 : ℝ) else 0) := by
    unfold errorProbability
    rw [prob_eq_sum_ite]
  rw [e, ← h]
  refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hν.1 p)
  have h1 := tv_le_errorProbability (given_nonneg hν.1 G (G p)) X Y
  unfold errorProbability at h1
  rw [prob_eq_sum_ite] at h1
  exact h1

section Corrected

variable {μ : Ω → ℝ} (hμ : IsLaw μ) (Z : Ω → A × B) {Q : A × B → ℝ} (hQ : IsLaw Q)

include hμ hQ

theorem posterior_corrected_fst (F : Ω → U) (p : Ω × (A × B)) :
    posterior (corrected μ Z Q) (fun p => Z p.1) (fun p => F p.1) p = posterior μ Z F p.1 := by
  funext x
  unfold posterior
  rw [law_given, law_given]
  rw [corrected_fst hμ Z hQ (fun ω => (F ω, Z ω)), corrected_fst hμ Z hQ F]

theorem sum_corrected_fst (φ : Ω → ℝ) :
    ∑ p, corrected μ Z Q p * φ p.1 = ∑ ω, μ ω * φ ω := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun ω _ => ?_
  show ∑ y, corrected μ Z Q (ω, y) * φ ω = μ ω * φ ω
  rw [← sum_mul]
  congr 1
  have h := corrected_fst hμ Z hQ id ω
  rw [law_id, law_def, sum_filter, Fintype.sum_prod_type,
    sum_eq_single ω (fun ω' _ hω' => by simp [hω']) (by simp)] at h
  simpa using h

theorem corrected_condInfo_le (F : Ω → U) {d : ℕ} (hd : Fintype.card (A × B) ≤ d) :
    condMutualInfo (corrected μ Z Q) (fun p => p.2.1) (fun p => p.2.2) (fun p => F p.1) ≤
      entropyModulus d (∑ ω, μ ω * productDistance (posterior μ Z F ω) +
        3 * tv (law μ Z) Q) := by
  have hν := isLaw_corrected hμ Z hQ
  rw [condMutualInfo_eq_sum_M hν Prod.snd (fun p => F p.1)]
  have hpt : ∀ p, corrected μ Z Q p * M (posterior (corrected μ Z Q) Prod.snd
      (fun p => F p.1) p) ≤ corrected μ Z Q p * entropyModulus d
        (productDistance (posterior μ Z F p.1) + 3 * tv (posterior (corrected μ Z Q)
          Prod.snd (fun p => F p.1) p) (posterior μ Z F p.1)) := by
    intro p
    rcases (hν.1 p).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ h0.le
    have hn := posterior_law hν Prod.snd (fun p => F p.1) h0
    have hμp : 0 < μ p.1 := by
      by_contra hc
      have : μ p.1 = 0 := le_antisymm (not_lt.mp hc) (hμ.1 _)
      have h1 : corrected μ Z Q p = 0 := by simp [corrected, this]
      rw [h1] at h0
      exact lt_irrefl _ h0
    have ho := posterior_law hμ Z F hμp
    refine (mutualInfo_le_modulus hn hd).trans (entropyModulus_mono (tv_nonneg _ _) ?_)
    unfold productDistance
    have t1 := tv_triangle (posterior (corrected μ Z Q) Prod.snd (fun p => F p.1) p)
      (posterior μ Z F p.1)
      (prodWeight (law (posterior (corrected μ Z Q) Prod.snd (fun p => F p.1) p) Prod.fst)
        (law (posterior (corrected μ Z Q) Prod.snd (fun p => F p.1) p) Prod.snd))
    have t2 := tv_triangle (posterior μ Z F p.1)
      (prodWeight (law (posterior μ Z F p.1) Prod.fst) (law (posterior μ Z F p.1) Prod.snd))
      (prodWeight (law (posterior (corrected μ Z Q) Prod.snd (fun p => F p.1) p) Prod.fst)
        (law (posterior (corrected μ Z Q) Prod.snd (fun p => F p.1) p) Prod.snd))
    have t3 := tv_prodWeight (p := law (posterior μ Z F p.1) Prod.fst)
      (q := law (posterior μ Z F p.1) Prod.snd)
      (p' := law (posterior (corrected μ Z Q) Prod.snd (fun p => F p.1) p) Prod.fst)
      (q' := law (posterior (corrected μ Z Q) Prod.snd (fun p => F p.1) p) Prod.snd)
      (isLaw_law hn _) (isLaw_law ho _)
    have t4 := tv_fst (posterior μ Z F p.1)
      (posterior (corrected μ Z Q) Prod.snd (fun p => F p.1) p)
    have t5 := tv_snd (posterior μ Z F p.1)
      (posterior (corrected μ Z Q) Prod.snd (fun p => F p.1) p)
    have t6 := tv_comm (posterior (corrected μ Z Q) Prod.snd (fun p => F p.1) p)
      (posterior μ Z F p.1)
    linarith
  refine (sum_le_sum fun p _ => hpt p).trans ?_
  refine entropyModulus_average hν d (fun p => add_nonneg (productDistance_nonneg _)
    (mul_nonneg (by norm_num) (tv_nonneg _ _))) ?_
  have h1 := sum_corrected_fst hμ Z hQ (fun ω => productDistance (posterior μ Z F ω))
  have h2 := posterior_tv_le_error hν Prod.snd (fun p => Z p.1) (fun p => F p.1)
  have h3 := corrected_error hμ Z hQ
  have he : errorProbability (corrected μ Z Q) Prod.snd (fun p => Z p.1) =
      errorProbability (corrected μ Z Q) (fun p => Z p.1) Prod.snd := by
    unfold errorProbability
    congr 1
    ext p
    exact ne_comm
  simp only [posterior_corrected_fst hμ Z hQ F] at h2
  simp only [mul_add, sum_add_distrib]
  have e : ∑ p, corrected μ Z Q p * (3 * tv (posterior (corrected μ Z Q) Prod.snd
      (fun p => F p.1) p) (posterior μ Z F p.1)) =
      3 * ∑ p, corrected μ Z Q p * tv (posterior (corrected μ Z Q) Prod.snd
        (fun p => F p.1) p) (posterior μ Z F p.1) := by
    rw [mul_sum]
    exact sum_congr rfl fun p _ => by ring
  rw [e]
  linarith

end Corrected

end B0185
