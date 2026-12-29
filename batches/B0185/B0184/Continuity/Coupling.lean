module

public import B0184.Continuity.Error
public import B0184.Continuity.Variation

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {Ω A B U : Type} [Fintype Ω] [Fintype A] {μ : Ω → ℝ}

def corrected (μ : Ω → ℝ) (X : Ω → A) (Q : A → ℝ) (z : Ω × A) :=
  μ z.1 * (transport (law μ X) Q (X z.1) z.2 / law μ X (X z.1))

variable {Q : A → ℝ} (hμ : IsLaw μ) (X : Ω → A) (hQ : IsLaw Q)

include hμ hQ

theorem corrected_fst (F : Ω → U) (x : U) :
    law (corrected μ X Q) (fun z => F z.1) x = law μ F x := by
  rw [law_def, law_def, sum_filter, sum_filter, Fintype.sum_prod_type]
  simp only [corrected]
  refine sum_congr rfl fun i _ => ?_
  by_cases e : F i = x
  · rcases (hμ.1 i).eq_or_lt with h | h
    · simp [← h]
    simp only [e, ite_true, ← mul_sum, ← sum_div, transport_row (isLaw_law hμ X) hQ,
      div_self (law_pos hμ.1 X h).ne', mul_one]
  · simp [e]

theorem corrected_snd : law (corrected μ X Q) Prod.snd = Q := by
  funext y
  have hp := isLaw_law hμ X
  rw [law_def, sum_filter, Fintype.sum_prod_type]
  simp only [sum_ite_eq', mem_univ, ite_true, corrected]
  rw [sum_mul_div_law hμ.1 X (fun x => transport (law μ X) Q x y)]
  refine Eq.trans (sum_subset (subset_univ _) ?_) (transport_col hp hQ y)
  intro x _ hx
  have e := single_le_sum (f := transport (law μ X) Q x)
    (fun j _ => transport_nonneg hp hQ x j) (mem_univ y)
  rw [transport_row hp hQ, law_eq_zero_of_notMem hμ.1 hx] at e
  exact le_antisymm e (transport_nonneg hp hQ _ _)

theorem isLaw_corrected : IsLaw (corrected μ X Q) := by
  refine ⟨fun z => mul_nonneg (hμ.1 _)
    (div_nonneg (transport_nonneg (isLaw_law hμ X) hQ _ _) (law_nonneg hμ.1 _ _)), ?_⟩
  rw [← law_sum _ Prod.snd, corrected_snd hμ X hQ, hQ.2]

theorem corrected_error :
    errorProbability (corrected μ X Q) (fun z => X z.1) Prod.snd = tv (law μ X) Q := by
  have hp := isLaw_law hμ X
  have he : ∑ z : Ω × A, (if X z.1 = z.2 then corrected μ X Q z else 0) =
      1 - tv (law μ X) Q := by
    rw [Fintype.sum_prod_type]
    simp only [sum_ite_eq, mem_univ, ite_true, corrected, transport_diag]
    rw [sum_mul_div_law hμ.1 X (commonMass (law μ X) Q), ← sum_common hp hQ]
    apply sum_subset (subset_univ _)
    intro x _ hx
    rw [commonMass, law_eq_zero_of_notMem hμ.1 hx, min_eq_left (hQ.1 _)]
  rw [errorProbability, prob, sum_filter]
  have hs : ∑ z : Ω × A, (if X z.1 ≠ z.2 then corrected μ X Q z else 0) =
      ∑ z, (corrected μ X Q z - if X z.1 = z.2 then corrected μ X Q z else 0) := by
    refine sum_congr rfl fun z _ => ?_
    by_cases h : X z.1 = z.2 <;> simp [h]
  refine Eq.trans (sum_congr rfl fun z _ => ?_) (hs.trans ?_)
  · by_cases h : X z.1 = z.2 <;> simp [h]
  rw [sum_sub_distrib, he, (isLaw_corrected hμ X hQ).2]
  ring

theorem corrected_entropy (F : Ω → U) :
    entropy (corrected μ X Q) (fun z => F z.1) = entropy μ F :=
  entropy_eq_of_law_eq (isLaw_corrected hμ X hQ).1 hμ.1 _ _ (corrected_fst hμ X hQ F)

end B0184
