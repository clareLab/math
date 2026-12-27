module

public import B0167.Permanent.Labelling
public import Mathlib.GroupTheory.Perm.Support
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace B0167

open Finset Real

noncomputable section

variable {n s : ℕ}

theorem prod_field_pos {A : Fin n → Fin s → ℝ} (hA : ∀ x a, 0 < A x a) (σ : Fin n → Fin s) :
    0 < ∏ x, A x (σ x) :=
  Finset.prod_pos fun x _ => hA x (σ x)

theorem colourings_nonempty {k : Fin s → ℕ} (hk : ∑ a, k a = n) :
    (colourings (n := n) k).Nonempty := by
  subst hk
  refine ⟨fun x => (finSigmaFinEquiv.symm x).1, mem_filter.2 ⟨mem_univ _, fun a => ?_⟩⟩
  have e1 : (univ.filter fun p : (Σ i, Fin (k i)) => p.1 = a) =
      (({a} : Finset (Fin s)).sigma fun _ => univ) := by
    ext p
    simp [Finset.mem_sigma]
  have e2 : (univ.filter fun p : (Σ i, Fin (k i)) => p.1 = a).card = k a := by
    rw [e1, Finset.card_sigma, Finset.sum_singleton, Finset.card_univ, Fintype.card_fin]
  rw [← e2, ← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (finSigmaFinEquiv.symm.subtypeEquiv fun x => Iff.rfl)

theorem fieldLaw_nonneg {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ} (hA : ∀ x a, 0 < A x a)
    (σ : Fin n → Fin s) : 0 ≤ fieldLaw k A σ := by
  unfold fieldLaw
  split_ifs
  · exact div_nonneg (prod_field_pos hA σ).le
      (Finset.sum_nonneg fun τ _ => (prod_field_pos hA τ).le)
  · exact le_rfl

theorem fieldLaw_eq_zero {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ} {σ : Fin n → Fin s}
    (hσ : σ ∉ colourings k) : fieldLaw k A σ = 0 := by
  unfold fieldLaw
  rw [ite_eq_right hσ]

theorem sum_fieldLaw {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ} (hA : ∀ x a, 0 < A x a)
    (hk : ∑ a, k a = n) : ∑ σ, fieldLaw k A σ = 1 := by
  unfold fieldLaw
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun τ _ => prod_field_pos hA τ) (colourings_nonempty hk)).ne'

theorem isLaw_fieldLaw {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ} (hA : ∀ x a, 0 < A x a)
    (hk : ∑ a, k a = n) : IsLaw (fieldLaw k A) :=
  ⟨fieldLaw_nonneg hA, sum_fieldLaw hA hk⟩

theorem prod_comp_le {A : Fin n → Fin s → ℝ} {K : ℝ} (hA : ∀ x a, 1 ≤ A x a ∧ A x a ≤ K)
    (σ : Fin n → Fin s) (p : Equiv.Perm (Fin n)) :
    ∏ x, A x (σ (p x)) ≤ K ^ p.support.card * ∏ x, A x (σ x) := by
  calc ∏ x, A x (σ (p x)) ≤ ∏ x, (if x ∈ p.support then K else 1) * A x (σ x) := by
        refine Finset.prod_le_prod₀ (fun x _ => zero_le_one.trans (hA x _).1) fun x _ => ?_
        split_ifs with hx
        · have h1 := (hA x (σ (p x))).2
          have h2 := (hA x (σ x)).1
          have hK : 0 ≤ K := zero_le_one.trans ((hA x (σ x)).1.trans (hA x (σ x)).2)
          nlinarith
        · have : p x = x := by
            rw [Equiv.Perm.mem_support, not_not] at hx
            exact hx
          rw [this, one_mul]
    _ = K ^ p.support.card * ∏ x, A x (σ x) := by
        rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

theorem comp_inv_comp (σ : Fin n → Fin s) (p : Equiv.Perm (Fin n)) :
    (σ ∘ ⇑p) ∘ ⇑p⁻¹ = σ := by
  funext z
  simp

theorem comp_mem_colourings_iff {k : Fin s → ℕ} {σ : Fin n → Fin s} (p : Equiv.Perm (Fin n)) :
    σ ∘ p ∈ colourings k ↔ σ ∈ colourings k := by
  refine ⟨fun h => ?_, fun h => comp_mem_colourings h p⟩
  have h' := comp_mem_colourings h p⁻¹
  rwa [comp_inv_comp] at h'

theorem fieldLaw_comp_le {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ} {K : ℝ}
    (hA : ∀ x a, 1 ≤ A x a ∧ A x a ≤ K) (σ : Fin n → Fin s) (p : Equiv.Perm (Fin n)) :
    fieldLaw k A (σ ∘ p) ≤ K ^ p.support.card * fieldLaw k A σ := by
  have hA0 : ∀ x a, 0 < A x a := fun x a => lt_of_lt_of_le one_pos (hA x a).1
  have hZ : 0 ≤ ∑ τ ∈ colourings k, ∏ x, A x (τ x) :=
    Finset.sum_nonneg fun τ _ => (prod_field_pos hA0 τ).le
  by_cases hσ : σ ∈ colourings k
  · unfold fieldLaw
    rw [ite_eq_left (comp_mem_colourings hσ p), ite_eq_left hσ, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (prod_comp_le hA σ p) hZ
  · rw [fieldLaw_eq_zero ((comp_mem_colourings_iff p).not.2 hσ), fieldLaw_eq_zero hσ, mul_zero]

def compEquiv (p : Equiv.Perm (Fin n)) : (Fin n → Fin s) ≃ (Fin n → Fin s) :=
  ⟨fun σ => σ ∘ p, fun σ => σ ∘ ⇑p⁻¹, fun σ => comp_inv_comp σ p, fun σ => by
    funext z
    simp⟩

theorem sum_fieldLaw_le_comp {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ} {K : ℝ}
    (hA : ∀ x a, 1 ≤ A x a ∧ A x a ≤ K) (S : (Fin n → Fin s) → Prop) [DecidablePred S]
    (p : Equiv.Perm (Fin n)) :
    ∑ σ, (if S σ then fieldLaw k A σ else 0) ≤
      K ^ p.support.card * ∑ σ, (if S (σ ∘ p) then fieldLaw k A σ else 0) := by
  rw [← Equiv.sum_comp (compEquiv p), Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  show (if S (σ ∘ p) then fieldLaw k A (σ ∘ p) else 0) ≤
    K ^ p.support.card * (if S (σ ∘ p) then fieldLaw k A σ else 0)
  split_ifs
  · exact fieldLaw_comp_le hA σ p
  · rw [mul_zero]

theorem card_support_swap_le (x y : Fin n) : (Equiv.swap x y).support.card ≤ 2 := by
  by_cases h : x = y
  · rw [h, Equiv.swap_self, Equiv.Perm.support_refl, Finset.card_empty]
    omega
  · rw [Equiv.Perm.card_support_swap h]

theorem card_support_mul_le (f g : Equiv.Perm (Fin n)) :
    (f * g).support.card ≤ f.support.card + g.support.card :=
  (Finset.card_le_card (Equiv.Perm.support_mul_le f g)).trans (Finset.card_union_le _ _)

end

end B0167
