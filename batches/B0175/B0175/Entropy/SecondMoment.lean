module

public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace B0175

variable {E Q : Type*} [AddCommGroup E] [Fintype E] [AddCommGroup Q]
  [DecidableEq Q]

theorem card_fibre_eq_card_ker (ψ : E →+ Q) {q : Q} {e₀ : E} (he₀ : ψ e₀ = q) :
    (Finset.univ.filter fun e => ψ e = q).card = (Finset.univ.filter fun e => ψ e = 0).card := by
  refine Finset.card_bij (fun e _ => e - e₀) (fun e he => ?_) (fun e _ e' _ h => ?_)
    (fun e he => ⟨e + e₀, ?_, ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    rw [map_sub, he, he₀, sub_self]
  · exact sub_left_inj.mp h
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    rw [map_add, he, he₀, zero_add]
  · exact add_sub_cancel_right e e₀

theorem card_ker_mul_card_range (ψ : E →+ Q) :
    (Finset.univ.filter fun e => ψ e = 0).card * (Finset.univ.image ψ).card =
      Fintype.card E := by
  rw [← Finset.card_univ, Finset.card_eq_sum_card_image ψ Finset.univ, mul_comm,
    ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun q hq => ?_
  obtain ⟨e₀, _, he₀⟩ := Finset.mem_image.mp hq
  rw [card_fibre_eq_card_ker ψ he₀]

theorem card_fibre_mul_card_range (ψ : E →+ Q) {q : Q} (hq : q ∈ Finset.univ.image ψ) :
    ((Finset.univ.filter fun e => ψ e = q).card : ℝ) * (Finset.univ.image ψ).card =
      Fintype.card E := by
  obtain ⟨e₀, _, he₀⟩ := Finset.mem_image.mp hq
  rw [card_fibre_eq_card_ker ψ he₀]
  exact_mod_cast card_ker_mul_card_range ψ

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem sum_sq_count_sub_le (ψ : V → E →+ Q) (R : Finset Q)
    (hR : ∀ v, Finset.univ.image (ψ v) = R)
    (D : Finset (V × V)) (hD : ∀ v v', (v, v') ∉ D →
      Finset.univ.image (fun e => (ψ v e, ψ v' e)) = R ×ˢ R) (π : Q) :
    ∑ e : E, (((Finset.univ.filter fun v => ψ v e = π).card : ℝ) -
        Fintype.card V * (if π ∈ R then (R.card : ℝ)⁻¹ else 0)) ^ 2 ≤
      Fintype.card E * D.card := by
  set m : ℝ := if π ∈ R then (R.card : ℝ)⁻¹ else 0 with hm
  have hm0 : 0 ≤ m := by
    rw [hm]
    split_ifs <;> positivity
  have hm1 : m ≤ 1 := by
    rw [hm]
    split_ifs with h
    · have : (1 : ℝ) ≤ R.card := by exact_mod_cast Finset.card_pos.mpr ⟨π, h⟩
      exact inv_le_one_of_one_le₀ this
    · exact zero_le_one
  have hsingle : ∀ v, ((Finset.univ.filter fun e => ψ v e = π).card : ℝ) =
      (Fintype.card E : ℝ) * m := by
    intro v
    by_cases h : π ∈ R
    · have hR' : R.card ≠ 0 := Finset.card_ne_zero.mpr ⟨π, h⟩
      have := card_fibre_mul_card_range (ψ v) (q := π) (by rw [hR v]; exact h)
      rw [hR v] at this
      rw [hm, ← this]
      simp only [h, ↓reduceIte]
      field_simp
    · rw [hm]
      simp only [h, ↓reduceIte, mul_zero]
      rw [Nat.cast_eq_zero, Finset.card_eq_zero]
      refine Finset.filter_eq_empty_iff.mpr fun e _ he => h ?_
      rw [← hR v, ← he]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ e)
  have hpair : ∀ v v', (v, v') ∉ D →
      ((Finset.univ.filter fun e => ψ v e = π ∧ ψ v' e = π).card : ℝ) =
        (Fintype.card E : ℝ) * m ^ 2 := by
    intro v v' hvv'
    let ψ₂ : E →+ Q × Q := (ψ v).prod (ψ v')
    have himage : Finset.univ.image ψ₂ = R ×ˢ R := hD v v' hvv'
    by_cases h : π ∈ R
    · have hR' : R.card ≠ 0 := Finset.card_ne_zero.mpr ⟨π, h⟩
      have hmem : (π, π) ∈ Finset.univ.image ψ₂ := by
        rw [himage]
        exact Finset.mem_product.mpr ⟨h, h⟩
      have := card_fibre_mul_card_range ψ₂ hmem
      rw [himage, Finset.card_product] at this
      have hfilter : (Finset.univ.filter fun e => ψ v e = π ∧ ψ v' e = π) =
          Finset.univ.filter fun e => ψ₂ e = (π, π) := by
        ext e
        simp [ψ₂, Prod.ext_iff]
      rw [hfilter, hm, ← this]
      simp only [h, ↓reduceIte]
      push_cast
      field_simp
    · rw [hm]
      simp only [h, ↓reduceIte]
      have : (Finset.univ.filter fun e => ψ v e = π ∧ ψ v' e = π) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun e _ he => h ?_
        rw [← hR v, ← he.1]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ e)
      rw [this]
      simp
  have hpairle : ∀ v v',
      ((Finset.univ.filter fun e => ψ v e = π ∧ ψ v' e = π).card : ℝ) ≤
        (Fintype.card E : ℝ) * m := by
    intro v v'
    rw [← hsingle v]
    exact_mod_cast Finset.card_le_card fun e he => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact he.1
  let S : E → ℝ := fun e => ((Finset.univ.filter fun v => ψ v e = π).card : ℝ)
  have hS : ∀ e, S e = ∑ v : V, if ψ v e = π then (1 : ℝ) else 0 := by
    intro e
    simp [S, Finset.sum_boole]
  have hsum1 : ∑ e : E, S e = (Fintype.card V : ℝ) * ((Fintype.card E : ℝ) * m) := by
    simp_rw [hS]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_boole]
    rw [Finset.sum_congr rfl fun v _ => hsingle v, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  have hsum2 : ∑ e : E, S e ^ 2 ≤
      ((Fintype.card V : ℝ) * (Fintype.card V : ℝ) - D.card) * ((Fintype.card E : ℝ) * m ^ 2) +
        D.card * ((Fintype.card E : ℝ) * m) := by
    have hexp : ∑ e : E, S e ^ 2 = ∑ p : V × V,
        ((Finset.univ.filter fun e => ψ p.1 e = π ∧ ψ p.2 e = π).card : ℝ) := by
      have h1 : ∀ e, S e ^ 2 = ∑ p : V × V,
          (if ψ p.1 e = π ∧ ψ p.2 e = π then (1 : ℝ) else 0) := by
        intro e
        rw [hS, sq, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases h1 : ψ p.1 e = π <;> by_cases h2 : ψ p.2 e = π <;> simp [h1, h2]
      rw [Finset.sum_congr rfl fun e _ => h1 e, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_boole]
    rw [hexp, ← Finset.sum_compl_add_sum D]
    have h1 : ∑ p ∈ Dᶜ, ((Finset.univ.filter fun e => ψ p.1 e = π ∧ ψ p.2 e = π).card : ℝ) =
        ((Fintype.card V : ℝ) * (Fintype.card V : ℝ) - D.card) *
          ((Fintype.card E : ℝ) * m ^ 2) := by
      rw [Finset.sum_congr rfl fun p hp => hpair p.1 p.2 (Finset.mem_compl.mp hp),
        Finset.sum_const, nsmul_eq_mul, Finset.card_compl, Fintype.card_prod]
      have hDle : D.card ≤ Fintype.card V * Fintype.card V := by
        simpa [Fintype.card_prod] using Finset.card_le_univ D
      rw [Nat.cast_sub hDle, Nat.cast_mul]
    have h2 : ∑ p ∈ D, ((Finset.univ.filter fun e => ψ p.1 e = π ∧ ψ p.2 e = π).card : ℝ) ≤
        D.card * ((Fintype.card E : ℝ) * m) := by
      calc _ ≤ ∑ _p ∈ D, (Fintype.card E : ℝ) * m := Finset.sum_le_sum fun p _ => hpairle p.1 p.2
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    linarith
  have hexpand : ∑ e : E, (S e - (Fintype.card V : ℝ) * m) ^ 2 =
      ∑ e : E, S e ^ 2 - 2 * ((Fintype.card V : ℝ) * m) * ∑ e : E, S e +
        (Fintype.card E : ℝ) * ((Fintype.card V : ℝ) * m) ^ 2 := by
    rw [Finset.sum_congr rfl fun e _ => (by ring : (S e - (Fintype.card V : ℝ) * m) ^ 2 =
      S e ^ 2 - 2 * ((Fintype.card V : ℝ) * m) * S e + ((Fintype.card V : ℝ) * m) ^ 2),
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  show ∑ e : E, (S e - (Fintype.card V : ℝ) * m) ^ 2 ≤ (Fintype.card E : ℝ) * D.card
  rw [hexpand, hsum1]
  have hD0 : (0 : ℝ) ≤ D.card := Nat.cast_nonneg _
  have hN0 : (0 : ℝ) ≤ (Fintype.card E : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_nonneg (mul_nonneg hD0 hN0) (sub_nonneg.mpr hm1),
    mul_nonneg (mul_nonneg hD0 hN0) (sq_nonneg m)]

omit [AddCommGroup E] in
theorem card_large_deviation_le (f : E → ℝ) {c t : ℝ} (ht : 0 < t) :
    ((Finset.univ.filter fun e => t < |f e - c|).card : ℝ) * t ^ 2 ≤ ∑ e : E, (f e - c) ^ 2 := by
  have hle : ∀ e ∈ Finset.univ.filter fun e => t < |f e - c|, t ^ 2 ≤ (f e - c) ^ 2 := by
    intro e he
    have h := (Finset.mem_filter.mp he).2
    rw [← sq_abs (f e - c)]
    exact pow_le_pow_left₀ ht.le h.le 2
  calc ((Finset.univ.filter fun e => t < |f e - c|).card : ℝ) * t ^ 2
      = ∑ _e ∈ Finset.univ.filter fun e => t < |f e - c|, t ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ e ∈ Finset.univ.filter fun e => t < |f e - c|, (f e - c) ^ 2 := Finset.sum_le_sum hle
    _ ≤ ∑ e : E, (f e - c) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun e _ _ => sq_nonneg _

end B0175
