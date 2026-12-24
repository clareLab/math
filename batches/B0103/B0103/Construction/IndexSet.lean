module

public import B0103.Construction.Value

@[expose] public section

namespace B0103

open Polynomial Finset

variable {n p : ℕ} {e r : Fin n → ℕ} {D : LiftData n}

theorem sum_eq_sum_coordSupport {M : Type*} [AddCommMonoid M] (f : Fin n → M)
    (hf : ∀ i, r i = 0 → f i = 0) : ∑ i, f i = ∑ i ∈ coordSupport r, f i := by
  rw [coordSupport, Finset.sum_filter_of_ne]
  intro i _ hi
  by_contra h
  exact hi (hf i (by omega))

namespace LiftData

def remainderOrder (D : LiftData n) (r α : Fin n → ℕ) (b : LiftStep) : ℕ :=
  ∑ i ∈ D.coordsAtDigit r b.digit, (α i - r i)

noncomputable def remainderCoefficient (D : LiftData n) (p : ℕ) (r α : Fin n → ℕ) (b : LiftStep) :
    ℤ :=
  ∏ i ∈ D.coordsAtDigit r b.digit, eval 0 (remainderCoeff p b.digit (r i) (α i))

theorem remainder_order (_hD : D.Admissible p e r) {α : Fin n → ℕ}
    (hge : ∀ i, 0 < r i → r i ≤ α i) :
    ∀ b ∈ D.steps p r α, X ^ D.remainderOrder r α b ∣ b.remainder ∧
      b.remainder.coeff (D.remainderOrder r α b) = D.remainderCoefficient p r α b := by
  intro b hb
  obtain ⟨ℓ, -, rfl⟩ := List.mem_map.1 hb
  simp only [step_remainder, remainderOrder, remainderCoefficient, step_digit]
  obtain ⟨h1, h2⟩ := X_pow_dvd_prod_coeff (D.coordsAtDigit r ℓ)
    (fun i => remainderMonomial p ℓ (r i) (α i)) (fun i => α i - r i)
    (fun i _ => X_pow_dvd_remainderMonomial ℓ (r i) (α i))
  exact ⟨h1, h2.trans (Finset.prod_congr rfl fun i hi =>
    coeff_remainderMonomial ℓ (r i) (hge i (D.mem_coordsAtDigit.1 hi).1))⟩

theorem sum_remainderOrder (hD : D.Admissible p e r) (α : Fin n → ℕ) :
    ((D.steps p r α).map (D.remainderOrder r α)).sum = ∑ i ∈ coordSupport r, (α i - r i) := by
  rw [steps, List.map_map, sum_map_range']
  simp only [Function.comp_apply, remainderOrder, step_digit, zero_add]
  exact sum_fiberwise_coordsAtDigit hD _

theorem sum_support_sub {α : Fin n → ℕ} (hα : ∀ k, r k = 0 → α k = 0)
    (hge : ∀ i, 0 < r i → r i ≤ α i) :
    ∑ i ∈ coordSupport r, (α i - r i) + ∑ i, r i = ∑ i, α i := by
  rw [sum_eq_sum_coordSupport (r := r) r (fun _ h => h),
    sum_eq_sum_coordSupport (r := r) α hα, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => Nat.sub_add_cancel (hge i (mem_coordSupport.1 hi))

theorem monomialValue_eq_zero_of_degree_lt (hp : p.Prime) (hD : D.Admissible p e r)
    {α : Fin n → ℕ} (hdeg : D.degree p r < ∑ i, α i) : D.monomialValue p r α = 0 := by
  by_cases hα : ∀ k, r k = 0 → α k = 0
  · by_cases hge : ∀ i, 0 < r i → r i ≤ α i
    · rw [monomialValue, ite_eq_left hα]
      have hdvd := X_pow_dvd_applySteps hp (D.remainderOrder r α) (D.steps p r α) 0 0 1
        (fun b hb => (remainder_order hD hge b hb).1) (by rw [pow_zero])
      apply eval_zero_eq_zero_of_X_pow_dvd _ hdvd
      have h1 := sum_support_sub hα hge
      rw [sum_remainderOrder hD, totalWeight_steps]
      rw [degree] at hdeg
      omega
    · push Not at hge
      obtain ⟨i, hi, hlt⟩ := hge
      exact monomialValue_eq_zero_of_lt hp hD hi hlt
  · rw [monomialValue, ite_eq_right hα]

theorem prod_remainderCoefficient (hD : D.Admissible p e r) (α : Fin n → ℕ) :
    ((D.steps p r α).map (D.remainderCoefficient p r α)).prod =
      ∏ i ∈ coordSupport r, eval 0 (remainderCoeff p (D.digit i) (r i) (α i)) := by
  rw [steps, List.map_map, prod_map_range']
  simp only [Function.comp_apply, remainderCoefficient, step_digit, zero_add]
  rw [← prod_fiberwise_coordsAtDigit hD]
  refine Finset.prod_congr rfl fun ℓ _ => Finset.prod_congr rfl fun i hi => ?_
  rw [(D.mem_coordsAtDigit.1 hi).2]

theorem remainderCoefficient_zmod (hp : p.Prime) (α : Fin n → ℕ) :
    (((∏ i ∈ coordSupport r, eval 0 (remainderCoeff p (D.digit i) (r i) (α i)) : ℤ)) : ZMod p) =
      if ∀ i ∈ coordSupport r, reducedExponent p (p ^ D.digit i) (α i) = r i then 1 else 0 := by
  push_cast
  rw [Finset.prod_congr rfl fun i _ => eval_zero_remainderCoeff hp (D.digit i) (r i) (α i),
    Finset.prod_boole]
  split_ifs <;> rfl

instance decidableInIndexSet (D : LiftData n) (p : ℕ) (r α : Fin n → ℕ) :
    Decidable (D.InIndexSet p r α) := by
  unfold InIndexSet
  infer_instance

theorem monomialValue_top (hp : p.Prime) (hD : D.Admissible p e r) {α : Fin n → ℕ}
    (hdeg : ∑ i, α i = D.degree p r) :
    ∃ t : ℤ, D.monomialValue p r α =
      (p : ℤ) ^ D.totalLift * (if D.InIndexSet p r α then 1 else 0) +
        (p : ℤ) ^ (D.totalLift + 1) * t := by
  by_cases hα : ∀ k, r k = 0 → α k = 0
  · by_cases hge : ∀ i, 0 < r i → r i ≤ α i
    · have h1 := sum_support_sub hα hge
      have hsum : 0 + ((D.steps p r α).map (D.remainderOrder r α)).sum =
          totalWeight p (D.steps p r α) := by
        rw [sum_remainderOrder hD, totalWeight_steps]
        rw [degree] at hdeg
        omega
      obtain ⟨t, ht⟩ := eval_zero_applySteps_X_pow hp (D.remainderOrder r α)
        (D.remainderCoefficient p r α) (D.steps p r α) 0 0 (remainder_order hD hge)
        (Or.inr ⟨rfl, tailStrictMono_steps α⟩) hsum
      rw [totalLiftCount_steps, prod_remainderCoefficient hD, pow_zero] at ht
      have hiff : (∀ b ∈ D.steps p r α,
          D.remainderOrder r α b = b.liftCount * liftWeight p b.digit) ↔
          ∀ ℓ < D.digitBound, ∑ i ∈ D.coordsAtDigit r ℓ, α i =
            ∑ i ∈ D.coordsAtDigit r ℓ, r i + D.liftCount ℓ * liftWeight p ℓ := by
        have hsplit : ∀ ℓ, ∑ i ∈ D.coordsAtDigit r ℓ, (α i - r i) + ∑ i ∈ D.coordsAtDigit r ℓ, r i =
            ∑ i ∈ D.coordsAtDigit r ℓ, α i := fun ℓ => by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i hi =>
            Nat.sub_add_cancel (hge i (D.mem_coordsAtDigit.1 hi).1)
        constructor
        · intro h ℓ hℓ
          have := h (D.step p r α ℓ) (List.mem_map.2 ⟨ℓ, List.mem_range'_1.2 ⟨by omega, by omega⟩,
            rfl⟩)
          simp only [remainderOrder, step_digit, step_liftCount] at this
          have := hsplit ℓ
          omega
        · intro h b hb
          obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.1 hb
          simp only [remainderOrder, step_digit, step_liftCount]
          have := h ℓ (by have := List.mem_range'_1.1 hℓ; omega)
          have := hsplit ℓ
          omega
      have hP := remainderCoefficient_zmod (D := D) (r := r) hp α
      set P := ∏ i ∈ coordSupport r, eval 0 (remainderCoeff p (D.digit i) (r i) (α i))
      rw [monomialValue, ite_eq_left hα, ht]
      by_cases hc : ∀ b ∈ D.steps p r α, D.remainderOrder r α b = b.liftCount * liftWeight p b.digit
      · rw [ite_eq_left ⟨rfl, hc⟩]
        by_cases hρ : ∀ i ∈ coordSupport r, reducedExponent p (p ^ D.digit i) (α i) = r i
        · rw [ite_eq_left hρ] at hP
          have hT : D.InIndexSet p r α := ⟨hα, fun i hi => hρ i (mem_coordSupport.2 hi),
            hiff.1 hc⟩
          obtain ⟨s, hs⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 P p).1 (by
            rw [hP, Int.cast_one])
          refine ⟨s + t, ?_⟩
          rw [ite_eq_left hT]
          linear_combination (p : ℤ) ^ D.totalLift * hs
        · rw [ite_eq_right hρ] at hP
          have hT : ¬ D.InIndexSet p r α := fun h => hρ fun i hi =>
            h.2.1 i (mem_coordSupport.1 hi)
          obtain ⟨s, hs⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub 0 P p).1 (by
            rw [hP, Int.cast_zero])
          refine ⟨s + t, ?_⟩
          rw [ite_eq_right hT]
          linear_combination (p : ℤ) ^ D.totalLift * hs
      · have hT : ¬ D.InIndexSet p r α := fun h => hc (hiff.2 h.2.2)
        rw [ite_eq_right (fun h => hc h.2), ite_eq_right hT]
        exact ⟨t, by ring⟩
    · push Not at hge
      obtain ⟨i, hi, hlt⟩ := hge
      refine ⟨0, ?_⟩
      have hT : ¬ D.InIndexSet p r α := by
        intro h
        have h2 := h.2.1 i hi
        rw [reducedExponent_of_lt (lt_of_lt_of_le (lt_trans hlt (hD.digit_lt i hi))
          (le_of_eq (by ring)))] at h2
        omega
      rw [monomialValue_eq_zero_of_lt hp hD hi hlt, ite_eq_right hT]
      ring
  · refine ⟨0, ?_⟩
    have hT : ¬ D.InIndexSet p r α := fun h => hα h.1
    rw [monomialValue, ite_eq_right hα, ite_eq_right hT]
    ring

end LiftData

end B0103
