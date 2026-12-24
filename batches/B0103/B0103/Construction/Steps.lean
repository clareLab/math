module

public import B0103.Cyclotomic.LiftConstant
public import B0103.Cyclotomic.ShiftOrder

@[expose] public section

namespace B0103

open Polynomial Finset

variable {p : ℕ}

noncomputable def liftIterate (p ℓ s : ℕ) : ℕ → ℤ[X] → ℤ[X]
  | 0, V => V
  | h + 1, V => liftMap p ℓ (s + h) (liftIterate p ℓ s h V)

structure LiftStep where
  digit : ℕ
  startExponent : ℕ
  liftCount : ℕ
  remainder : ℤ[X]

noncomputable def applySteps (p : ℕ) : List LiftStep → ℕ → ℤ[X] → ℤ[X]
  | [], _, acc => acc
  | b :: rest, prev, acc =>
    applySteps p rest b.digit
      (liftIterate p b.digit b.startExponent b.liftCount
        (shiftMap p (b.digit - prev) acc * b.remainder))

def lastDigit : List LiftStep → ℕ → ℕ
  | [], prev => prev
  | b :: rest, _ => lastDigit rest b.digit

def finalExponent : List LiftStep → ℕ → ℕ
  | [], C => C
  | b :: rest, C => finalExponent rest (C + b.liftCount)

def StepsCompatible : List LiftStep → ℕ → ℕ → Prop
  | [], _, _ => True
  | b :: rest, prev, C =>
    prev ≤ b.digit ∧ b.startExponent = C ∧ StepsCompatible rest b.digit (C + b.liftCount)

theorem liftIterate_add (hp : p.Prime) (ℓ s h : ℕ) (V W : ℤ[X]) :
    liftIterate p ℓ s h (V + W) = liftIterate p ℓ s h V + liftIterate p ℓ s h W := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [liftIterate, ih, liftMap_add hp]

theorem cyclotomicProduct_dvd_liftIterate (hp : p.Prime) (ℓ s h : ℕ) {V : ℤ[X]}
    (hV : cyclotomicProduct p ℓ s ∣ V) : cyclotomicProduct p ℓ (s + h) ∣ liftIterate p ℓ s h V := by
  induction h with
  | zero => exact hV
  | succ h ih =>
    rw [← add_assoc]
    exact cyclotomicProduct_dvd_liftMap hp ih

theorem applySteps_add (hp : p.Prime) (l : List LiftStep) (prev : ℕ) (V W : ℤ[X]) :
    applySteps p l prev (V + W) = applySteps p l prev V + applySteps p l prev W := by
  induction l generalizing prev V W with
  | nil => rfl
  | cons b rest ih =>
    simp only [applySteps]
    rw [shiftMap_add, add_mul, liftIterate_add hp, ih]

theorem applySteps_append (l₁ l₂ : List LiftStep) (prev : ℕ) (acc : ℤ[X]) :
    applySteps p (l₁ ++ l₂) prev acc =
      applySteps p l₂ (lastDigit l₁ prev) (applySteps p l₁ prev acc) := by
  induction l₁ generalizing prev acc with
  | nil => rfl
  | cons b rest ih => simp only [List.cons_append, applySteps, lastDigit, ih]

theorem dvd_eval_zero_applySteps (hp : p.Prime) (l : List LiftStep) :
    ∀ (prev C : ℕ) (acc : ℤ[X]), StepsCompatible l prev C → cyclotomicProduct p prev C ∣ acc →
      (p : ℤ) ^ finalExponent l C ∣ eval 0 (applySteps p l prev acc) := by
  induction l with
  | nil =>
    intro prev C acc _ hacc
    exact dvd_eval_zero_of_cyclotomicProduct_dvd hp hacc
  | cons b rest ih =>
    intro prev C acc hch hacc
    obtain ⟨hle, hstart, hrest⟩ := hch
    simp only [applySteps, finalExponent]
    apply ih _ _ _ hrest
    have h1 : cyclotomicProduct p b.digit C ∣ shiftMap p (b.digit - prev) acc := by
      have := cyclotomicProduct_dvd_shiftMap hp (m := b.digit - prev) hacc
      rwa [Nat.add_sub_cancel' hle] at this
    have h2 := cyclotomicProduct_dvd_liftIterate hp b.digit b.startExponent b.liftCount
      (hstart ▸ dvd_mul_of_dvd_left h1 b.remainder)
    rw [← hstart]
    exact h2

end B0103
