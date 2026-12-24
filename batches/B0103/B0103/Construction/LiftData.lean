module

public import B0103.Construction.StepOrder
public import B0103.Cyclotomic.RemainderCongruence
public import B0103.Cyclotomic.RemainderDivisibility

@[expose] public section

namespace B0103

open Polynomial Finset

variable {n : ℕ}

structure LiftData (n : ℕ) where
  digitBound : ℕ
  startExponent : ℕ → ℕ
  liftCount : ℕ → ℕ
  digit : Fin n → ℕ

def coordSupport (r : Fin n → ℕ) : Finset (Fin n) := univ.filter fun i => 0 < r i

theorem mem_coordSupport {r : Fin n → ℕ} {i : Fin n} : i ∈ coordSupport r ↔ 0 < r i := by
  simp [coordSupport]

theorem range'_add (s m k : ℕ) :
    List.range' s (m + k) = List.range' s m ++ List.range' (s + m) k := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + k = m + k + 1 by omega, List.range'_succ, List.range'_succ, ih,
      List.cons_append, show s + 1 + m = s + (m + 1) by omega]

theorem sum_map_range' {M : Type*} [AddCommMonoid M] (f : ℕ → M) (s m : ℕ) :
    ((List.range' s m).map f).sum = ∑ j ∈ range m, f (s + j) := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    rw [List.range'_succ, List.map_cons, List.sum_cons, ih, Finset.sum_range_succ', add_zero,
      add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [show s + 1 + j = s + (j + 1) by omega]

theorem prod_map_range' {M : Type*} [CommMonoid M] (f : ℕ → M) (s m : ℕ) :
    ((List.range' s m).map f).prod = ∏ j ∈ range m, f (s + j) := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    rw [List.range'_succ, List.map_cons, List.prod_cons, ih, Finset.prod_range_succ', add_zero,
      mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun j _ => by rw [show s + 1 + j = s + (j + 1) by omega]

theorem X_pow_dvd_prod_coeff {ι : Type*} [DecidableEq ι] (s : Finset ι) (F : ι → ℤ[X])
    (a : ι → ℕ) (h : ∀ i ∈ s, X ^ a i ∣ F i) :
    X ^ (∑ i ∈ s, a i) ∣ ∏ i ∈ s, F i ∧
      (∏ i ∈ s, F i).coeff (∑ i ∈ s, a i) = ∏ i ∈ s, (F i).coeff (a i) := by
  revert h
  refine Finset.induction_on s (fun _ => by simp) ?_
  intro j s hj ih h
  rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.prod_insert hj]
  obtain ⟨h1, h2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
  obtain ⟨h3, h4⟩ := X_pow_dvd_mul_coeff (h j (Finset.mem_insert_self j s)) h1
  exact ⟨h3, by rw [h4, h2]⟩

section Steps

variable {p : ℕ}

theorem liftIterate_zero_right (hp : p.Prime) (ℓ s h : ℕ) : liftIterate p ℓ s h 0 = 0 := by
  have := liftIterate_add hp ℓ s h 0 0
  rw [add_zero] at this
  simpa using this

theorem applySteps_zero_right (hp : p.Prime) (l : List LiftStep) (prev : ℕ) :
    applySteps p l prev 0 = 0 :=
  map_zero (applyStepsHom hp l prev)

theorem applySteps_append_cons (l₁ l₂ : List LiftStep) (b : LiftStep) (prev : ℕ)
    (acc : ℤ[X]) :
    applySteps p (l₁ ++ b :: l₂) prev acc =
      applySteps p l₂ b.digit (liftIterate p b.digit b.startExponent b.liftCount
        (shiftMap p (b.digit - lastDigit l₁ prev) (applySteps p l₁ prev acc) * b.remainder)) := by
  rw [applySteps_append]
  rfl

noncomputable def tailMap (hp : p.Prime) (l : List LiftStep) (ℓ C h : ℕ) (S : ℤ[X]) :
    ℤ[X] →+ ℤ where
  toFun Θ := eval 0 (applySteps p l ℓ (liftIterate p ℓ C h (S * Θ)))
  map_zero' := by
    rw [mul_zero, liftIterate_zero_right hp, applySteps_zero_right hp, eval_zero]
  map_add' Θ Θ' := by
    rw [mul_add, liftIterate_add hp, applySteps_add hp, eval_add]

theorem tailMap_apply (hp : p.Prime) (l : List LiftStep) (ℓ C h : ℕ) (S Θ : ℤ[X]) :
    tailMap hp l ℓ C h S Θ = eval 0 (applySteps p l ℓ (liftIterate p ℓ C h (S * Θ))) := rfl

theorem dvd_tailMap (hp : p.Prime) {l : List LiftStep} {ℓ C h : ℕ} (S : ℤ[X]) {Θ : ℤ[X]}
    (hl : StepsCompatible l ℓ (C + h)) (hΘ : cyclotomicProduct p ℓ C ∣ Θ) :
    (p : ℤ) ^ finalExponent l (C + h) ∣ tailMap hp l ℓ C h S Θ :=
  dvd_eval_zero_applySteps hp l ℓ (C + h) _ hl
    (cyclotomicProduct_dvd_liftIterate hp ℓ C h (dvd_mul_of_dvd_right hΘ S))

end Steps

namespace LiftData

variable (D : LiftData n)

def coordsAtDigit (r : Fin n → ℕ) (ℓ : ℕ) : Finset (Fin n) :=
  (coordSupport r).filter fun i => D.digit i = ℓ

theorem mem_coordsAtDigit {r : Fin n → ℕ} {ℓ : ℕ} {i : Fin n} :
    i ∈ D.coordsAtDigit r ℓ ↔ 0 < r i ∧ D.digit i = ℓ := by
  simp [coordsAtDigit, coordSupport]

structure Admissible (p : ℕ) (e r : Fin n → ℕ) : Prop where
  startExponent_succ : ∀ ℓ, D.startExponent (ℓ + 1) = D.startExponent ℓ + D.liftCount ℓ
  one_le_startExponent : 1 ≤ D.startExponent 0
  digit_lt_digitBound : ∀ i, 0 < r i → D.digit i < D.digitBound
  digit_lt : ∀ i, 0 < r i → r i < p ^ (D.digit i + 1)
  digit_add_startExponent_le : ∀ i, 0 < r i → D.digit i + D.startExponent (D.digit i) ≤ e i

noncomputable def step (p : ℕ) (r α : Fin n → ℕ) (ℓ : ℕ) : LiftStep :=
  ⟨ℓ, D.startExponent ℓ, D.liftCount ℓ,
    ∏ i ∈ D.coordsAtDigit r ℓ, remainderMonomial p ℓ (r i) (α i)⟩

@[simp] theorem step_digit (p : ℕ) (r α : Fin n → ℕ) (ℓ : ℕ) : (D.step p r α ℓ).digit = ℓ := rfl

@[simp] theorem step_startExponent (p : ℕ) (r α : Fin n → ℕ) (ℓ : ℕ) :
    (D.step p r α ℓ).startExponent = D.startExponent ℓ := rfl

@[simp] theorem step_liftCount (p : ℕ) (r α : Fin n → ℕ) (ℓ : ℕ) :
    (D.step p r α ℓ).liftCount = D.liftCount ℓ := rfl

@[simp] theorem step_remainder (p : ℕ) (r α : Fin n → ℕ) (ℓ : ℕ) :
    (D.step p r α ℓ).remainder = ∏ i ∈ D.coordsAtDigit r ℓ, remainderMonomial p ℓ (r i) (α i) := rfl

noncomputable def steps (p : ℕ) (r α : Fin n → ℕ) : List LiftStep :=
  (List.range' 0 D.digitBound).map (D.step p r α)

noncomputable def monomialValue (p : ℕ) (r α : Fin n → ℕ) : ℤ :=
  if ∀ i, r i = 0 → α i = 0 then eval 0 (applySteps p (D.steps p r α) 0 1) else 0

def totalLift : ℕ := ∑ ℓ ∈ range D.digitBound, D.liftCount ℓ

def degree (p : ℕ) (r : Fin n → ℕ) : ℕ :=
  ∑ i, r i + ∑ ℓ ∈ range D.digitBound, D.liftCount ℓ * liftWeight p ℓ

def InIndexSet (p : ℕ) (r α : Fin n → ℕ) : Prop :=
  (∀ i, r i = 0 → α i = 0) ∧
    (∀ i, 0 < r i → reducedExponent p (p ^ D.digit i) (α i) = r i) ∧
    ∀ ℓ < D.digitBound, ∑ i ∈ D.coordsAtDigit r ℓ, α i =
      ∑ i ∈ D.coordsAtDigit r ℓ, r i + D.liftCount ℓ * liftWeight p ℓ

noncomputable def prefixSteps (p : ℕ) (r α : Fin n → ℕ) (ℓ : ℕ) : List LiftStep :=
  (List.range' 0 ℓ).map (D.step p r α)

noncomputable def suffixSteps (p : ℕ) (r α : Fin n → ℕ) (ℓ : ℕ) : List LiftStep :=
  (List.range' (ℓ + 1) (D.digitBound - ℓ - 1)).map (D.step p r α)

noncomputable def prefixValue (p : ℕ) (r α : Fin n → ℕ) (ℓ : ℕ) : ℤ[X] :=
  shiftMap p (ℓ - lastDigit (D.prefixSteps p r α ℓ) 0) (applySteps p (D.prefixSteps p r α ℓ) 0 1)

variable {D}

section Lists

variable {p : ℕ} {e r : Fin n → ℕ}

theorem stepsCompatible_steps (hD : D.Admissible p e r) (α : Fin n → ℕ) :
    ∀ (m s prev : ℕ), prev ≤ s →
      StepsCompatible ((List.range' s m).map (D.step p r α)) prev (D.startExponent s) := by
  intro m
  induction m with
  | zero => intros; trivial
  | succ m ih =>
    intro s prev hs
    rw [List.range'_succ, List.map_cons]
    refine ⟨hs, rfl, ?_⟩
    simp only [step_digit, step_liftCount]
    rw [← hD.startExponent_succ s]
    exact ih (s + 1) s (by omega)

theorem finalExponent_steps (hD : D.Admissible p e r) (α : Fin n → ℕ) :
    ∀ (m s : ℕ), finalExponent ((List.range' s m).map (D.step p r α)) (D.startExponent s) =
      D.startExponent (s + m) := by
  intro m
  induction m with
  | zero => intro s; rfl
  | succ m ih =>
    intro s
    rw [List.range'_succ, List.map_cons, finalExponent]
    simp only [step_liftCount]
    rw [← hD.startExponent_succ s, ih (s + 1), show s + 1 + m = s + (m + 1) by omega]

theorem digitsStrictMono_steps (α : Fin n → ℕ) :
    ∀ (m s prev : ℕ), prev < s →
      DigitsStrictMono ((List.range' s m).map (D.step p r α)) prev := by
  intro m
  induction m with
  | zero => intros; trivial
  | succ m ih =>
    intro s prev hs
    rw [List.range'_succ, List.map_cons]
    exact ⟨hs, ih (s + 1) s (by omega)⟩

theorem tailStrictMono_steps (α : Fin n → ℕ) : TailStrictMono (D.steps p r α) := by
  rcases h : D.digitBound with _ | m
  · simp [steps, h, TailStrictMono]
  · rw [steps, h, List.range'_succ, List.map_cons]
    exact digitsStrictMono_steps α m 1 0 (by omega)

theorem steps_split (α : Fin n → ℕ) {ℓ : ℕ} (hℓ : ℓ < D.digitBound) :
    D.steps p r α = (List.range' 0 ℓ).map (D.step p r α) ++
      D.step p r α ℓ :: (List.range' (ℓ + 1) (D.digitBound - ℓ - 1)).map (D.step p r α) := by
  rw [steps, show D.digitBound = ℓ + ((D.digitBound - ℓ - 1) + 1) by omega, range'_add,
    List.range'_succ, List.map_append, List.map_cons, zero_add,
    show ℓ + (D.digitBound - ℓ - 1 + 1) - ℓ - 1 = D.digitBound - ℓ - 1 by omega]

theorem totalLiftCount_steps (α : Fin n → ℕ) : totalLiftCount (D.steps p r α) = D.totalLift := by
  rw [totalLiftCount, steps, List.map_map, sum_map_range', totalLift]
  simp

theorem totalWeight_steps (α : Fin n → ℕ) :
    totalWeight p (D.steps p r α) = ∑ ℓ ∈ range D.digitBound, D.liftCount ℓ * liftWeight p ℓ := by
  rw [totalWeight, steps, List.map_map, sum_map_range']
  simp

theorem startExponent_mono (hD : D.Admissible p e r) {ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ') :
    D.startExponent ℓ ≤ D.startExponent ℓ' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [hD.startExponent_succ]; omega

theorem startExponent_eq_add_sum (hD : D.Admissible p e r) (m : ℕ) :
    D.startExponent m = D.startExponent 0 + ∑ ℓ ∈ range m, D.liftCount ℓ := by
  induction m with
  | zero => simp
  | succ m ih => rw [hD.startExponent_succ, ih, Finset.sum_range_succ, add_assoc]

theorem startExponent_digitBound (hD : D.Admissible p e r) :
    D.startExponent D.digitBound = D.startExponent 0 + D.totalLift :=
  startExponent_eq_add_sum hD D.digitBound

end Lists

end LiftData

end B0103
