module

public import B0077.Determinant.Moments
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace B0208

open Finset B0077

variable {α : Type*} [Fintype α] [DecidableEq α]

def walshCharacter (T : Finset α) (y : α → Fin 2) : ℝ :=
  ∏ q ∈ T, rademacherValue (y q)

noncomputable def walshCoefficient (h : (α → Fin 2) → ℂ) (T : Finset α) : ℂ :=
  (∑ y, h y * (walshCharacter T y : ℂ)) / 2 ^ Fintype.card α

theorem rademacherValue_mul_self (a : Fin 2) : rademacherValue a * rademacherValue a = 1 := by
  fin_cases a <;> simp [rademacherValue]

theorem walshCharacter_eq_prod_ite (T : Finset α) (y : α → Fin 2) :
    walshCharacter T y = ∏ q, if q ∈ T then rademacherValue (y q) else 1 := by
  rw [walshCharacter, Finset.prod_ite_mem, Finset.univ_inter]

theorem sum_walshCharacter_mul (A B : Finset α) :
    ∑ y : α → Fin 2, walshCharacter A y * walshCharacter B y =
      if A = B then 2 ^ Fintype.card α else 0 := by
  let f : α → Fin 2 → ℝ := fun q a =>
    (if q ∈ A then rademacherValue a else 1) * (if q ∈ B then rademacherValue a else 1)
  have key : ∀ q, ∑ a, f q a = if (q ∈ A ↔ q ∈ B) then 2 else 0 := by
    intro q
    by_cases hA : q ∈ A <;> by_cases hB : q ∈ B <;>
      simp [f, hA, hB, Fin.sum_univ_two, rademacherValue]
    norm_num
  calc ∑ y : α → Fin 2, walshCharacter A y * walshCharacter B y
      = ∑ y : α → Fin 2, ∏ q, f q (y q) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [walshCharacter_eq_prod_ite, walshCharacter_eq_prod_ite, ← Finset.prod_mul_distrib]
    _ = ∏ q, ∑ a, f q a := (Fintype.prod_sum f).symm
    _ = ∏ q, if (q ∈ A ↔ q ∈ B) then (2 : ℝ) else 0 := Finset.prod_congr rfl fun q _ => key q
    _ = if A = B then 2 ^ Fintype.card α else 0 := by
        split_ifs with h
        · subst h
          simp [Finset.card_univ]
        · obtain ⟨q, hq⟩ : ∃ q, ¬ (q ∈ A ↔ q ∈ B) := by
            by_contra hc
            exact h (Finset.ext fun q => not_not.mp (not_exists.mp hc q))
          exact Finset.prod_eq_zero (Finset.mem_univ q) (ite_eq_right hq)

theorem sum_powerset_walshCharacter_mul (y y' : α → Fin 2) :
    ∑ T ∈ (univ : Finset α).powerset, walshCharacter T y * walshCharacter T y' =
      if y = y' then 2 ^ Fintype.card α else 0 := by
  have h := Finset.prod_add (fun q => rademacherValue (y q) * rademacherValue (y' q))
    (fun _ => (1 : ℝ)) (univ : Finset α)
  simp only [Finset.prod_const_one, mul_one] at h
  have e : ∀ T : Finset α, walshCharacter T y * walshCharacter T y' =
      ∏ q ∈ T, rademacherValue (y q) * rademacherValue (y' q) := fun T => by
    rw [walshCharacter, walshCharacter, Finset.prod_mul_distrib]
  simp only [e]
  rw [← h]
  have key : ∀ q, rademacherValue (y q) * rademacherValue (y' q) + 1 =
      if y q = y' q then 2 else 0 := by
    intro q
    rcases Fin.exists_fin_two.mp ⟨y q, rfl⟩ with h0 | h0 <;>
      rcases Fin.exists_fin_two.mp ⟨y' q, rfl⟩ with h1 | h1 <;>
      simp [h0, h1, rademacherValue] <;> norm_num
  simp only [key]
  split_ifs with hy
  · subst hy
    simp [Finset.card_univ]
  · obtain ⟨q, hq⟩ : ∃ q, y q ≠ y' q := not_forall.mp fun hc => hy (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ q) (ite_eq_right hq)

theorem sum_norm_sq_walshCoefficient (h : (α → Fin 2) → ℂ) :
    ∑ T ∈ (univ : Finset α).powerset, ‖walshCoefficient h T‖ ^ 2 =
      (∑ y, ‖h y‖ ^ 2) / 2 ^ Fintype.card α := by
  have hn : (2 : ℂ) ^ Fintype.card α ≠ 0 := pow_ne_zero _ two_ne_zero
  have hc : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = (starRingEnd ℂ) z * z := fun z => by
    rw [Complex.conj_mul']
    push_cast
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  simp only [hc]
  have e : ∀ T : Finset α, (starRingEnd ℂ) (walshCoefficient h T) * walshCoefficient h T =
      (∑ y, ∑ y', (starRingEnd ℂ) (h y) * h y' *
        ((walshCharacter T y * walshCharacter T y' : ℝ) : ℂ)) /
          (2 ^ Fintype.card α * 2 ^ Fintype.card α) := by
    intro T
    simp only [walshCoefficient, map_div₀, map_sum, map_mul, map_pow, Complex.conj_ofReal,
      map_ofNat]
    rw [div_mul_div_comm, Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
    push_cast
    ring
  simp only [e]
  rw [← Finset.sum_div, Finset.sum_comm]
  have e2 : ∀ y, ∑ T ∈ (univ : Finset α).powerset, ∑ y', (starRingEnd ℂ) (h y) * h y' *
      ((walshCharacter T y * walshCharacter T y' : ℝ) : ℂ) =
      (starRingEnd ℂ) (h y) * h y * 2 ^ Fintype.card α := by
    intro y
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ← Complex.ofReal_sum, sum_powerset_walshCharacter_mul]
    rw [Finset.sum_eq_single y]
    · simp
    · intro y' _ hy'
      simp [Ne.symm hy']
    · simp
  simp only [e2]
  rw [← Finset.sum_mul]
  field_simp

theorem sum_mul_apply_eq (q₀ : α) (A : (α → Fin 2) → ℂ)
    (hA : ∀ y a, A (Function.update y q₀ a) = A y) (e : Fin 2 → ℂ) :
    ∑ y, A y * e (y q₀) = (∑ y, A y) * ((e 0 + e 1) / 2) := by
  let f : (α → Fin 2) → (α → Fin 2) := fun y => Function.update y q₀ (1 - y q₀)
  have hsub : ∀ a : Fin 2, 1 - (1 - a) = a := by decide
  have hf : Function.Involutive f := by
    intro y
    funext q
    by_cases hq : q = q₀
    · subst hq
      simp [f, hsub]
    · simp [f, Function.update_of_ne hq]
  have h1 : ∑ y, A y * e (y q₀) = ∑ y, A y * e (1 - y q₀) := by
    rw [← Equiv.sum_comp (hf.toPerm f)]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Function.Involutive.coe_toPerm, f, hA, Function.update_self]
  have h2 : ∀ a : Fin 2, e a + e (1 - a) = e 0 + e 1 := by
    intro a
    fin_cases a
    · simp
    · simp only [Fin.mk_one, sub_self]
      ring
  have h3 : 2 * ∑ y, A y * e (y q₀) = (∑ y, A y) * (e 0 + e 1) := by
    calc 2 * ∑ y, A y * e (y q₀) = ∑ y, A y * e (y q₀) + ∑ y, A y * e (1 - y q₀) := by
          rw [← h1]
          ring
      _ = ∑ y, A y * (e 0 + e 1) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← h2 (y q₀)]
          ring
      _ = (∑ y, A y) * (e 0 + e 1) := by rw [Finset.sum_mul]
  linear_combination h3 / 2

theorem sum_mul_prod_eq (N : Finset α) : ∀ (A : (α → Fin 2) → ℂ),
    (∀ y, ∀ q ∈ N, ∀ a, A (Function.update y q a) = A y) → ∀ e : α → Fin 2 → ℂ,
    ∑ y, A y * ∏ q ∈ N, e q (y q) = (∑ y, A y) * ∏ q ∈ N, (e q 0 + e q 1) / 2 := by
  refine Finset.induction_on N ?_ ?_
  · intro A _ e
    simp
  · intro q₀ N hq₀ ih A hA e
    have hA' : ∀ y, ∀ q ∈ N, ∀ a, A (Function.update y q a) * e q₀ (Function.update y q a q₀) =
        A y * e q₀ (y q₀) := by
      intro y q hq a
      have hne : q₀ ≠ q := fun h => hq₀ (h ▸ hq)
      rw [hA y q (Finset.mem_insert_of_mem hq) a, Function.update_of_ne hne]
    calc ∑ y, A y * ∏ q ∈ insert q₀ N, e q (y q)
        = ∑ y, (A y * e q₀ (y q₀)) * ∏ q ∈ N, e q (y q) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.prod_insert hq₀]
          ring
      _ = (∑ y, A y * e q₀ (y q₀)) * ∏ q ∈ N, (e q 0 + e q 1) / 2 :=
          ih (fun y => A y * e q₀ (y q₀)) hA' e
      _ = (∑ y, A y) * ∏ q ∈ insert q₀ N, (e q 0 + e q 1) / 2 := by
          rw [sum_mul_apply_eq q₀ A (fun y a => hA y q₀ (Finset.mem_insert_self _ _) a),
            Finset.prod_insert hq₀]
          ring

end B0208
