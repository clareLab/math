module

public import B0173.Qubit.HamiltonianBounds

@[expose] public section

namespace B0173

open Finset Matrix Function
open scoped ComplexOrder

noncomputable section

variable {n : ℕ}

theorem fin_two_add_add (x a : Fin 2) : x + a + a = x := by
  fin_cases x <;> fin_cases a <;> rfl

theorem fin_two_add_eq_iff (x a : Fin 2) : x + a = a ↔ x = 0 := by
  fin_cases x <;> fin_cases a <;> decide

def pairShift (i j : Fin n) (a b : Fin 2) (c : Fin n → Fin 2) : Fin n → Fin 2 :=
  pairUpdate c i j (c i + a) (c j + b)

theorem pairShift_involutive {i j : Fin n} (hij : i ≠ j) (a b : Fin 2) :
    Involutive (pairShift i j a b) := by
  intro c
  funext k
  by_cases hki : k = i
  · subst hki
    simp only [pairShift, pairUpdate_apply_left _ hij, fin_two_add_add]
  · by_cases hkj : k = j
    · subst hkj
      simp only [pairShift, pairUpdate_apply_right, fin_two_add_add]
    · simp only [pairShift, pairUpdate_apply_of_ne _ hki hkj]

def IsPairInvariant (i j : Fin n) (g : (Fin n → Fin 2) → ℂ) : Prop :=
  ∀ c a b, g (pairUpdate c i j a b) = g c

theorem sum_ite_pair_eq {i j : Fin n} (hij : i ≠ j) {g : (Fin n → Fin 2) → ℂ}
    (hg : IsPairInvariant i j g) (a b : Fin 2) :
    ∑ c, (if c i = a ∧ c j = b then g c else 0) =
      ∑ c, (if c i = 0 ∧ c j = 0 then g c else 0) := by
  set e := (pairShift_involutive hij a b).toPerm _
  rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun c _ => ?_
  have h1 : (e c) i = c i + a := pairUpdate_apply_left _ hij _ _
  have h2 : (e c) j = c j + b := pairUpdate_apply_right _ _ _ _ _
  have h3 : g (e c) = g c := hg c _ _
  simp only [h1, h2, h3, fin_two_add_eq_iff]

theorem sum_mul_pairInvariant {i j : Fin n} (hij : i ≠ j) (h : Fin 2 → Fin 2 → ℂ)
    {g : (Fin n → Fin 2) → ℂ} (hg : IsPairInvariant i j g) :
    ∑ c, h (c i) (c j) * g c =
      (∑ a, ∑ b, h a b) * ∑ c, (if c i = 0 ∧ c j = 0 then g c else 0) := by
  have hpt : ∀ c : Fin n → Fin 2, h (c i) (c j) * g c =
      ∑ a, ∑ b, (if c i = a ∧ c j = b then h a b * g c else 0) := by
    intro c
    simp [ite_and]
  rw [sum_congr rfl fun c _ => hpt c, sum_comm, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_ite_pair_eq hij hg a b, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  split_ifs <;> simp

theorem mulVec_pairOperator_pairInvariant (M : TwoQubitMatrix) {i j : Fin n} (hij : i ≠ j)
    (x : Fin 2 × Fin 2 → ℂ) {G : (Fin n → Fin 2) → ℂ} (hG : IsPairInvariant i j G)
    (c : Fin n → Fin 2) :
    (pairOperator M i j *ᵥ fun c => x (c i, c j) * G c) c = (M *ᵥ x) (c i, c j) * G c := by
  have hterm : ∀ c', pairOperator M i j c c' * (x (c' i, c' j) * G c') =
      if ∀ k, k ≠ i → k ≠ j → c k = c' k then
        M (c i, c j) (c' i, c' j) * x (c' i, c' j) * G c else 0 := by
    intro c'
    unfold pairOperator
    by_cases hc : ∀ k, k ≠ i → k ≠ j → c k = c' k
    · rw [ite_eq_left hc, ite_eq_left hc]
      have hc' : c' = pairUpdate c i j (c' i) (c' j) :=
        (eq_pairUpdate_iff hij _ _).2 ⟨⟨rfl, rfl⟩, hc⟩
      have hGc : G c' = G c := by
        rw [hc']
        exact hG c _ _
      rw [hGc]
      ring
    · rw [ite_eq_right hc, ite_eq_right hc, zero_mul]
  rw [mulVec, dotProduct, sum_congr rfl fun c' _ => hterm c',
    sum_agree_eq hij c (fun a b => M (c i, c j) (a, b) * x (a, b) * G c)]
  rw [mulVec, dotProduct, Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_mul]

theorem dotProduct_mulVec_pairOperator_pairInvariant (M : TwoQubitMatrix) {i j : Fin n}
    (hij : i ≠ j) (x : Fin 2 × Fin 2 → ℂ) {G : (Fin n → Fin 2) → ℂ}
    (hG : IsPairInvariant i j G) :
    star (fun c => x (c i, c j) * G c) ⬝ᵥ (pairOperator M i j *ᵥ fun c => x (c i, c j) * G c) =
      (star x ⬝ᵥ (M *ᵥ x)) * ∑ c, (if c i = 0 ∧ c j = 0 then star (G c) * G c else 0) := by
  have hg : IsPairInvariant i j fun c => star (G c) * G c := fun c a b => by
    simp only [hG c a b]
  have h1 : ∀ c : Fin n → Fin 2, star (x (c i, c j) * G c) *
      (pairOperator M i j *ᵥ fun c => x (c i, c j) * G c) c =
      (star (x (c i, c j)) * (M *ᵥ x) (c i, c j)) * (star (G c) * G c) := by
    intro c
    rw [mulVec_pairOperator_pairInvariant M hij x hG c, star_mul']
    ring
  simp only [dotProduct, Pi.star_apply]
  rw [sum_congr rfl fun c _ => h1 c,
    sum_mul_pairInvariant hij (fun a b => star (x (a, b)) * (M *ᵥ x) (a, b)) hg,
    Fintype.sum_prod_type]

theorem dotProduct_mulVec_pairOperator_eq_mul (M : TwoQubitMatrix) {i j : Fin n}
    (hij : i ≠ j) {x : Fin 2 × Fin 2 → ℂ} (hx : star x ⬝ᵥ x = 1) {G : (Fin n → Fin 2) → ℂ}
    (hG : IsPairInvariant i j G) :
    star (fun c => x (c i, c j) * G c) ⬝ᵥ (pairOperator M i j *ᵥ fun c => x (c i, c j) * G c) =
      (star x ⬝ᵥ (M *ᵥ x)) *
        (star (fun c => x (c i, c j) * G c) ⬝ᵥ fun c => x (c i, c j) * G c) := by
  have h1 := dotProduct_mulVec_pairOperator_pairInvariant 1 hij x hG
  rw [pairOperator_one hij, one_mulVec, one_mulVec, hx, one_mul] at h1
  rw [dotProduct_mulVec_pairOperator_pairInvariant M hij x hG, h1]

def leftSite (t : Fin (n / 2)) : Fin n := ⟨2 * t, by have := t.isLt; omega⟩

def rightSite (t : Fin (n / 2)) : Fin n := ⟨2 * t + 1, by have := t.isLt; omega⟩

def pairBlockVector (x : Fin (n / 2) → Fin 2 × Fin 2 → ℂ) : (Fin n → Fin 2) → ℂ :=
  fun c => ∏ t : Fin (n / 2), x t (c (leftSite t), c (rightSite t))

theorem leftSite_ne_rightSite (t : Fin (n / 2)) : leftSite t ≠ rightSite t := by
  intro h
  have := Fin.mk.inj h
  omega

theorem pairBlockVector_eq_mul (x : Fin (n / 2) → Fin 2 × Fin 2 → ℂ) (t₀ : Fin (n / 2)) :
    pairBlockVector x = fun c => x t₀ (c (leftSite t₀), c (rightSite t₀)) *
      ∏ t ∈ univ.erase t₀, x t (c (leftSite t), c (rightSite t)) := by
  funext c
  exact (mul_prod_erase univ _ (mem_univ t₀)).symm

theorem isPairInvariant_prod_erase (x : Fin (n / 2) → Fin 2 × Fin 2 → ℂ) (t₀ : Fin (n / 2)) :
    IsPairInvariant (leftSite t₀) (rightSite t₀)
      fun c => ∏ t ∈ univ.erase t₀, x t (c (leftSite t), c (rightSite t)) := by
  intro c a b
  refine prod_congr rfl fun t ht => ?_
  have hne : t ≠ t₀ := ne_of_mem_erase ht
  have hv : (t : ℕ) ≠ t₀ := fun h => hne (Fin.ext h)
  have h1 : leftSite t ≠ leftSite t₀ := fun h => hv (by have := Fin.mk.inj h; omega)
  have h2 : leftSite t ≠ rightSite t₀ := fun h => by have := Fin.mk.inj h; omega
  have h3 : rightSite t ≠ leftSite t₀ := fun h => by have := Fin.mk.inj h; omega
  have h4 : rightSite t ≠ rightSite t₀ := fun h => hv (by have := Fin.mk.inj h; omega)
  rw [pairUpdate_apply_of_ne c h1 h2, pairUpdate_apply_of_ne c h3 h4]

theorem dotProduct_mulVec_pairOperator_pairBlockVector (M : TwoQubitMatrix)
    {x : Fin (n / 2) → Fin 2 × Fin 2 → ℂ} (t₀ : Fin (n / 2)) (hx : star (x t₀) ⬝ᵥ x t₀ = 1) :
    star (pairBlockVector x) ⬝ᵥ
        (pairOperator M (leftSite t₀) (rightSite t₀) *ᵥ pairBlockVector x) =
      (star (x t₀) ⬝ᵥ (M *ᵥ x t₀)) * (star (pairBlockVector x) ⬝ᵥ pairBlockVector x) := by
  rw [pairBlockVector_eq_mul x t₀]
  exact dotProduct_mulVec_pairOperator_eq_mul M (leftSite_ne_rightSite t₀) hx
    (isPairInvariant_prod_erase x t₀)

theorem exists_ne_zero_of_dotProduct_self {m : Type} [Fintype m] {v : m → ℂ}
    (hv : star v ⬝ᵥ v = 1) : ∃ k, v k ≠ 0 := by
  by_contra h
  push Not at h
  have h0 : star v ⬝ᵥ v = 0 := by simp [dotProduct, h]
  rw [h0] at hv
  exact zero_ne_one hv

def pairConfiguration (k : Fin (n / 2) → Fin 2 × Fin 2) : Fin n → Fin 2 := fun y =>
  if h : (y : ℕ) / 2 < n / 2 then
    (if (y : ℕ) % 2 = 0 then (k ⟨(y : ℕ) / 2, h⟩).1 else (k ⟨(y : ℕ) / 2, h⟩).2)
  else 0

theorem pairConfiguration_leftSite (k : Fin (n / 2) → Fin 2 × Fin 2) (t : Fin (n / 2)) :
    pairConfiguration k (leftSite t) = (k t).1 := by
  have h2 : (leftSite t : ℕ) / 2 < n / 2 := by
    show 2 * (t : ℕ) / 2 < n / 2
    have := t.isLt
    omega
  have h3 : (leftSite t : ℕ) % 2 = 0 := by
    show 2 * (t : ℕ) % 2 = 0
    omega
  have e1 : (⟨(leftSite t : ℕ) / 2, h2⟩ : Fin (n / 2)) = t :=
    Fin.ext (by show 2 * (t : ℕ) / 2 = t; omega)
  unfold pairConfiguration
  rw [dite_eq_left h2, ite_eq_left h3]
  exact congrArg (fun s => (k s).1) e1

theorem pairConfiguration_rightSite (k : Fin (n / 2) → Fin 2 × Fin 2) (t : Fin (n / 2)) :
    pairConfiguration k (rightSite t) = (k t).2 := by
  have h2 : (rightSite t : ℕ) / 2 < n / 2 := by
    show (2 * (t : ℕ) + 1) / 2 < n / 2
    have := t.isLt
    omega
  have h3 : ¬ (rightSite t : ℕ) % 2 = 0 := by
    show ¬ (2 * (t : ℕ) + 1) % 2 = 0
    omega
  have e1 : (⟨(rightSite t : ℕ) / 2, h2⟩ : Fin (n / 2)) = t :=
    Fin.ext (by show (2 * (t : ℕ) + 1) / 2 = t; omega)
  unfold pairConfiguration
  rw [dite_eq_left h2, ite_eq_right h3]
  exact congrArg (fun s => (k s).2) e1


theorem pairBlockVector_pairConfiguration (x : Fin (n / 2) → Fin 2 × Fin 2 → ℂ)
    (k : Fin (n / 2) → Fin 2 × Fin 2) :
    pairBlockVector x (pairConfiguration k) = ∏ t, x t (k t) := by
  unfold pairBlockVector
  refine prod_congr rfl fun t _ => ?_
  rw [pairConfiguration_leftSite, pairConfiguration_rightSite]

theorem pairBlockVector_ne_zero {x : Fin (n / 2) → Fin 2 × Fin 2 → ℂ}
    (hx : ∀ t, star (x t) ⬝ᵥ x t = 1) : pairBlockVector x ≠ 0 := by
  choose k hk using fun t => exists_ne_zero_of_dotProduct_self (hx t)
  intro h0
  have h1 := congrFun h0 (pairConfiguration k)
  rw [Pi.zero_apply, pairBlockVector_pairConfiguration, prod_eq_zero_iff] at h1
  obtain ⟨t, _, ht⟩ := h1
  exact hk t ht

theorem dotProduct_star_self_eq {m : Type} [Fintype m] (v : m → ℂ) :
    star v ⬝ᵥ v = ((∑ k, ‖v k‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  push_cast
  rfl

theorem sum_norm_sq_pos {m : Type} [Fintype m] {v : m → ℂ} (hv : v ≠ 0) :
    0 < ∑ k, ‖v k‖ ^ 2 := by
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra h'
    push Not at h'
    exact hv (funext h')
  have hk' : 0 < ‖v k‖ ^ 2 := by positivity
  exact lt_of_lt_of_le hk' (single_le_sum (f := fun k => ‖v k‖ ^ 2) (fun k _ => by positivity)
    (mem_univ k))

end

end B0173
