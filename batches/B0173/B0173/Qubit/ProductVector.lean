module

public import B0173.Statements.Main

@[expose] public section

namespace B0173

open Finset Matrix Function

noncomputable section

variable {n : ℕ}

def productVector (φ : Fin n → Fin 2 → ℂ) : (Fin n → Fin 2) → ℂ :=
  fun c => ∏ x, φ x (c x)

def pairUpdate (c : Fin n → Fin 2) (i j : Fin n) (a b : Fin 2) : Fin n → Fin 2 :=
  update (update c i a) j b

theorem pairUpdate_apply_left (c : Fin n → Fin 2) {i j : Fin n} (hij : i ≠ j) (a b : Fin 2) :
    pairUpdate c i j a b i = a := by
  simp [pairUpdate, update_of_ne hij]

theorem pairUpdate_apply_right (c : Fin n → Fin 2) (i j : Fin n) (a b : Fin 2) :
    pairUpdate c i j a b j = b := by
  simp [pairUpdate]

theorem pairUpdate_apply_of_ne (c : Fin n → Fin 2) {i j k : Fin n} (hki : k ≠ i) (hkj : k ≠ j)
    (a b : Fin 2) : pairUpdate c i j a b k = c k := by
  simp [pairUpdate, update_of_ne hki, update_of_ne hkj]

theorem eq_pairUpdate_iff {c c' : Fin n → Fin 2} {i j : Fin n} (hij : i ≠ j) (a b : Fin 2) :
    c' = pairUpdate c i j a b ↔ (c' i = a ∧ c' j = b) ∧ ∀ k, k ≠ i → k ≠ j → c k = c' k := by
  constructor
  · rintro rfl
    exact ⟨⟨pairUpdate_apply_left c hij a b, pairUpdate_apply_right c i j a b⟩,
      fun k hki hkj => (pairUpdate_apply_of_ne c hki hkj a b).symm⟩
  · rintro ⟨⟨ha, hb⟩, h⟩
    funext k
    by_cases hki : k = i
    · subst hki
      rw [pairUpdate_apply_left c hij, ha]
    · by_cases hkj : k = j
      · subst hkj
        rw [pairUpdate_apply_right, hb]
      · rw [pairUpdate_apply_of_ne c hki hkj, h k hki hkj]

theorem sum_pairUpdate_eq {i j : Fin n} (hij : i ≠ j) (c c' : Fin n → Fin 2)
    (G : Fin 2 → Fin 2 → ℂ) :
    ∑ a, ∑ b, (if c' = pairUpdate c i j a b then G a b else 0) =
      if ∀ k, k ≠ i → k ≠ j → c k = c' k then G (c' i) (c' j) else 0 := by
  have h1 : ∀ a b, (if c' = pairUpdate c i j a b then G a b else 0) =
      if b = c' j then (if a = c' i then
        (if ∀ k, k ≠ i → k ≠ j → c k = c' k then G (c' i) (c' j) else 0) else 0) else 0 := by
    intro a b
    by_cases ha : a = c' i
    · by_cases hb : b = c' j
      · subst ha hb
        rw [ite_eq_left rfl, ite_eq_left rfl]
        by_cases hc : ∀ k, k ≠ i → k ≠ j → c k = c' k
        · rw [ite_eq_left ((eq_pairUpdate_iff hij _ _).2 ⟨⟨rfl, rfl⟩, hc⟩), ite_eq_left hc]
        · rw [ite_eq_right (fun h => hc ((eq_pairUpdate_iff hij _ _).1 h).2), ite_eq_right hc]
      · rw [ite_eq_right hb, ite_eq_right (fun h => hb ((eq_pairUpdate_iff hij _ _).1 h).1.2.symm)]
    · rw [ite_eq_right (fun h => ha ((eq_pairUpdate_iff hij _ _).1 h).1.1.symm),
        ite_eq_right ha, ite_self]
  simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem sum_agree_eq {i j : Fin n} (hij : i ≠ j) (c : Fin n → Fin 2)
    (G : Fin 2 → Fin 2 → ℂ) :
    ∑ c' : Fin n → Fin 2, (if ∀ k, k ≠ i → k ≠ j → c k = c' k then G (c' i) (c' j) else 0) =
      ∑ a, ∑ b, G a b := by
  have h2 : ∀ a b, G a b = ∑ c', if c' = pairUpdate c i j a b then G a b else 0 :=
    fun a b => by simp
  calc ∑ c' : Fin n → Fin 2, (if ∀ k, k ≠ i → k ≠ j → c k = c' k then G (c' i) (c' j) else 0)
      = ∑ c' : Fin n → Fin 2, ∑ a, ∑ b, (if c' = pairUpdate c i j a b then G a b else 0) :=
        Finset.sum_congr rfl fun c' _ => (sum_pairUpdate_eq hij c c' G).symm
    _ = ∑ a, ∑ b, ∑ c' : Fin n → Fin 2, (if c' = pairUpdate c i j a b then G a b else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ b, G a b :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => (h2 a b).symm

theorem prod_eq_mul_mul_prod_erase (φ : Fin n → Fin 2 → ℂ) {i j : Fin n} (hij : i ≠ j)
    (c : Fin n → Fin 2) :
    ∏ x, φ x (c x) = φ i (c i) * (φ j (c j) * ∏ x ∈ (univ.erase i).erase j, φ x (c x)) := by
  rw [← Finset.mul_prod_erase univ _ (mem_univ i),
    ← Finset.mul_prod_erase (univ.erase i) _ (mem_erase.2 ⟨hij.symm, mem_univ j⟩)]

theorem mulVec_pairOperator_productVector (M : TwoQubitMatrix) (φ : Fin n → Fin 2 → ℂ)
    {i j : Fin n} (hij : i ≠ j) (c : Fin n → Fin 2) :
    (pairOperator M i j *ᵥ productVector φ) c =
      (∑ a, ∑ b, M (c i, c j) (a, b) * (φ i a * φ j b)) *
        ∏ x ∈ (univ.erase i).erase j, φ x (c x) := by
  have h : ∀ c', pairOperator M i j c c' * productVector φ c' =
      if ∀ k, k ≠ i → k ≠ j → c k = c' k then
        M (c i, c j) (c' i, c' j) * (φ i (c' i) * φ j (c' j)) *
          ∏ x ∈ (univ.erase i).erase j, φ x (c x) else 0 := by
    intro c'
    simp only [pairOperator, productVector]
    by_cases hc : ∀ k, k ≠ i → k ≠ j → c k = c' k
    · rw [ite_eq_left hc, ite_eq_left hc, prod_eq_mul_mul_prod_erase φ hij c']
      have hp : ∏ x ∈ (univ.erase i).erase j, φ x (c' x) =
          ∏ x ∈ (univ.erase i).erase j, φ x (c x) := by
        refine Finset.prod_congr rfl fun x hx => ?_
        rw [mem_erase, mem_erase] at hx
        rw [hc x hx.2.1 hx.1]
      rw [hp]
      ring
    · rw [ite_eq_right hc, ite_eq_right hc, zero_mul]
  simp only [mulVec, dotProduct]
  rw [Finset.sum_congr rfl fun c' _ => h c']
  rw [show (∑ c' : Fin n → Fin 2, if ∀ k, k ≠ i → k ≠ j → c k = c' k then
      M (c i, c j) (c' i, c' j) * (φ i (c' i) * φ j (c' j)) *
        ∏ x ∈ (univ.erase i).erase j, φ x (c x) else 0) =
      ∑ a, ∑ b, M (c i, c j) (a, b) * (φ i a * φ j b) *
        ∏ x ∈ (univ.erase i).erase j, φ x (c x) from
    sum_agree_eq hij c (fun a b => M (c i, c j) (a, b) * (φ i a * φ j b) *
      ∏ x ∈ (univ.erase i).erase j, φ x (c x))]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_mul]

def pairIndicator (g : Fin n → Fin 2 → ℂ) (i j : Fin n) (a b : Fin 2) (x : Fin n) (t : Fin 2) :
    ℂ :=
  if x = i then (if t = a then 1 else 0) else if x = j then (if t = b then 1 else 0) else g x t

theorem pairIndicator_left (g : Fin n → Fin 2 → ℂ) (i j : Fin n) (a b t : Fin 2) :
    pairIndicator g i j a b i t = if t = a then 1 else 0 := by
  simp [pairIndicator]

theorem pairIndicator_right (g : Fin n → Fin 2 → ℂ) {i j : Fin n} (hij : i ≠ j)
    (a b t : Fin 2) : pairIndicator g i j a b j t = if t = b then 1 else 0 := by
  simp [pairIndicator, hij.symm]

theorem pairIndicator_of_ne (g : Fin n → Fin 2 → ℂ) {i j x : Fin n} (hxi : x ≠ i)
    (hxj : x ≠ j) (a b t : Fin 2) : pairIndicator g i j a b x t = g x t := by
  simp [pairIndicator, hxi, hxj]

theorem sum_indicator_mul_prod_erase {i j : Fin n} (hij : i ≠ j) (g : Fin n → Fin 2 → ℂ)
    (a b : Fin 2) :
    ∑ c : Fin n → Fin 2, (if c i = a then (1 : ℂ) else 0) * ((if c j = b then 1 else 0) *
      ∏ x ∈ (univ.erase i).erase j, g x (c x)) =
        ∏ x ∈ (univ.erase i).erase j, ∑ t, g x t := by
  have hE : ∀ (f : Fin n → Fin 2 → ℂ), (∀ x, x ≠ i → x ≠ j → ∀ t, f x t = g x t) →
      ∀ c : Fin n → Fin 2,
        ∏ x ∈ (univ.erase i).erase j, f x (c x) = ∏ x ∈ (univ.erase i).erase j, g x (c x) := by
    intro f hf c
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [mem_erase, mem_erase] at hx
    exact hf x hx.2.1 hx.1 (c x)
  have h1 : ∀ c : Fin n → Fin 2, (if c i = a then (1 : ℂ) else 0) * ((if c j = b then 1 else 0) *
      ∏ x ∈ (univ.erase i).erase j, g x (c x)) = ∏ x, pairIndicator g i j a b x (c x) := by
    intro c
    rw [prod_eq_mul_mul_prod_erase _ hij c, pairIndicator_left, pairIndicator_right g hij,
      hE (pairIndicator g i j a b) (fun x hxi hxj t => pairIndicator_of_ne g hxi hxj a b t) c]
  rw [Finset.sum_congr rfl fun c _ => h1 c, ← Fintype.prod_sum,
    ← Finset.mul_prod_erase univ _ (mem_univ i),
    ← Finset.mul_prod_erase (univ.erase i) _ (mem_erase.2 ⟨hij.symm, mem_univ j⟩)]
  have h2 : ∏ x ∈ (univ.erase i).erase j, ∑ t, pairIndicator g i j a b x t =
      ∏ x ∈ (univ.erase i).erase j, ∑ t, g x t := by
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [mem_erase, mem_erase] at hx
    exact Finset.sum_congr rfl fun t _ => pairIndicator_of_ne g hx.2.1 hx.1 a b t
  simp only [pairIndicator_left, pairIndicator_right g hij, h2, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, one_mul]

theorem sum_mul_prod_erase_eq {i j : Fin n} (hij : i ≠ j) (F : Fin 2 → Fin 2 → ℂ)
    (g : Fin n → Fin 2 → ℂ) :
    ∑ c : Fin n → Fin 2, F (c i) (c j) * ∏ x ∈ (univ.erase i).erase j, g x (c x) =
      (∑ a, ∑ b, F a b) * ∏ x ∈ (univ.erase i).erase j, ∑ t, g x t := by
  have hF : ∀ c : Fin n → Fin 2, F (c i) (c j) * ∏ x ∈ (univ.erase i).erase j, g x (c x) =
      ∑ a, ∑ b, F a b * ((if c i = a then (1 : ℂ) else 0) * ((if c j = b then 1 else 0) *
        ∏ x ∈ (univ.erase i).erase j, g x (c x))) := by
    intro c
    rw [Finset.sum_eq_single (c i) (fun a _ ha => Finset.sum_eq_zero fun b _ => by
      rw [ite_eq_right (Ne.symm ha)]; ring) (by simp)]
    rw [Finset.sum_eq_single (c j)
      (fun b _ hb => by rw [ite_eq_right (Ne.symm hb)]; ring) (by simp)]
    simp
  rw [Finset.sum_congr rfl fun c _ => hF c, Finset.sum_comm]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum, sum_indicator_mul_prod_erase hij g a b]

theorem quadraticForm_pairOperator_productVector (M : TwoQubitMatrix) (φ : Fin n → Fin 2 → ℂ)
    {i j : Fin n} (hij : i ≠ j) :
    star (productVector φ) ⬝ᵥ (pairOperator M i j *ᵥ productVector φ) =
      (∑ a, ∑ b, star (φ i a * φ j b) *
        ∑ a', ∑ b', M (a, b) (a', b') * (φ i a' * φ j b')) *
        ∏ x ∈ (univ.erase i).erase j, ∑ t, star (φ x t) * φ x t := by
  have h : ∀ c : Fin n → Fin 2, star (productVector φ c) *
      (pairOperator M i j *ᵥ productVector φ) c =
        (star (φ i (c i) * φ j (c j)) *
          ∑ a', ∑ b', M (c i, c j) (a', b') * (φ i a' * φ j b')) *
        ∏ x ∈ (univ.erase i).erase j, star (φ x (c x)) * φ x (c x) := by
    intro c
    rw [mulVec_pairOperator_productVector M φ hij c]
    unfold productVector
    rw [prod_eq_mul_mul_prod_erase φ hij c]
    simp only [star_mul, star_prod, Finset.prod_mul_distrib]
    ring
  simp only [dotProduct, Pi.star_apply]
  rw [Finset.sum_congr rfl fun c _ => h c]
  exact sum_mul_prod_erase_eq hij
    (fun a b => star (φ i a * φ j b) * ∑ a', ∑ b', M (a, b) (a', b') * (φ i a' * φ j b'))
    (fun x t => star (φ x t) * φ x t)

end

end B0173
