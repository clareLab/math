module

public import B0173.Qubit.SiteOperatorAlgebra
public import Mathlib.Algebra.Star.BigOperators

@[expose] public section

namespace B0173

open Finset Matrix Function
open scoped ComplexOrder Kronecker

noncomputable section

variable {n : ℕ}

def productOperator (W : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  fun c c' => ∏ x, W x (c x) (c' x)

theorem sum_prod_eq_prod_sum (g : Fin n → Fin 2 → ℂ) :
    ∑ c : Fin n → Fin 2, ∏ x, g x (c x) = ∏ x, ∑ t, g x t := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem productOperator_mul (W W' : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    productOperator W * productOperator W' = productOperator (fun x => W x * W' x) := by
  ext c c''
  simp only [Matrix.mul_apply, productOperator]
  simp_rw [← Finset.prod_mul_distrib]
  exact sum_prod_eq_prod_sum (fun x t => W x (c x) t * W' x t (c'' x))

theorem conjTranspose_productOperator (W : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (productOperator W)ᴴ = productOperator (fun x => (W x)ᴴ) := by
  ext c c'
  simp only [conjTranspose_apply, productOperator, star_prod]

theorem productOperator_one : productOperator (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
    1 := by
  ext c c'
  simp only [productOperator, Matrix.one_apply, Fintype.prod_boole]
  by_cases h : c = c'
  · rw [ite_eq_left (fun x => by rw [h]), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (funext h')), ite_eq_right h]

theorem productOperator_unitary {W : Fin n → Matrix (Fin 2) (Fin 2) ℂ}
    (hW : ∀ x, (W x)ᴴ * W x = 1) : (productOperator W)ᴴ * productOperator W = 1 := by
  rw [conjTranspose_productOperator, productOperator_mul]
  simp only [hW]
  exact productOperator_one

theorem productOperator_unitary' {W : Fin n → Matrix (Fin 2) (Fin 2) ℂ}
    (hW : ∀ x, W x * (W x)ᴴ = 1) : productOperator W * (productOperator W)ᴴ = 1 := by
  rw [conjTranspose_productOperator, productOperator_mul]
  simp only [hW]
  exact productOperator_one

theorem sum_agree_pairUpdate {i j : Fin n} (hij : i ≠ j) (c : Fin n → Fin 2)
    (F : (Fin n → Fin 2) → ℂ) :
    ∑ c', (if ∀ k, k ≠ i → k ≠ j → c k = c' k then F c' else 0) =
      ∑ a, ∑ b, F (pairUpdate c i j a b) := by
  have h : ∀ c' : Fin n → Fin 2, (if ∀ k, k ≠ i → k ≠ j → c k = c' k then F c' else 0) =
      ∑ a, ∑ b, (if c' = pairUpdate c i j a b then F (pairUpdate c i j a b) else 0) := by
    intro c'
    rw [sum_pairUpdate_eq hij c c' (fun a b => F (pairUpdate c i j a b))]
    by_cases hc : ∀ k, k ≠ i → k ≠ j → c k = c' k
    · rw [ite_eq_left hc, ite_eq_left hc, ← (eq_pairUpdate_iff hij _ _).2 ⟨⟨rfl, rfl⟩, hc⟩]
    · rw [ite_eq_right hc, ite_eq_right hc]
  rw [Finset.sum_congr rfl fun c' _ => h c', Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem agree_comm {c c' : Fin n → Fin 2} {i j : Fin n} :
    (∀ k, k ≠ i → k ≠ j → c k = c' k) ↔ ∀ k, k ≠ i → k ≠ j → c' k = c k :=
  ⟨fun h k hi hj => (h k hi hj).symm, fun h k hi hj => (h k hi hj).symm⟩

theorem mul_pairOperator_apply (X : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (N : TwoQubitMatrix) {i j : Fin n} (hij : i ≠ j) (c c'' : Fin n → Fin 2) :
    (X * pairOperator N i j) c c'' =
      ∑ a, ∑ b, X c (pairUpdate c'' i j a b) * N (a, b) (c'' i, c'' j) := by
  rw [Matrix.mul_apply]
  have h : ∀ c', X c c' * pairOperator N i j c' c'' =
      if ∀ k, k ≠ i → k ≠ j → c'' k = c' k then X c c' * N (c' i, c' j) (c'' i, c'' j)
        else 0 := by
    intro c'
    simp only [pairOperator]
    by_cases hc : ∀ k, k ≠ i → k ≠ j → c' k = c'' k
    · rw [ite_eq_left hc, ite_eq_left (agree_comm.1 hc)]
    · rw [ite_eq_right hc, ite_eq_right (fun h' => hc (agree_comm.1 h')), mul_zero]
  rw [Finset.sum_congr rfl fun c' _ => h c',
    sum_agree_pairUpdate hij c'' (fun c' => X c c' * N (c' i, c' j) (c'' i, c'' j))]
  simp only [pairUpdate_apply_left _ hij, pairUpdate_apply_right]

theorem pairOperator_mul_apply (X : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (N : TwoQubitMatrix) {i j : Fin n} (hij : i ≠ j) (c c'' : Fin n → Fin 2) :
    (pairOperator N i j * X) c c'' =
      ∑ a, ∑ b, N (c i, c j) (a, b) * X (pairUpdate c i j a b) c'' := by
  rw [Matrix.mul_apply]
  have h : ∀ c', pairOperator N i j c c' * X c' c'' =
      if ∀ k, k ≠ i → k ≠ j → c k = c' k then N (c i, c j) (c' i, c' j) * X c' c''
        else 0 := by
    intro c'
    simp only [pairOperator]
    by_cases hc : ∀ k, k ≠ i → k ≠ j → c k = c' k
    · rw [ite_eq_left hc, ite_eq_left hc]
    · rw [ite_eq_right hc, ite_eq_right hc, zero_mul]
  rw [Finset.sum_congr rfl fun c' _ => h c',
    sum_agree_pairUpdate hij c (fun c' => N (c i, c j) (c' i, c' j) * X c' c'')]
  simp only [pairUpdate_apply_left _ hij, pairUpdate_apply_right]

theorem pairOperator_mul_pairOperator (A B : TwoQubitMatrix) {i j : Fin n} (hij : i ≠ j) :
    pairOperator A i j * pairOperator B i j = pairOperator (A * B) i j := by
  ext c c''
  rw [pairOperator_mul_apply _ _ hij]
  by_cases hc : ∀ k, k ≠ i → k ≠ j → c k = c'' k
  · have h1 : ∀ a b, pairOperator B i j (pairUpdate c i j a b) c'' = B (a, b) (c'' i, c'' j) := by
      intro a b
      have : ∀ k, k ≠ i → k ≠ j → pairUpdate c i j a b k = c'' k := fun k hi hj => by
        rw [pairUpdate_apply_of_ne c hi hj, hc k hi hj]
      simp only [pairOperator, ite_eq_left this, pairUpdate_apply_left _ hij,
          pairUpdate_apply_right]
    simp only [h1]
    simp only [pairOperator, ite_eq_left hc, Matrix.mul_apply, Fintype.sum_prod_type]
  · have h1 : ∀ a b, pairOperator B i j (pairUpdate c i j a b) c'' = 0 := by
      intro a b
      have : ¬ ∀ k, k ≠ i → k ≠ j → pairUpdate c i j a b k = c'' k := fun h' => hc fun k hi hj => by
        rw [← h' k hi hj, pairUpdate_apply_of_ne c hi hj]
      simp only [pairOperator, ite_eq_right this]
    simp only [h1, mul_zero, Finset.sum_const_zero]
    simp only [pairOperator, ite_eq_right hc]

theorem conjTranspose_pairOperator (A : TwoQubitMatrix) (i j : Fin n) :
    (pairOperator A i j)ᴴ = pairOperator Aᴴ i j := by
  ext c c'
  rw [conjTranspose_apply]
  simp only [pairOperator]
  by_cases h : ∀ k, k ≠ i → k ≠ j → c k = c' k
  · rw [ite_eq_left (agree_comm.1 h), ite_eq_left h, conjTranspose_apply]
  · rw [ite_eq_right (fun h' => h (agree_comm.1 h')), ite_eq_right h, star_zero]

def outsidePair (W : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin n) :
    Fin n → Matrix (Fin 2) (Fin 2) ℂ :=
  fun x => if x = i ∨ x = j then 1 else W x

def insidePair (W : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin n) :
    Fin n → Matrix (Fin 2) (Fin 2) ℂ :=
  fun x => if x = i ∨ x = j then W x else 1

theorem prod_erase_pair (g : Fin n → ℂ) {i j : Fin n} (hij : i ≠ j) :
    ∏ x, g x = g i * (g j * ∏ x ∈ (univ.erase i).erase j, g x) := by
  rw [← Finset.mul_prod_erase univ _ (mem_univ i),
    ← Finset.mul_prod_erase (univ.erase i) _ (mem_erase.2 ⟨hij.symm, mem_univ j⟩)]

theorem mem_erase_pair {i j x : Fin n} : x ∈ (univ.erase i).erase j ↔ x ≠ i ∧ x ≠ j := by
  simp only [mem_erase, mem_univ, and_true]
  exact and_comm

theorem productOperator_insidePair (W : Fin n → Matrix (Fin 2) (Fin 2) ℂ) {i j : Fin n}
    (hij : i ≠ j) : productOperator (insidePair W i j) = pairOperator (W i ⊗ₖ W j) i j := by
  ext c c'
  simp only [productOperator, pairOperator, kronecker_apply]
  rw [prod_erase_pair _ hij]
  have hi : insidePair W i j i = W i := ite_eq_left (Or.inl rfl)
  have hj : insidePair W i j j = W j := ite_eq_left (Or.inr rfl)
  have hx : ∏ x ∈ (univ.erase i).erase j, insidePair W i j x (c x) (c' x) =
      ∏ x ∈ (univ.erase i).erase j, (if c x = c' x then 1 else 0) := by
    refine Finset.prod_congr rfl fun x hx => ?_
    obtain ⟨hxi, hxj⟩ := mem_erase_pair.1 hx
    simp only [insidePair, ite_eq_right (not_or.2 ⟨hxi, hxj⟩), Matrix.one_apply]
  rw [hi, hj, hx, Finset.prod_boole]
  by_cases h : ∀ k, k ≠ i → k ≠ j → c k = c' k
  · rw [ite_eq_left (fun x hx => h x (mem_erase_pair.1 hx).1 (mem_erase_pair.1 hx).2),
      ite_eq_left h,
      mul_one]
  · rw [ite_eq_right (fun h' => h fun k hi hj => h' k (mem_erase_pair.2 ⟨hi, hj⟩)), ite_eq_right h,
      mul_zero, mul_zero]

theorem productOperator_eq_mul (W : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin n) :
    productOperator W =
      productOperator (insidePair W i j) * productOperator (outsidePair W i j) := by
  rw [productOperator_mul]
  congr 1
  funext x
  simp only [insidePair, outsidePair]
  split_ifs <;> simp

theorem productOperator_outsidePair_apply (W : Fin n → Matrix (Fin 2) (Fin 2) ℂ) {i j : Fin n}
    (hij : i ≠ j) (c c' : Fin n → Fin 2) :
    productOperator (outsidePair W i j) c c' =
      (if c i = c' i ∧ c j = c' j then 1 else 0) *
        ∏ x ∈ (univ.erase i).erase j, W x (c x) (c' x) := by
  simp only [productOperator]
  rw [prod_erase_pair _ hij]
  have hi : outsidePair W i j i = 1 := ite_eq_left (Or.inl rfl)
  have hj : outsidePair W i j j = 1 := ite_eq_left (Or.inr rfl)
  have hx : ∏ x ∈ (univ.erase i).erase j, outsidePair W i j x (c x) (c' x) =
      ∏ x ∈ (univ.erase i).erase j, W x (c x) (c' x) := by
    refine Finset.prod_congr rfl fun x hx => ?_
    obtain ⟨hxi, hxj⟩ := mem_erase_pair.1 hx
    simp only [outsidePair, ite_eq_right (not_or.2 ⟨hxi, hxj⟩)]
  rw [hi, hj, hx, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp_all

theorem prod_erase_pair_pairUpdate (W : Fin n → Matrix (Fin 2) (Fin 2) ℂ) {i j : Fin n}
    (c c' : Fin n → Fin 2) (a b : Fin 2) :
    ∏ x ∈ (univ.erase i).erase j, W x (c x) (pairUpdate c' i j a b x) =
      ∏ x ∈ (univ.erase i).erase j, W x (c x) (c' x) :=
  Finset.prod_congr rfl fun x hx => by
    rw [pairUpdate_apply_of_ne c' (mem_erase_pair.1 hx).1 (mem_erase_pair.1 hx).2]

theorem prod_erase_pair_pairUpdate_left (W : Fin n → Matrix (Fin 2) (Fin 2) ℂ) {i j : Fin n}
    (c c' : Fin n → Fin 2) (a b : Fin 2) :
    ∏ x ∈ (univ.erase i).erase j, W x (pairUpdate c i j a b x) (c' x) =
      ∏ x ∈ (univ.erase i).erase j, W x (c x) (c' x) :=
  Finset.prod_congr rfl fun x hx => by
    rw [pairUpdate_apply_of_ne c (mem_erase_pair.1 hx).1 (mem_erase_pair.1 hx).2]

theorem sum_sum_ite_mul (x y : Fin 2) (G : Fin 2 → Fin 2 → ℂ) :
    ∑ a, ∑ b, (if x = a ∧ y = b then (1 : ℂ) else 0) * G a b = G x y := by
  simp only [Fin.sum_univ_two]
  fin_cases x <;> fin_cases y <;> simp

theorem sum_sum_mul_ite (x y : Fin 2) (G : Fin 2 → Fin 2 → ℂ) :
    ∑ a, ∑ b, G a b * (if a = x ∧ b = y then (1 : ℂ) else 0) = G x y := by
  simp only [Fin.sum_univ_two]
  fin_cases x <;> fin_cases y <;> simp

theorem productOperator_outsidePair_mul_apply (W : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (N : TwoQubitMatrix) {i j : Fin n} (hij : i ≠ j) (c c'' : Fin n → Fin 2) :
    (productOperator (outsidePair W i j) * pairOperator N i j) c c'' =
      N (c i, c j) (c'' i, c'' j) * ∏ x ∈ (univ.erase i).erase j, W x (c x) (c'' x) := by
  rw [mul_pairOperator_apply _ _ hij]
  have h : ∀ a b, productOperator (outsidePair W i j) c (pairUpdate c'' i j a b) *
      N (a, b) (c'' i, c'' j) = (if c i = a ∧ c j = b then (1 : ℂ) else 0) *
        (N (a, b) (c'' i, c'' j) * ∏ x ∈ (univ.erase i).erase j, W x (c x) (c'' x)) := by
    intro a b
    rw [productOperator_outsidePair_apply W hij, pairUpdate_apply_left _ hij,
      pairUpdate_apply_right, prod_erase_pair_pairUpdate]
    ring
  simp only [h]
  exact sum_sum_ite_mul (c i) (c j)
    (fun a b => N (a, b) (c'' i, c'' j) * ∏ x ∈ (univ.erase i).erase j, W x (c x) (c'' x))

theorem pairOperator_mul_productOperator_outsidePair_apply (W : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (N : TwoQubitMatrix) {i j : Fin n} (hij : i ≠ j) (c c'' : Fin n → Fin 2) :
    (pairOperator N i j * productOperator (outsidePair W i j)) c c'' =
      N (c i, c j) (c'' i, c'' j) * ∏ x ∈ (univ.erase i).erase j, W x (c x) (c'' x) := by
  rw [pairOperator_mul_apply _ _ hij]
  have h : ∀ a b, N (c i, c j) (a, b) *
      productOperator (outsidePair W i j) (pairUpdate c i j a b) c'' =
        (N (c i, c j) (a, b) * ∏ x ∈ (univ.erase i).erase j, W x (c x) (c'' x)) *
          (if a = c'' i ∧ b = c'' j then (1 : ℂ) else 0) := by
    intro a b
    rw [productOperator_outsidePair_apply W hij, pairUpdate_apply_left _ hij,
      pairUpdate_apply_right, prod_erase_pair_pairUpdate_left]
    ring
  simp only [h]
  exact sum_sum_mul_ite (c'' i) (c'' j)
    (fun a b => N (c i, c j) (a, b) * ∏ x ∈ (univ.erase i).erase j, W x (c x) (c'' x))

theorem productOperator_outsidePair_commute (W : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (N : TwoQubitMatrix) {i j : Fin n} (hij : i ≠ j) :
    productOperator (outsidePair W i j) * pairOperator N i j =
      pairOperator N i j * productOperator (outsidePair W i j) := by
  ext c c''
  rw [productOperator_outsidePair_mul_apply W N hij,
    pairOperator_mul_productOperator_outsidePair_apply W N hij]

theorem outsidePair_unitary {W : Fin n → Matrix (Fin 2) (Fin 2) ℂ}
    (hW : ∀ x, W x * (W x)ᴴ = 1) (i j : Fin n) (x : Fin n) :
    outsidePair W i j x * (outsidePair W i j x)ᴴ = 1 := by
  simp only [outsidePair]
  split_ifs
  · rw [conjTranspose_one, Matrix.mul_one]
  · exact hW x

theorem productOperator_mul_pairOperator_mul {W : Fin n → Matrix (Fin 2) (Fin 2) ℂ}
    (hW : ∀ x, W x * (W x)ᴴ = 1) (N : TwoQubitMatrix) {i j : Fin n} (hij : i ≠ j) :
    productOperator W * pairOperator N i j * (productOperator W)ᴴ =
      pairOperator ((W i ⊗ₖ W j) * N * (W i ⊗ₖ W j)ᴴ) i j := by
  rw [productOperator_eq_mul W i j, productOperator_insidePair W hij, conjTranspose_mul]
  have hu := productOperator_unitary' (outsidePair_unitary hW i j)
  calc pairOperator (W i ⊗ₖ W j) i j * productOperator (outsidePair W i j) * pairOperator N i j *
        ((productOperator (outsidePair W i j))ᴴ * (pairOperator (W i ⊗ₖ W j) i j)ᴴ)
      = pairOperator (W i ⊗ₖ W j) i j * (productOperator (outsidePair W i j) *
          pairOperator N i j) * ((productOperator (outsidePair W i j))ᴴ *
            (pairOperator (W i ⊗ₖ W j) i j)ᴴ) := by simp only [Matrix.mul_assoc]
    _ = pairOperator (W i ⊗ₖ W j) i j * pairOperator N i j * (productOperator (outsidePair W i j) *
          (productOperator (outsidePair W i j))ᴴ) * (pairOperator (W i ⊗ₖ W j) i j)ᴴ := by
        rw [productOperator_outsidePair_commute W N hij]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hu, Matrix.mul_one, conjTranspose_pairOperator, pairOperator_mul_pairOperator _ _ hij,
          pairOperator_mul_pairOperator _ _ hij]

theorem pairOperator_eq_conj {W : Fin n → Matrix (Fin 2) (Fin 2) ℂ}
    (hW : ∀ x, W x * (W x)ᴴ = 1) (hW' : ∀ x, (W x)ᴴ * W x = 1) (N : TwoQubitMatrix)
    {i j : Fin n} (hij : i ≠ j) :
    pairOperator N i j = (productOperator W)ᴴ *
      pairOperator ((W i ⊗ₖ W j) * N * (W i ⊗ₖ W j)ᴴ) i j * productOperator W := by
  rw [← productOperator_mul_pairOperator_mul hW N hij]
  have hu := productOperator_unitary hW'
  calc pairOperator N i j = ((productOperator W)ᴴ * productOperator W) * pairOperator N i j *
        ((productOperator W)ᴴ * productOperator W) := by rw [hu, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

end

end B0173
