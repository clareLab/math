module

public import B0116.Words.Multinomial
public import B0039.Embedding.Gibbs
public import B0039.Hadamard.Realizable
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

namespace B0116

open Finset
open scoped Nat

noncomputable section

variable {A : Type} [Fintype A] [DecidableEq A] {N : ℕ}

def typeEntropyBits (x y : Fin N → A) : ℝ :=
  max (jointTypeCondEntropy x y) (jointTypeCondEntropy y x) / Real.log 2

def typeCountBound (x y : Fin N → A) : ℝ :=
  (((N + 1) ^ (Fintype.card A * Fintype.card A) : ℕ) : ℝ) *
    max (#(typeClass x y) : ℝ) #(typeClass y x)

def wordCost (x y : Fin N → A) : ℝ :=
  if x = y then 0 else 1 + Real.logb 2 (typeCountBound x y)

theorem one_le_max_card_typeClass (x y : Fin N → A) :
    (1 : ℝ) ≤ max (#(typeClass x y) : ℝ) #(typeClass y x) :=
  le_max_of_le_left (Nat.one_le_cast.2 (typeClass_card_pos x y))

theorem one_le_typeCountBound (x y : Fin N → A) : 1 ≤ typeCountBound x y := by
  unfold typeCountBound
  have h1 : (1 : ℝ) ≤ (((N + 1) ^ (Fintype.card A * Fintype.card A) : ℕ) : ℝ) :=
    Nat.one_le_cast.2 (Nat.one_le_pow _ _ (Nat.succ_pos N))
  nlinarith [one_le_max_card_typeClass x y]

theorem log_typeCountBound (x y : Fin N → A) :
    Real.log (typeCountBound x y) = (Fintype.card A * Fintype.card A : ℕ) * Real.log (N + 1) +
      Real.log (max (#(typeClass x y) : ℝ) #(typeClass y x)) := by
  have hP : (0 : ℝ) < (((N + 1) ^ (Fintype.card A * Fintype.card A) : ℕ) : ℝ) := by positivity
  have hM := one_le_max_card_typeClass x y
  unfold typeCountBound
  rw [Real.log_mul hP.ne' (by linarith)]
  congr 1
  push_cast
  rw [Real.log_pow]
  push_cast
  ring

theorem log_max_card_typeClass_le (x y : Fin N → A) :
    Real.log (max (#(typeClass x y) : ℝ) #(typeClass y x)) ≤
      max (jointTypeCondEntropy x y) (jointTypeCondEntropy y x) := by
  rcases le_total (#(typeClass x y) : ℝ) #(typeClass y x) with h | h
  · rw [max_eq_right h]
    exact (log_card_typeClass_le y x).trans (le_max_right _ _)
  · rw [max_eq_left h]
    exact (log_card_typeClass_le x y).trans (le_max_left _ _)

theorem typeEntropyBits_le_logb (x y : Fin N → A) :
    typeEntropyBits x y ≤ Real.logb 2 (typeCountBound x y) := by
  unfold typeEntropyBits Real.logb
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos (by norm_num)).le
  rw [log_typeCountBound]
  refine max_le ((jointTypeCondEntropy_le x y).trans ?_) ((jointTypeCondEntropy_le y x).trans ?_)
  · gcongr
    · exact Nat.cast_pos.2 (typeClass_card_pos x y)
    · exact le_max_left _ _
  · gcongr
    · exact Nat.cast_pos.2 (typeClass_card_pos y x)
    · exact le_max_right _ _

theorem logb_typeCountBound_le (x y : Fin N → A) :
    Real.logb 2 (typeCountBound x y) ≤
      (Fintype.card A * Fintype.card A : ℕ) * Real.logb 2 (N + 1) + typeEntropyBits x y := by
  unfold typeEntropyBits Real.logb
  rw [log_typeCountBound, ← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos (by norm_num)).le
  linarith [log_max_card_typeClass_le x y]

theorem typeEntropyBits_comm (x y : Fin N → A) : typeEntropyBits x y = typeEntropyBits y x := by
  unfold typeEntropyBits
  rw [max_comm]

theorem typeEntropyBits_nonneg (x y : Fin N → A) : 0 ≤ typeEntropyBits x y := by
  unfold typeEntropyBits
  refine div_nonneg ?_ (Real.log_pos (by norm_num)).le
  refine le_max_of_le_left ((Real.log_nonneg ?_).trans (log_card_typeClass_le x y))
  exact Nat.one_le_cast.2 (typeClass_card_pos x y)

theorem typeCountBound_comm (x y : Fin N → A) : typeCountBound x y = typeCountBound y x := by
  unfold typeCountBound
  rw [max_comm]

theorem typeCountBound_perm (σ : Equiv.Perm (Fin N)) (x y : Fin N → A) :
    typeCountBound (x ∘ σ.symm) (y ∘ σ.symm) = typeCountBound x y := by
  unfold typeCountBound
  rw [card_typeClass_perm, card_typeClass_perm]

omit [Fintype A] [DecidableEq A] in
theorem comp_symm_eq_iff (σ : Equiv.Perm (Fin N)) (x y : Fin N → A) :
    x ∘ σ.symm = y ∘ σ.symm ↔ x = y := by
  constructor
  · intro h
    funext i
    simpa using congrFun h (σ i)
  · rintro rfl
    rfl

theorem wordCost_comm (x y : Fin N → A) : wordCost x y = wordCost y x := by
  unfold wordCost
  by_cases h : x = y
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), typeCountBound_comm]

theorem wordCost_perm (σ : Equiv.Perm (Fin N)) (x y : Fin N → A) :
    wordCost (x ∘ σ.symm) (y ∘ σ.symm) = wordCost x y := by
  unfold wordCost
  simp only [comp_symm_eq_iff, typeCountBound_perm]

theorem one_le_wordCost {x y : Fin N → A} (h : x ≠ y) : 1 ≤ wordCost x y := by
  unfold wordCost
  rw [ite_eq_right h]
  have := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (one_le_typeCountBound x y)
  linarith

theorem wordCost_self (x : Fin N → A) : wordCost x x = 0 := by
  unfold wordCost
  rw [ite_eq_left rfl]

theorem wordCost_le {x y : Fin N → A} (h : x ≠ y) :
    wordCost x y ≤
      1 + (Fintype.card A * Fintype.card A : ℕ) * Real.logb 2 (N + 1) + typeEntropyBits x y := by
  unfold wordCost
  rw [ite_eq_right h]
  linarith [logb_typeCountBound_le x y]

theorem rpow_neg_wordCost_le {x y : Fin N → A} (h : x ≠ y) :
    (2 : ℝ) ^ (-wordCost x y) ≤
      1 / 2 * (((N : ℝ) + 1) ^ (Fintype.card A * Fintype.card A))⁻¹ * (1 / #(typeClass x y)) := by
  have hT := one_le_typeCountBound x y
  have hc : (0 : ℝ) < #(typeClass x y) := Nat.cast_pos.2 (typeClass_card_pos x y)
  have hP : (0 : ℝ) < ((N : ℝ) + 1) ^ (Fintype.card A * Fintype.card A) := by positivity
  unfold wordCost
  rw [ite_eq_right h, Real.rpow_neg (by norm_num), Real.rpow_add (by norm_num), Real.rpow_one,
    Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
  have hle : ((N : ℝ) + 1) ^ (Fintype.card A * Fintype.card A) * #(typeClass x y) ≤
      typeCountBound x y := by
    unfold typeCountBound
    push_cast
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hP.le
  have e : 1 / 2 * (((N : ℝ) + 1) ^ (Fintype.card A * Fintype.card A))⁻¹ *
      (1 / #(typeClass x y)) =
      (2 * ((N : ℝ) + 1) ^ (Fintype.card A * Fintype.card A) * #(typeClass x y))⁻¹ := by
    rw [one_div, one_div, ← mul_inv, ← mul_inv]
  rw [e]
  exact inv_anti₀ (by positivity) (by linarith)

theorem logb_typeCountBound (x y : Fin N → A) :
    Real.logb 2 (typeCountBound x y) =
      (Fintype.card A * Fintype.card A : ℕ) * Real.logb 2 (N + 1) +
        Real.logb 2 (max (#(typeClass x y) : ℝ) #(typeClass y x)) := by
  unfold Real.logb
  rw [log_typeCountBound]
  ring

theorem wordCost_kraft (x : Fin N → A) :
    ∑ y ∈ univ.erase x, (2 : ℝ) ^ (-wordCost x y) ≤ 1 := by
  have hP : (0 : ℝ) < ((N : ℝ) + 1) ^ (Fintype.card A * Fintype.card A) := by positivity
  calc ∑ y ∈ univ.erase x, (2 : ℝ) ^ (-wordCost x y)
      ≤ ∑ y ∈ univ.erase x, 1 / 2 * (((N : ℝ) + 1) ^ (Fintype.card A * Fintype.card A))⁻¹ *
          (1 / #(typeClass x y)) :=
        sum_le_sum fun y hy => rpow_neg_wordCost_le (Ne.symm (ne_of_mem_erase hy))
    _ ≤ ∑ y, 1 / 2 * (((N : ℝ) + 1) ^ (Fintype.card A * Fintype.card A))⁻¹ *
          (1 / #(typeClass x y)) :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => by positivity
    _ = 1 / 2 * (((N : ℝ) + 1) ^ (Fintype.card A * Fintype.card A))⁻¹ *
          ∑ y, (1 : ℝ) / #(typeClass x y) := by rw [mul_sum]
    _ ≤ 1 / 2 * (((N : ℝ) + 1) ^ (Fintype.card A * Fintype.card A))⁻¹ *
          ((N : ℝ) + 1) ^ (Fintype.card A * Fintype.card A) :=
        mul_le_mul_of_nonneg_left (sum_inv_card_typeClass_le x) (by positivity)
    _ ≤ 1 := by
        rw [mul_assoc, inv_mul_cancel₀ hP.ne']
        norm_num

section Average

variable {X : Type*} [MetricSpace X] (f : (Fin N → A) → X)

def permAverage (x y : Fin N → A) : ℝ :=
  (∑ σ : Equiv.Perm (Fin N), dist (f (x ∘ σ.symm)) (f (y ∘ σ.symm)) ^ 2) / (N ! : ℝ)

omit [Fintype A] [DecidableEq A] in
theorem permAverage_comm (x y : Fin N → A) : permAverage f x y = permAverage f y x := by
  unfold permAverage
  congr 1
  exact sum_congr rfl fun σ _ => by rw [dist_comm]

omit [Fintype A] [DecidableEq A] in
theorem permAverage_self (x : Fin N → A) : permAverage f x x = 0 := by
  unfold permAverage
  simp

omit [Fintype A] [DecidableEq A] in
theorem permAverage_nonneg (x y : Fin N → A) : 0 ≤ permAverage f x y := by
  unfold permAverage
  positivity

omit [Fintype A] [DecidableEq A] in
theorem comp_symm_comp_symm (τ σ : Equiv.Perm (Fin N)) (x : Fin N → A) :
    (x ∘ τ.symm) ∘ σ.symm = x ∘ (σ * τ).symm := by
  funext i
  simp only [Function.comp_apply, Equiv.Perm.mul_def, Equiv.symm_trans_apply]

omit [Fintype A] [DecidableEq A] in
theorem permAverage_perm (τ : Equiv.Perm (Fin N)) (x y : Fin N → A) :
    permAverage f (x ∘ τ.symm) (y ∘ τ.symm) = permAverage f x y := by
  unfold permAverage
  congr 1
  simp only [comp_symm_comp_symm]
  exact Equiv.sum_comp (Equiv.mulRight τ) fun σ => dist (f (x ∘ σ.symm)) (f (y ∘ σ.symm)) ^ 2

theorem card_perm_fin : ((Fintype.card (Equiv.Perm (Fin N)) : ℕ) : ℝ) = (N ! : ℝ) := by
  rw [Fintype.card_perm, Fintype.card_fin]

omit [Fintype A] [DecidableEq A] in
theorem permAverage_le {c : (Fin N → A) → (Fin N → A) → ℝ}
    (hc : ∀ x y, x ≠ y → dist (f x) (f y) ^ 2 ≤ c x y)
    (hperm : ∀ σ : Equiv.Perm (Fin N), ∀ x y, c (x ∘ σ.symm) (y ∘ σ.symm) = c x y)
    {x y : Fin N → A} (hxy : x ≠ y) : permAverage f x y ≤ c x y := by
  unfold permAverage
  have hN : (0 : ℝ) < N ! := Nat.cast_pos.2 (Nat.factorial_pos N)
  rw [div_le_iff₀ hN]
  calc ∑ σ : Equiv.Perm (Fin N), dist (f (x ∘ σ.symm)) (f (y ∘ σ.symm)) ^ 2
      ≤ ∑ σ : Equiv.Perm (Fin N), c x y :=
        sum_le_sum fun σ _ => (hc _ _ (by rwa [Ne, comp_symm_eq_iff])).trans (hperm σ x y).le
    _ = c x y * N ! := by rw [sum_const, card_univ, nsmul_eq_mul, card_perm_fin, mul_comm]

omit [DecidableEq A] in
theorem sum_comp_symm (σ : Equiv.Perm (Fin N)) (g : (Fin N → A) → ℝ) :
    ∑ y, g (y ∘ σ.symm) = ∑ y, g y :=
  Equiv.sum_comp (Equiv.arrowCongr σ (Equiv.refl A)) g

omit [DecidableEq A] in
theorem sum_rpow_permAverage_le {K : ℝ}
    (hK : ∀ x', ∑ y', (2 : ℝ) ^ (-K * dist (f x') (f y') ^ 2) ≤ 2 ^ K) (x : Fin N → A) :
    ∑ y, (2 : ℝ) ^ (-K * permAverage f x y) ≤ 2 ^ K := by
  have hN : (0 : ℝ) < N ! := Nat.cast_pos.2 (Nat.factorial_pos N)
  have hw : ∑ _σ : Equiv.Perm (Fin N), 1 / (N ! : ℝ) = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul, card_perm_fin]
    field_simp
  have hjensen : ∀ y, (2 : ℝ) ^ (-K * permAverage f x y) ≤
      ∑ σ : Equiv.Perm (Fin N), 1 / (N ! : ℝ) *
        (2 : ℝ) ^ (-K * dist (f (x ∘ σ.symm)) (f (y ∘ σ.symm)) ^ 2) := by
    intro y
    have h := (convexOn_rpow_left (by norm_num : (0 : ℝ) < 2)).map_sum_le (t := univ)
      (w := fun _ : Equiv.Perm (Fin N) => 1 / (N ! : ℝ))
      (p := fun σ => -K * dist (f (x ∘ σ.symm)) (f (y ∘ σ.symm)) ^ 2)
      (fun _ _ => by positivity) hw (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at h
    refine le_trans (le_of_eq ?_) h
    congr 1
    unfold permAverage
    rw [← mul_sum, ← mul_sum]
    ring
  calc ∑ y, (2 : ℝ) ^ (-K * permAverage f x y)
      ≤ ∑ y, ∑ σ : Equiv.Perm (Fin N), 1 / (N ! : ℝ) *
          (2 : ℝ) ^ (-K * dist (f (x ∘ σ.symm)) (f (y ∘ σ.symm)) ^ 2) :=
        sum_le_sum fun y _ => hjensen y
    _ = ∑ σ : Equiv.Perm (Fin N), 1 / (N ! : ℝ) *
          ∑ y, (2 : ℝ) ^ (-K * dist (f (x ∘ σ.symm)) (f (y ∘ σ.symm)) ^ 2) := by
        rw [sum_comm]
        simp only [mul_sum]
    _ = ∑ σ : Equiv.Perm (Fin N), 1 / (N ! : ℝ) *
          ∑ y, (2 : ℝ) ^ (-K * dist (f (x ∘ σ.symm)) (f y) ^ 2) := by
        refine sum_congr rfl fun σ _ => ?_
        congr 1
        exact sum_comp_symm σ fun y => (2 : ℝ) ^ (-K * dist (f (x ∘ σ.symm)) (f y) ^ 2)
    _ ≤ ∑ _σ : Equiv.Perm (Fin N), 1 / (N ! : ℝ) * 2 ^ K :=
        sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hK _) (by positivity)
    _ = 2 ^ K := by rw [← sum_mul, hw, one_mul]

theorem logb_card_typeClass_le {K : ℝ} (hK0 : 0 < K)
    (hsum : ∀ x, ∑ y, (2 : ℝ) ^ (-K * permAverage f x y) ≤ 2 ^ K) (x y : Fin N → A) :
    Real.logb 2 #(typeClass x y) / K - 1 ≤ permAverage f x y := by
  have hconst : ∀ y' ∈ typeClass x y, permAverage f x y' = permAverage f x y := by
    intro y' hy'
    simp only [typeClass, mem_filter, mem_univ, true_and] at hy'
    obtain ⟨σ, hx, hy⟩ := exists_perm_of_jointType_eq hy'
    rw [← hy]
    nth_rewrite 1 [← hx]
    exact permAverage_perm f σ x y
  have hs : ∑ y' ∈ typeClass x y, (2 : ℝ) ^ (-K * permAverage f x y') =
      #(typeClass x y) • (2 : ℝ) ^ (-K * permAverage f x y) :=
    sum_eq_card_nsmul fun y' hy' => by rw [hconst y' hy']
  have h1 : (#(typeClass x y) : ℝ) * 2 ^ (-K * permAverage f x y) ≤ 2 ^ K := by
    rw [← nsmul_eq_mul, ← hs]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity).trans
      (hsum x)
  have hc : (0 : ℝ) < #(typeClass x y) := Nat.cast_pos.2 (typeClass_card_pos x y)
  have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h1
  rw [Real.logb_mul hc.ne' (by positivity), Real.logb_rpow (by norm_num) (by norm_num),
    Real.logb_rpow (by norm_num) (by norm_num)] at h2
  rw [div_sub_one hK0.ne', div_le_iff₀ hK0]
  linarith

end Average

theorem exists_word_table [Nonempty A] {C : ℝ} (hC0 : 0 < C)
    (hC : B0039.EntropyEnergyComparison C) (hN : 0 < N) :
    ∃ (Y : B0039.HadamardSpace) (g : (Fin N → A) → Y), ∀ x y : Fin N → A,
      (max 1 (4 * C))⁻¹ * (typeEntropyBits x y / N) -
          (1 + (Fintype.card A * Fintype.card A : ℕ) * Real.logb 2 (N + 1)) / N ≤
        dist (g x) (g y) ^ 2 ∧
      dist (g x) (g y) ^ 2 ≤ typeEntropyBits x y / N +
          (1 + (Fintype.card A * Fintype.card A : ℕ) * Real.logb 2 (N + 1)) / N := by
  obtain ⟨X₀, f, hf1, hf2⟩ := B0039.exists_hadamard_map_of_kraft hC0 hC
    (wordCost (A := A) (N := N)) wordCost_comm (fun x y h => one_le_wordCost h)
    (fun x => (wordCost_self x).ge) wordCost_kraft
  set K := max 1 (4 * C) with hKdef
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK4 : 4 * C ≤ K := le_max_right _ _
  have hKsum : ∀ x', ∑ y', (2 : ℝ) ^ (-K * dist (f x') (f y') ^ 2) ≤ 2 ^ K := by
    intro x'
    calc ∑ y', (2 : ℝ) ^ (-K * dist (f x') (f y') ^ 2)
        ≤ ∑ y', (2 : ℝ) ^ (-(4 * C) * dist (f x') (f y') ^ 2) :=
          sum_le_sum fun y' _ => Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (by nlinarith [mul_le_mul_of_nonneg_right hK4 (sq_nonneg (dist (f x') (f y')))])
      _ ≤ 2 ^ (4 * C) := hf2 x'
      _ ≤ 2 ^ K := Real.rpow_le_rpow_of_exponent_le (by norm_num) hK4
  have hsum := sum_rpow_permAverage_le f hKsum
  have hlow := logb_card_typeClass_le f (by linarith) hsum
  let w : Equiv.Perm (Fin N) → ℝ := fun _ => 1 / ((N : ℝ) * N !)
  have hw : ∀ σ, 0 < w σ := fun σ => by
    show (0 : ℝ) < 1 / ((N : ℝ) * N !)
    have : (0 : ℝ) < N := Nat.cast_pos.2 hN
    positivity
  let g : (Fin N → A) → B0039.prodSpace w hw (fun _ => X₀) := fun x =>
    B0039.WProd.mk (w := w) (X := fun σ => (fun _ => X₀) σ) fun σ => f (x ∘ σ.symm)
  refine ⟨B0039.prodSpace w hw fun _ => X₀, g, fun x y => ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hNf : (0 : ℝ) < N ! := Nat.cast_pos.2 (Nat.factorial_pos N)
  have hd : dist (g x) (g y) ^ 2 = permAverage f x y / N := by
    rw [B0039.prodSpace_dist_sq]
    unfold permAverage
    simp only [g, w]
    rw [← mul_sum]
    field_simp
  rw [hd]
  set ε0 := (Fintype.card A * Fintype.card A : ℕ) * Real.logb 2 (N + 1) with hε0def
  have hε0 : 0 ≤ ε0 := mul_nonneg (Nat.cast_nonneg _)
    (Real.logb_nonneg (by norm_num) (by linarith))
  have hb := typeEntropyBits_nonneg x y
  constructor
  · have hL : typeEntropyBits x y - ε0 ≤
        Real.logb 2 (max (#(typeClass x y) : ℝ) #(typeClass y x)) := by
      linarith [typeEntropyBits_le_logb x y, logb_typeCountBound x y]
    have hD : Real.logb 2 (max (#(typeClass x y) : ℝ) #(typeClass y x)) / K - 1 ≤
        permAverage f x y := by
      rcases le_total (#(typeClass x y) : ℝ) #(typeClass y x) with h | h
      · rw [max_eq_right h, permAverage_comm]
        exact hlow y x
      · rw [max_eq_left h]
        exact hlow x y
    have h3 : (typeEntropyBits x y - ε0) / K ≤
        Real.logb 2 (max (#(typeClass x y) : ℝ) #(typeClass y x)) / K :=
      div_le_div_of_nonneg_right hL (by linarith)
    have h4 : ε0 / K ≤ ε0 := div_le_self hε0 hK1
    have key : K⁻¹ * typeEntropyBits x y - 1 - ε0 ≤ permAverage f x y := by
      rw [inv_mul_eq_div]
      have := sub_div (typeEntropyBits x y) ε0 K
      linarith
    have e : K⁻¹ * (typeEntropyBits x y / N) - (1 + ε0) / N =
        (K⁻¹ * typeEntropyBits x y - 1 - ε0) / N := by ring
    rw [e]
    exact div_le_div_of_nonneg_right key hNpos.le
  · rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hNpos.le
    by_cases hxy : x = y
    · rw [hxy, permAverage_self]
      linarith [typeEntropyBits_nonneg y y]
    · have h1 := permAverage_le f hf1 wordCost_perm hxy
      have h2 := wordCost_le hxy
      linarith

end

end B0116
