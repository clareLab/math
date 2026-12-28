module

public import B0173.Statements.Main
public import B0118.SwapEnergy.PartialTrace

@[expose] public section

namespace B0173

open Finset B0118

noncomputable section

variable {n : ℕ}

theorem fin_two_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

def biasedTerm (s : Fin n → ℝ) (ψ : (Fin n → Fin 2) → ℂ) (i j : Fin n) (c : Fin n → Fin 2) :
    ℝ :=
  if c i = 1 ∧ c j = 0 then ‖(s i : ℂ) * ψ c - (s j : ℂ) * ψ (c ∘ Equiv.swap i j)‖ ^ 2 else 0

theorem biasedEnergy_eq_sum (s : Fin n → ℝ) (ψ : (Fin n → Fin 2) → ℂ) (i j : Fin n) :
    biasedEnergy s ψ i j = ∑ c, biasedTerm s ψ i j c :=
  rfl

theorem biasedTerm_nonneg (s : Fin n → ℝ) (ψ : (Fin n → Fin 2) → ℂ) (i j : Fin n)
    (c : Fin n → Fin 2) : 0 ≤ biasedTerm s ψ i j c := by
  unfold biasedTerm
  split_ifs
  · positivity
  · exact le_rfl

theorem biasedEnergy_nonneg (s : Fin n → ℝ) (ψ : (Fin n → Fin 2) → ℂ) (i j : Fin n) :
    0 ≤ biasedEnergy s ψ i j :=
  Finset.sum_nonneg fun c _ => biasedTerm_nonneg s ψ i j c

theorem biasedEnergy_self (s : Fin n → ℝ) (ψ : (Fin n → Fin 2) → ℂ) (i : Fin n) :
    biasedEnergy s ψ i i = 0 := by
  rw [biasedEnergy_eq_sum]
  exact Finset.sum_eq_zero fun c _ => ite_eq_right fun h => absurd (h.1.symm.trans h.2) (by decide)

theorem comp_swap_comp_swap (c : Fin n → Fin 2) (i j : Fin n) :
    (c ∘ Equiv.swap i j) ∘ Equiv.swap i j = c := by
  funext x
  simp

theorem biasedTerm_comp_swap (s : Fin n → ℝ) (ψ : (Fin n → Fin 2) → ℂ) (i j : Fin n)
    (c : Fin n → Fin 2) : biasedTerm s ψ j i (c ∘ Equiv.swap i j) = biasedTerm s ψ i j c := by
  unfold biasedTerm
  rw [Equiv.swap_comm j i, comp_swap_comp_swap]
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [norm_sub_rev]

theorem biasedEnergy_comm (s : Fin n → ℝ) (ψ : (Fin n → Fin 2) → ℂ) (i j : Fin n) :
    biasedEnergy s ψ j i = biasedEnergy s ψ i j := by
  rw [biasedEnergy_eq_sum, biasedEnergy_eq_sum,
    ← sum_comp_perm (Equiv.swap i j) (biasedTerm s ψ j i)]
  exact Finset.sum_congr rfl fun c _ => biasedTerm_comp_swap s ψ i j c

theorem comp_swap_eq_self {c : Fin n → Fin 2} {i j : Fin n} (h : c i = c j) :
    c ∘ Equiv.swap i j = c := by
  funext x
  simp only [Function.comp_apply, Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1, h]
  · rw [h2, h]
  · rfl

theorem norm_sub_sq_eq_biasedTerm_add (ψ : (Fin n → Fin 2) → ℂ) (i j : Fin n)
    (c : Fin n → Fin 2) :
    ‖ψ c - ψ (c ∘ Equiv.swap i j)‖ ^ 2 =
      biasedTerm (fun _ => 1) ψ i j c + biasedTerm (fun _ => 1) ψ i j (c ∘ Equiv.swap i j) := by
  unfold biasedTerm
  rw [comp_swap_comp_swap]
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Complex.ofReal_one, one_mul]
  rcases fin_two_cases (c i) with hi | hi <;> rcases fin_two_cases (c j) with hj | hj
  · rw [comp_swap_eq_self (hi.trans hj.symm)]
    simp [hi]
  · simp [hi, hj, norm_sub_rev]
  · simp [hi, hj]
  · rw [comp_swap_eq_self (hi.trans hj.symm)]
    simp [hi]

theorem biasedEnergy_one (ψ : (Fin n → Fin 2) → ℂ) (i j : Fin n) :
    biasedEnergy (fun _ => 1) ψ i j = swapEnergy 2 ψ i j := by
  have h1 := sum_norm_sub_sq ψ i j
  rw [Finset.sum_congr rfl fun c _ => norm_sub_sq_eq_biasedTerm_add ψ i j c,
    Finset.sum_add_distrib,
    sum_comp_perm (Equiv.swap i j) (biasedTerm (fun _ => 1) ψ i j)] at h1
  rw [biasedEnergy_eq_sum]
  linarith

theorem sum_ite_zero_add_sum_ite_one (F : (Fin n → Fin 2) → ℝ) (j : Fin n) :
    ∑ c, (if c j = 0 then F c else 0) + ∑ c, (if c j = 1 then F c else 0) = ∑ c, F c := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rcases fin_two_cases (c j) with h | h <;> simp [h]

theorem comp_swap_comp_swap_of_eq {c : Fin n → Fin 2} {i j k : Fin n} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) (h : c j = c k) :
    (c ∘ Equiv.swap i k) ∘ Equiv.swap k j = c ∘ Equiv.swap i j := by
  have hji := hij.symm
  have hki := hik.symm
  have hkj := hjk.symm
  funext x
  simp only [Function.comp_apply, Equiv.swap_apply_def]
  by_cases hxi : x = i <;> by_cases hxj : x = j <;> by_cases hxk : x = k <;> simp_all

theorem comp_swap_comp_swap_of_eq' {c : Fin n → Fin 2} {i j k : Fin n} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) (h : c i = c k) :
    (c ∘ Equiv.swap k j) ∘ Equiv.swap i k = c ∘ Equiv.swap i j := by
  have hji := hij.symm
  have hki := hik.symm
  have hkj := hjk.symm
  funext x
  simp only [Function.comp_apply, Equiv.swap_apply_def]
  by_cases hxi : x = i <;> by_cases hxj : x = j <;> by_cases hxk : x = k <;> simp_all

theorem norm_sub_sq_le_two_mul (a b m : ℂ) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖a - m‖ ^ 2 + 2 * ‖m - b‖ ^ 2 := by
  have h := norm_sub_le_norm_sub_add_norm_sub a m b
  have h2 := mul_self_le_mul_self (norm_nonneg _) h
  nlinarith [sq_nonneg (‖a - m‖ - ‖m - b‖)]

theorem norm_sq_le_of_eq_add {z u v : ℂ} {r r' K : ℝ}
    (h : z = (r : ℂ) * u + (r' : ℂ) * v) (hr : |r| ≤ K) (hr' : |r'| ≤ K) :
    ‖z‖ ^ 2 ≤ 2 * K ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have hK : 0 ≤ K := (abs_nonneg r).trans hr
  have h1 : ‖z‖ ≤ K * ‖u‖ + K * ‖v‖ := by
    rw [h]
    calc ‖(r : ℂ) * u + (r' : ℂ) * v‖ ≤ ‖(r : ℂ) * u‖ + ‖(r' : ℂ) * v‖ := norm_add_le _ _
      _ = |r| * ‖u‖ + |r'| * ‖v‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs]
      _ ≤ K * ‖u‖ + K * ‖v‖ :=
        add_le_add (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hr' (norm_nonneg _))
  have h2 := mul_self_le_mul_self (norm_nonneg _) h1
  nlinarith [sq_nonneg (K * ‖u‖ - K * ‖v‖)]

theorem le_two_mul_sq_mul_of_le_left {T A B C D K : ℝ} (hT : T ≤ 2 * A + 2 * C)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) (hK : 1 ≤ K ^ 2) :
    T ≤ 2 * K ^ 2 * (A + B + C + D) := by
  nlinarith [mul_nonneg (sub_nonneg.2 hK) (add_nonneg (add_nonneg hA hB) (add_nonneg hC hD))]

theorem le_two_mul_sq_mul_of_le_right {T A B C D K : ℝ} (hT : T ≤ 2 * K ^ 2 * (B + D))
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hK : 1 ≤ K ^ 2) :
    T ≤ 2 * K ^ 2 * (A + B + C + D) := by
  nlinarith [mul_nonneg (zero_le_one.trans hK) (add_nonneg hA hC)]

theorem ite_biasedTerm_nonneg (s : Fin n → ℝ) (ψ : (Fin n → Fin 2) → ℂ) (P : Prop) [Decidable P]
    (a b : Fin n) (c : Fin n → Fin 2) : 0 ≤ if P then biasedTerm s ψ a b c else 0 := by
  split_ifs
  · exact biasedTerm_nonneg s ψ a b c
  · exact le_rfl

theorem biasedTerm_le {s : Fin n → ℝ} {K : ℝ} (hs : ∀ x, 1 ≤ s x ∧ s x ≤ K)
    (ψ : (Fin n → Fin 2) → ℂ) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (c : Fin n → Fin 2) :
    biasedTerm s ψ i j c ≤ 2 * K ^ 2 *
      ((if c j = 0 then biasedTerm s ψ i k c else 0) +
        (if c i = 1 then biasedTerm s ψ k j c else 0) +
        (if (c ∘ Equiv.swap i k) i = 0 then biasedTerm s ψ k j (c ∘ Equiv.swap i k) else 0) +
        (if (c ∘ Equiv.swap k j) j = 1 then biasedTerm s ψ i k (c ∘ Equiv.swap k j)
          else 0)) := by
  have hK : 1 ≤ K := (hs i).1.trans (hs i).2
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have e1 := ite_biasedTerm_nonneg s ψ (c j = 0) i k c
  have e2 := ite_biasedTerm_nonneg s ψ (c i = 1) k j c
  have e3 := ite_biasedTerm_nonneg s ψ ((c ∘ Equiv.swap i k) i = 0) k j (c ∘ Equiv.swap i k)
  have e4 := ite_biasedTerm_nonneg s ψ ((c ∘ Equiv.swap k j) j = 1) i k (c ∘ Equiv.swap k j)
  by_cases hc : c i = 1 ∧ c j = 0
  swap
  · rw [biasedTerm, ite_eq_right hc]
    exact mul_nonneg (by positivity) (by linarith)
  obtain ⟨hci, hcj⟩ := hc
  have t1 : biasedTerm s ψ i j c =
      ‖(s i : ℂ) * ψ c - (s j : ℂ) * ψ (c ∘ Equiv.swap i j)‖ ^ 2 := ite_eq_left ⟨hci, hcj⟩
  rcases fin_two_cases (c k) with hck | hck
  · have t2 : (if c j = 0 then biasedTerm s ψ i k c else 0) =
        ‖(s i : ℂ) * ψ c - (s k : ℂ) * ψ (c ∘ Equiv.swap i k)‖ ^ 2 := by
      rw [ite_eq_left hcj]
      exact ite_eq_left ⟨hci, hck⟩
    have a1 : (c ∘ Equiv.swap i k) i = 0 := by simp [hck]
    have a2 : (c ∘ Equiv.swap i k) k = 1 := by simp [hci]
    have a3 : (c ∘ Equiv.swap i k) j = 0 := by
      simp [Equiv.swap_apply_of_ne_of_ne hij.symm hjk, hcj]
    have t3 : (if (c ∘ Equiv.swap i k) i = 0 then biasedTerm s ψ k j (c ∘ Equiv.swap i k)
        else 0) =
          ‖(s k : ℂ) * ψ (c ∘ Equiv.swap i k) - (s j : ℂ) * ψ (c ∘ Equiv.swap i j)‖ ^ 2 := by
      rw [ite_eq_left a1, biasedTerm, ite_eq_left ⟨a2, a3⟩,
        comp_swap_comp_swap_of_eq hij hik hjk (hcj.trans hck.symm)]
    rw [t2] at e1
    rw [t3] at e3
    rw [t1, t2, t3]
    exact le_two_mul_sq_mul_of_le_left (norm_sub_sq_le_two_mul _ _ _) e1 e2 e3 e4 hK2
  · have t2 : (if c i = 1 then biasedTerm s ψ k j c else 0) =
        ‖(s k : ℂ) * ψ c - (s j : ℂ) * ψ (c ∘ Equiv.swap k j)‖ ^ 2 := by
      rw [ite_eq_left hci]
      exact ite_eq_left ⟨hck, hcj⟩
    have a1 : (c ∘ Equiv.swap k j) j = 1 := by simp [hck]
    have a2 : (c ∘ Equiv.swap k j) i = 1 := by
      simp [Equiv.swap_apply_of_ne_of_ne hik hij, hci]
    have a3 : (c ∘ Equiv.swap k j) k = 0 := by simp [hcj]
    have t4 : (if (c ∘ Equiv.swap k j) j = 1 then biasedTerm s ψ i k (c ∘ Equiv.swap k j)
        else 0) =
          ‖(s i : ℂ) * ψ (c ∘ Equiv.swap k j) - (s k : ℂ) * ψ (c ∘ Equiv.swap i j)‖ ^ 2 := by
      rw [ite_eq_left a1, biasedTerm, ite_eq_left ⟨a2, a3⟩,
        comp_swap_comp_swap_of_eq' hij hik hjk (hci.trans hck.symm)]
    rw [t1, t2, t4]
    have hsk : (s k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [(hs k).1])
    have hpos : ∀ x y, |s x / s y| ≤ K := fun x y => by
      rw [abs_of_nonneg (div_nonneg (by linarith [(hs x).1]) (by linarith [(hs y).1]))]
      exact (div_le_self (by linarith [(hs x).1]) (hs y).1).trans (hs x).2
    refine le_two_mul_sq_mul_of_le_right (norm_sq_le_of_eq_add ?_ (hpos i k) (hpos j k)) e1 e3 hK2
    push_cast
    field_simp
    ring

theorem biasedEnergy_le_three_point {s : Fin n → ℝ} {K : ℝ} (hs : ∀ x, 1 ≤ s x ∧ s x ≤ K)
    (ψ : (Fin n → Fin 2) → ℂ) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    biasedEnergy s ψ i j ≤ 2 * K ^ 2 * (biasedEnergy s ψ i k + biasedEnergy s ψ k j) := by
  have hC := sum_comp_perm (Equiv.swap i k)
    (fun c => if c i = 0 then biasedTerm s ψ k j c else 0)
  have hD := sum_comp_perm (Equiv.swap k j)
    (fun c => if c j = 1 then biasedTerm s ψ i k c else 0)
  beta_reduce at hC hD
  have h1 := sum_ite_zero_add_sum_ite_one (biasedTerm s ψ i k) j
  have h2 := sum_ite_zero_add_sum_ite_one (biasedTerm s ψ k j) i
  calc biasedEnergy s ψ i j = ∑ c, biasedTerm s ψ i j c := rfl
    _ ≤ _ := Finset.sum_le_sum fun c _ => biasedTerm_le hs ψ hij hik hjk c
    _ = 2 * K ^ 2 * (biasedEnergy s ψ i k + biasedEnergy s ψ k j) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, hC, hD, biasedEnergy_eq_sum, biasedEnergy_eq_sum, ← h1, ← h2]
      ring

theorem sum_sum_eq_two_mul_sum_lt (f : Fin n → Fin n → ℝ) (hf : ∀ i j, f i j = f j i)
    (hd : ∀ i, f i i = 0) :
    ∑ i, ∑ j, f i j = 2 * ∑ i, ∑ j, (if i < j then f i j else 0) := by
  have h : ∀ i j, f i j = (if i < j then f i j else 0) + (if j < i then f j i else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · rw [ite_eq_left h, ite_eq_right (not_lt_of_gt h), add_zero]
    · subst h
      simp [hd]
    · rw [ite_eq_right (not_lt_of_gt h), ite_eq_left h, zero_add, hf i j]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h i j]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if j < i then f j i else 0)]
  ring

end

end B0173
