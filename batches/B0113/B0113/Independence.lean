module

public import B0113.Basic

@[expose] public section

namespace B0113

open Finset

section Coordinates

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X]

def mixOn (J : Finset I) (σ τ : I → X) : I → X := fun i => if i ∈ J then σ i else τ i

omit [Fintype I] [Fintype X] in
theorem mixOn_involutive (J : Finset I) :
    Function.Involutive fun p : (I → X) × (I → X) => (mixOn J p.1 p.2, mixOn J p.2 p.1) := by
  intro p
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    by_cases hi : i ∈ J <;> simp [mixOn, hi]

theorem sum_mul_of_disjoint (J : Finset I) {f g : (I → X) → ℝ}
    (hf : ∀ σ σ', (∀ i ∈ J, σ i = σ' i) → f σ = f σ')
    (hg : ∀ σ σ', (∀ i ∉ J, σ i = σ' i) → g σ = g σ') :
    (∑ σ, f σ * g σ) * Fintype.card (I → X) = (∑ σ, f σ) * ∑ σ, g σ := by
  calc (∑ σ, f σ * g σ) * Fintype.card (I → X)
      = ∑ p : (I → X) × (I → X), f p.1 * g p.1 := by
        rw [Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun σ _ => ?_
        show _ = ∑ _y : I → X, f σ * g σ
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ = ∑ p : (I → X) × (I → X), f (mixOn J p.1 p.2) * g (mixOn J p.1 p.2) :=
        (Equiv.sum_comp ((mixOn_involutive J).toPerm _) fun p => f p.1 * g p.1).symm
    _ = ∑ p : (I → X) × (I → X), f p.1 * g p.2 := by
        refine Fintype.sum_congr _ _ fun p => ?_
        rw [hf (mixOn J p.1 p.2) p.1 fun i hi => by simp [mixOn, hi],
          hg (mixOn J p.1 p.2) p.2 fun i hi => by simp [mixOn, hi]]
    _ = (∑ σ, f σ) * ∑ σ, g σ := by
        rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

theorem sum_prod_coord (T : Finset I) (φ : I → X → ℝ) :
    ∑ σ : I → X, ∏ i ∈ T, φ i (σ i) =
      (∏ i ∈ T, ∑ x, φ i x) * (Fintype.card X : ℝ) ^ (Fintype.card I - T.card) := by
  have key := Fintype.prod_sum (fun i x => if i ∈ T then φ i x else (1 : ℝ))
  have h1 : ∀ σ : I → X, ∏ i, (if i ∈ T then φ i (σ i) else 1) = ∏ i ∈ T, φ i (σ i) := by
    intro σ
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  simp only [h1] at key
  rw [← key]
  have h2 : ∀ i, ∑ x, (if i ∈ T then φ i x else (1 : ℝ)) =
      if i ∈ T then ∑ x, φ i x else (Fintype.card X : ℝ) := by
    intro i
    by_cases hi : i ∈ T <;> simp [hi]
  simp only [h2]
  rw [Finset.prod_ite, Finset.prod_const]
  congr 2
  · ext i
    simp
  · rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
    congr 1
    simp

theorem card_mul_le_sum {α : Type} [Fintype α] (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) (c : ℝ) :
    ((univ.filter fun a => c ≤ f a).card : ℝ) * c ≤ ∑ a, f a := by
  calc ((univ.filter fun a => c ≤ f a).card : ℝ) * c
      = ∑ a ∈ univ.filter fun a => c ≤ f a, c := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ univ.filter fun a => c ≤ f a, f a :=
        Finset.sum_le_sum fun a ha => (mem_filter.mp ha).2
    _ ≤ ∑ a, f a :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a _ _ => hf a

end Coordinates

section Moments

theorem pow_succ_le_add (y z : ℝ) (hy : 0 ≤ y) (hz : 0 ≤ z) (m : ℕ) :
    (y + z) ^ (m + 1) ≤ y ^ (m + 1) + (m + 1) * z * (y + z) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : y ^ (m + 1) ≤ (y + z) ^ (m + 1) := pow_le_pow_left₀ hy (by linarith) _
    have h2 : 0 ≤ y + z := by linarith
    calc (y + z) ^ (m + 1 + 1) = (y + z) * (y + z) ^ (m + 1) := by ring
      _ ≤ (y + z) * (y ^ (m + 1) + (m + 1) * z * (y + z) ^ m) :=
        mul_le_mul_of_nonneg_left ih h2
      _ = y ^ (m + 1 + 1) + z * y ^ (m + 1) + (m + 1) * z * (y + z) ^ (m + 1) := by ring
      _ ≤ y ^ (m + 1 + 1) + z * (y + z) ^ (m + 1) + (m + 1) * z * (y + z) ^ (m + 1) := by
        gcongr
      _ = y ^ (m + 1 + 1) + ((m + 1 : ℕ) + 1 : ℝ) * z * (y + z) ^ (m + 1) := by
        push_cast
        ring

theorem mul_pow_le_bounded (y z u : ℝ) (hy : 0 ≤ y) (hz : 0 ≤ z) (hzu : z ≤ u) (m : ℕ) :
    z * (y + z) ^ m ≤ z * y ^ m + m * u * (z * (y + z) ^ (m - 1)) := by
  rcases m with _ | m
  · simp
  · have := pow_succ_le_add y z hy hz m
    have h2 : 0 ≤ (y + z) ^ m := pow_nonneg (by linarith) _
    simp only [Nat.add_sub_cancel]
    push_cast
    calc z * (y + z) ^ (m + 1) ≤ z * (y ^ (m + 1) + (m + 1) * z * (y + z) ^ m) :=
          mul_le_mul_of_nonneg_left this hz
      _ = z * y ^ (m + 1) + (m + 1) * z * (z * (y + z) ^ m) := by ring
      _ ≤ z * y ^ (m + 1) + (m + 1) * u * (z * (y + z) ^ m) := by
        gcongr

variable {I X α : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq α]

theorem sum_pow_bounded_step (A : Finset α) (C : α → Finset I) (Z : α → (I → X) → ℝ)
    (hC : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Disjoint (C a) (C b))
    (hZ : ∀ a ∈ A, ∀ σ σ', (∀ i ∈ C a, σ i = σ' i) → Z a σ = Z a σ')
    {u : ℝ} (hu0 : 0 ≤ u) (h0 : ∀ a ∈ A, ∀ σ, 0 ≤ Z a σ) (hu : ∀ a ∈ A, ∀ σ, Z a σ ≤ u)
    (j : ℕ) :
    (∑ σ, (∑ a ∈ A, Z a σ) ^ (j + 1)) * Fintype.card (I → X) ≤
      ((∑ a ∈ A, ∑ σ, Z a σ) + j * u * Fintype.card (I → X)) *
        ∑ σ, (∑ a ∈ A, Z a σ) ^ j := by
  set S : (I → X) → ℝ := fun σ => ∑ a ∈ A, Z a σ with hS
  have hS0 : ∀ σ, 0 ≤ S σ := fun σ => Finset.sum_nonneg fun a ha => h0 a ha σ
  have hcard : (0 : ℝ) ≤ Fintype.card (I → X) := Nat.cast_nonneg _
  have hpow : ∀ σ, S σ ^ (j + 1) = ∑ a ∈ A, Z a σ * S σ ^ j := by
    intro σ
    rw [pow_succ, mul_comm, hS, Finset.sum_mul]
  have hone : ∀ a ∈ A, (∑ σ, Z a σ * S σ ^ j) * Fintype.card (I → X) ≤
      (∑ σ, Z a σ) * (∑ σ, S σ ^ j) +
        j * u * Fintype.card (I → X) * ∑ σ, Z a σ * S σ ^ (j - 1) := by
    intro a ha
    set Y : (I → X) → ℝ := fun σ => ∑ b ∈ A.erase a, Z b σ with hY
    have hY0 : ∀ σ, 0 ≤ Y σ := fun σ => Finset.sum_nonneg fun b hb => h0 b (mem_of_mem_erase hb) σ
    have hSY : ∀ σ, S σ = Y σ + Z a σ := by
      intro σ
      show (∑ b ∈ A, Z b σ) = (∑ b ∈ A.erase a, Z b σ) + Z a σ
      rw [← Finset.sum_erase_add _ _ ha]
    have hind : (∑ σ, Z a σ * Y σ ^ j) * Fintype.card (I → X) =
        (∑ σ, Z a σ) * ∑ σ, Y σ ^ j := by
      refine sum_mul_of_disjoint (C a) (hZ a ha) fun σ σ' hσ => ?_
      simp only [hY]
      congr 1
      refine Finset.sum_congr rfl fun b hb => hZ b (mem_of_mem_erase hb) σ σ' fun i hi => ?_
      refine hσ i fun hia => ?_
      exact disjoint_left.mp (hC b (mem_of_mem_erase hb) a ha (ne_of_mem_erase hb)) hi hia
    have hYS : ∑ σ, Y σ ^ j ≤ ∑ σ, S σ ^ j := by
      refine Finset.sum_le_sum fun σ _ => pow_le_pow_left₀ (hY0 σ) ?_ _
      rw [hSY]
      linarith [h0 a ha σ]
    have hpt : ∀ σ, Z a σ * S σ ^ j ≤
        Z a σ * Y σ ^ j + j * u * (Z a σ * S σ ^ (j - 1)) := by
      intro σ
      rw [hSY]
      exact mul_pow_le_bounded _ _ u (hY0 σ) (h0 a ha σ) (hu a ha σ) j
    have hsum : ∑ σ, Z a σ * S σ ^ j ≤
        ∑ σ, Z a σ * Y σ ^ j + j * u * ∑ σ, Z a σ * S σ ^ (j - 1) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun σ _ => hpt σ
    have hZs : 0 ≤ ∑ σ, Z a σ := Finset.sum_nonneg fun σ _ => h0 a ha σ
    calc (∑ σ, Z a σ * S σ ^ j) * Fintype.card (I → X)
        ≤ (∑ σ, Z a σ * Y σ ^ j + j * u * ∑ σ, Z a σ * S σ ^ (j - 1)) *
            Fintype.card (I → X) := mul_le_mul_of_nonneg_right hsum hcard
      _ = (∑ σ, Z a σ) * ∑ σ, Y σ ^ j +
            j * u * Fintype.card (I → X) * ∑ σ, Z a σ * S σ ^ (j - 1) := by
        rw [add_mul, hind]
        ring
      _ ≤ (∑ σ, Z a σ) * (∑ σ, S σ ^ j) +
            j * u * Fintype.card (I → X) * ∑ σ, Z a σ * S σ ^ (j - 1) := by
        gcongr
  have hlast : ∑ a ∈ A, ∑ σ, Z a σ * S σ ^ (j - 1) ≤ ∑ σ, S σ ^ j ∨ j = 0 := by
    rcases j with _ | j
    · exact Or.inr rfl
    · left
      rw [Finset.sum_comm]
      refine le_of_eq (Finset.sum_congr rfl fun σ _ => ?_)
      rw [Nat.add_sub_cancel, pow_succ']
      show _ = (∑ b ∈ A, Z b σ) * S σ ^ j
      rw [Finset.sum_mul]
  calc (∑ σ, S σ ^ (j + 1)) * Fintype.card (I → X)
      = ∑ a ∈ A, (∑ σ, Z a σ * S σ ^ j) * Fintype.card (I → X) := by
        simp only [hpow]
        rw [Finset.sum_comm, Finset.sum_mul]
    _ ≤ ∑ a ∈ A, ((∑ σ, Z a σ) * (∑ σ, S σ ^ j) +
          j * u * Fintype.card (I → X) * ∑ σ, Z a σ * S σ ^ (j - 1)) :=
        Finset.sum_le_sum hone
    _ = (∑ a ∈ A, ∑ σ, Z a σ) * (∑ σ, S σ ^ j) +
          j * u * Fintype.card (I → X) * ∑ a ∈ A, ∑ σ, Z a σ * S σ ^ (j - 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    _ ≤ (∑ a ∈ A, ∑ σ, Z a σ) * (∑ σ, S σ ^ j) +
          j * u * Fintype.card (I → X) * ∑ σ, S σ ^ j := by
        rcases hlast with hl | hl
        · have hju : 0 ≤ (j : ℝ) * u * Fintype.card (I → X) := by positivity
          gcongr
        · subst hl
          simp
    _ = ((∑ a ∈ A, ∑ σ, Z a σ) + j * u * Fintype.card (I → X)) * ∑ σ, S σ ^ j := by ring

end Moments

end B0113
