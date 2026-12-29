module

public import B0179.Transport.Discount

@[expose] public noncomputable section

namespace B0179

open B0177

namespace Discount

theorem ratio_le {b α P Z : ℝ} (hb : 8 ≤ b) (ha : α ∈ Set.Icc (0 : ℝ) 1)
    (p s y β x z E : ℕ → ℝ)
    (hp : BddAbove (Set.range p)) (hy : ∀ i, 0 ≤ y i) (hx : ∀ i, 0 ≤ x i)
    (he : ∀ i, 0 ≤ E i) (hg : ∀ i, E (i + 1) ≤ 4 * E i)
    (hP : P ≤ p 0 + E 0) (hZ : y 0 ≤ Z + E 0)
    (hβ : ∀ i, α ≤ 2 * β i) (hval : ∀ i, β i * x i ≤ z i + E i)
    (hs : ∀ i, p i ≤ s i + p (i + 1) / b + E i) (ht : ∀ i, s i ≤ x i + E i)
    (hz : ∀ i, y (i + 1) / b + z i ≤ y i + E i) :
    α * P ≤ 2 * Z + 19 * E 0 := by
  let f (i : ℕ) := α * p i - 2 * y i
  have hf : BddAbove (Set.range f) := by
    obtain ⟨M, hM⟩ := hp
    refine ⟨α * M, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact (sub_le_self _ (mul_nonneg (by norm_num) (hy i))).trans
      (mul_le_mul_of_nonneg_left (hM (Set.mem_range_self i)) ha.1)
  have step (i : ℕ) : f i ≤ f (i + 1) / b + 8 * E i := by
    unfold f
    rw [sub_div, mul_div_assoc, mul_div_assoc]
    have h₁ := mul_le_mul_of_nonneg_left (hs i) ha.1
    have h₂ := mul_le_mul_of_nonneg_left (ht i) ha.1
    have h₃ := mul_le_mul_of_nonneg_right (hβ i) (hx i)
    have h₄ := mul_le_mul_of_nonneg_right ha.2 (he i)
    linarith [hz i, hval i, he i]
  have h := infinite_bound hb f E hf he hg step
  unfold f at h
  linarith [mul_le_mul_of_nonneg_left hP ha.1, mul_le_mul_of_nonneg_right ha.2 (he 0)]

theorem computation_bound {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ) (D n t : ℕ)
    (x y v c d : ℕ → ℝ) (hy : 0 ≤ y t) (hv : ∀ j, v j ∈ Set.Icc (0 : ℝ) 1)
    (hc : ∀ j, 1 ≤ c j) (ht : v t = 0) (hd : ∀ j, j < t → c j * v j = d j + v (j + 1))
    (hf : ∀ j, j < t → 2 ^ (D + 4) * x j ≤ x (j + 1) + error K δ D (n + D * (j + 1)))
    (hr : ∀ j, j < t → y (j + 1) + 2 ^ (D + 4) * d j * x j ≤
      2 ^ (D + 4) * c j * y j + error K δ D (n + D * (j + 1))) :
    v 0 * x 0 ≤ y 0 + error K δ D (n + D) := by
  have hb : (8 : ℝ) ≤ 2 ^ (D + 4) :=
    le_trans (show (8 : ℝ) ≤ 2 ^ 4 by norm_num) (pow_le_pow_right₀ (by norm_num) (by omega))
  let E (j : ℕ) := error K δ D (n + D * (j + 1))
  have hg (j : ℕ) : 8 * E (j + 1) ≤ 2 ^ (D + 4) * E j := by
    unfold E
    rw [Nat.mul_add D (j + 1), Nat.mul_one, ← Nat.add_assoc]
    exact error_add hK hδ _ _
  have := finite_bound hb x y v c d E t hy hv hc (fun _ => error_nonneg hK hδ _ _) hg ht hd hf hr
  simpa only [E, zero_add, Nat.mul_one] using this

end Discount

end B0179
