module

public import B0118.SwapEnergy.Basic

@[expose] public section

namespace B0118

open Finset Function

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {p : ℕ}

theorem sum_star_sub_mul_sub (ψ : (V → Fin p) → ℂ) (a b g h : Equiv.Perm V) :
    ∑ c, star (ψ (c ∘ a) - ψ (c ∘ b)) * (ψ (c ∘ g) - ψ (c ∘ h)) =
      correlation ψ (a⁻¹ * g) - correlation ψ (a⁻¹ * h) - correlation ψ (b⁻¹ * g) +
        correlation ψ (b⁻¹ * h) := by
  simp only [star_sub, sub_mul, mul_sub, Finset.sum_sub_distrib, sum_star_comp_mul_comp]
  ring

def swapDifference (ψ : (V → Fin p) → ℂ) (k i : V) (c : V → Fin p) : ℂ :=
  ψ (c ∘ ⇑(1 : Equiv.Perm V)) - ψ (c ∘ Equiv.swap i k)

theorem inner_swapDifference (ψ : (V → Fin p) → ℂ) (k i j : V) :
    ∑ c, star (swapDifference ψ k i c) * swapDifference ψ k j c =
      correlation ψ 1 - correlation ψ (Equiv.swap j k) - correlation ψ (Equiv.swap i k) +
        correlation ψ (Equiv.swap i k * Equiv.swap j k) := by
  have h := sum_star_sub_mul_sub ψ 1 (Equiv.swap i k) 1 (Equiv.swap j k)
  simp only [inv_one, one_mul, Equiv.swap_inv, mul_one] at h
  exact h

theorem inner_swapDifference_swap (ψ : (V → Fin p) → ℂ) (k i j : V) :
    ∑ c, star (swapDifference ψ k i c) * swapDifference ψ k j (c ∘ Equiv.swap i j) =
      correlation ψ (Equiv.swap i j) - correlation ψ (Equiv.swap i j * Equiv.swap j k) -
        correlation ψ (Equiv.swap i k * Equiv.swap i j) +
          correlation ψ (Equiv.swap i k * (Equiv.swap i j * Equiv.swap j k)) := by
  have h := sum_star_sub_mul_sub ψ 1 (Equiv.swap i k) (Equiv.swap i j)
    (Equiv.swap i j * Equiv.swap j k)
  simp only [inv_one, one_mul, Equiv.swap_inv] at h
  exact h

theorem sum_update_indicator (H : (V → Fin p) → ℂ) (i : V) (a b : Fin p) :
    ∑ c, (if c i = a then H (update c i b) else 0) = ∑ c, if c i = b then H c else 0 := by
  have hinv : Function.Involutive (fun c : V → Fin p => update c i (Equiv.swap a b (c i))) :=
    fun c => by simp
  refine Fintype.sum_bijective _ hinv.bijective _ _ (fun c => ?_)
  simp only [update_self]
  by_cases h : c i = a
  · simp [h]
  · have h' : ¬ Equiv.swap a b (c i) = b := fun h' =>
      h ((Equiv.swap_apply_eq_iff.mp h').trans (Equiv.swap_apply_right a b))
    simp only [h, h', ↓reduceIte]

theorem sum_sum_update (H : (V → Fin p) → ℂ) (i : V) :
    ∑ b, ∑ c, H (update c i b) = p * ∑ c, H c := by
  have h1 : ∀ b, ∑ c, H (update c i b) =
      ∑ a : Fin p, ∑ c, if c i = a then H (update c i b) else 0 := by
    intro b
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp
  calc ∑ b, ∑ c, H (update c i b) = ∑ b, (p : ℂ) * ∑ c, if c i = b then H c else 0 := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [h1 b]
        simp_rw [sum_update_indicator H i _ b]
        simp [Finset.sum_const]
    _ = p * ∑ c, H c := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp

theorem sum_indicator_diagonal (φ χ : (V → Fin p) → ℂ) (i : V) :
    ∑ x : Fin p × Fin p × (V → Fin p),
      star (if x.2.2 i = x.1 then φ (update x.2.2 i x.2.1) else 0) *
        (if x.2.2 i = x.1 then χ (update x.2.2 i x.2.1) else 0) =
      p * ∑ c, star (φ c) * χ c := by
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun b _ => ?_).trans (sum_sum_update (fun c => star (φ c) * χ c) i)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single (c i)]
  · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

omit [Fintype V] in
theorem update_comp_swap (c : V → Fin p) (i j : V) (b : Fin p) (hij : i ≠ j) (hc : c j = c i) :
    update c j b = update c i b ∘ Equiv.swap i j := by
  funext z
  rcases eq_or_ne z i with rfl | hzi
  · simp [Equiv.swap_apply_left, update_of_ne hij, update_of_ne hij.symm, hc]
  rcases eq_or_ne z j with rfl | hzj
  · simp [Equiv.swap_apply_right]
  · simp [Equiv.swap_apply_of_ne_of_ne hzi hzj, update_of_ne hzi, update_of_ne hzj]

theorem sum_indicator_offDiagonal (φ χ : (V → Fin p) → ℂ) (i j : V) (hij : i ≠ j) :
    ∑ x : Fin p × Fin p × (V → Fin p),
      star (if x.2.2 i = x.1 then φ (update x.2.2 i x.2.1) else 0) *
        (if x.2.2 j = x.1 then χ (update x.2.2 j x.2.1) else 0) =
      ∑ c, star (φ c) * χ (c ∘ Equiv.swap i j) := by
  have step : ∀ (b : Fin p) (c : V → Fin p),
      ∑ a, star (if c i = a then φ (update c i b) else 0) *
        (if c j = a then χ (update c j b) else 0) =
      if c j = c i then star (φ (update c i b)) * χ (update c j b) else 0 := by
    intro b c
    rw [Finset.sum_eq_single (c i)]
    · by_cases h : c j = c i <;> simp [h]
    · intro a _ ha
      simp [Ne.symm ha]
    · simp
  simp only [Fintype.sum_prod_type]
  calc _ = ∑ b, ∑ c, if c j = c i then star (φ (update c i b)) * χ (update c j b) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => step b c
    _ = ∑ x ∈ (univ : Finset (Fin p × (V → Fin p))).filter (fun x => x.2 j = x.2 i),
          star (φ (update x.2 i x.1)) * χ (update x.2 j x.1) := by
        simp only [Finset.sum_filter, Fintype.sum_prod_type]
    _ = ∑ c, star (φ c) * χ (c ∘ Equiv.swap i j) := by
        refine Finset.sum_nbij' (fun x => update x.2 i x.1) (fun c => (c i, update c i (c j)))
          ?_ ?_ ?_ ?_ ?_
        · simp
        · intro c _
          simp [Finset.mem_filter, update_of_ne hij.symm]
        · rintro ⟨b, c⟩ hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          simp [update_of_ne hij.symm, ← hx]
        · intro c _
          simp
        · rintro ⟨b, c⟩ hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          simp only
          rw [update_comp_swap c i j b hij hx]

omit [Fintype V] in
theorem swap_mul_swap_eq_of_ne {i j k : V} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Equiv.swap i j * Equiv.swap j k = Equiv.swap i k * Equiv.swap i j := by
  ext x
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

omit [Fintype V] in
theorem swap_mul_swap_eq_of_ne' {i j k : V} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Equiv.swap j k * Equiv.swap i k = Equiv.swap i j * Equiv.swap j k := by
  ext x
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

theorem correlation_combination (ψ : (V → Fin p) → ℂ) {i j : V} (k : V) (hij : i ≠ j) :
    2 * (correlation ψ (Equiv.swap i k * Equiv.swap j k)).re -
        (correlation ψ (Equiv.swap i j * Equiv.swap j k)).re -
        (correlation ψ (Equiv.swap i k * Equiv.swap i j)).re +
        (correlation ψ (Equiv.swap i k * (Equiv.swap i j * Equiv.swap j k))).re =
      (correlation ψ (Equiv.swap i j)).re := by
  have hself : ∀ a : V, Equiv.swap a a = (1 : Equiv.Perm V) := fun a => Equiv.swap_self a
  by_cases hik : i = k
  · rw [← hik]
    simp only [hself, one_mul, mul_one, Equiv.swap_comm j i, Equiv.swap_mul_self]
    ring
  by_cases hjk : j = k
  · rw [← hjk]
    simp only [hself, mul_one, Equiv.swap_mul_self]
    ring
  have h1 := swap_mul_swap_eq_of_ne hij hik hjk
  have h2 : Equiv.swap i k * (Equiv.swap i j * Equiv.swap j k) = Equiv.swap i j := by
    rw [h1, ← mul_assoc, Equiv.swap_mul_self, one_mul]
  have h3 : (Equiv.swap i k * Equiv.swap j k)⁻¹ = Equiv.swap i j * Equiv.swap j k := by
    rw [mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv, swap_mul_swap_eq_of_ne' hij hik hjk]
  rw [h2, ← h1, ← re_correlation_inv ψ (Equiv.swap i k * Equiv.swap j k), h3]
  ring

theorem pair_identity (ψ : (V → Fin p) → ℂ) (k i j : V) (hij : i ≠ j) :
    2 * (∑ c, star (swapDifference ψ k i c) * swapDifference ψ k j c).re +
        (∑ c, star (swapDifference ψ k i c) * swapDifference ψ k j (c ∘ Equiv.swap i j)).re =
      2 * (swapEnergy p ψ i k + swapEnergy p ψ j k - swapEnergy p ψ i j) := by
  rw [inner_swapDifference, inner_swapDifference_swap, swapEnergy_eq, swapEnergy_eq,
    swapEnergy_eq]
  have h := correlation_combination ψ k hij
  simp only [Complex.add_re, Complex.sub_re]
  linarith

theorem diagonal_identity (ψ : (V → Fin p) → ℂ) (k i : V) :
    (∑ c, star (swapDifference ψ k i c) * swapDifference ψ k i c).re = 2 * swapEnergy p ψ i k := by
  rw [inner_swapDifference, Equiv.swap_mul_self, swapEnergy_eq]
  simp only [Complex.add_re, Complex.sub_re]
  ring

def gramVector (ψ : (V → Fin p) → ℂ) (k i : V) (x : Fin p × Fin p × (V → Fin p)) : ℂ :=
  if x.2.2 i = x.1 then swapDifference ψ k i (update x.2.2 i x.2.1) else 0

theorem gram_identity (ψ : (V → Fin p) → ℂ) (k i j : V) :
    2 * (∑ c, star (swapDifference ψ k i c) * swapDifference ψ k j c).re +
        (∑ x, star (gramVector ψ k i x) * gramVector ψ k j x).re =
      2 * (swapEnergy p ψ i k + swapEnergy p ψ j k - swapEnergy p ψ i j) +
        if i = j then 2 * p * swapEnergy p ψ i k else 0 := by
  simp only [gramVector]
  rcases eq_or_ne i j with rfl | hij
  · rw [sum_indicator_diagonal, ← Complex.ofReal_natCast, Complex.re_ofReal_mul,
      diagonal_identity, swapEnergy_self]
    simp only [eq_self, ite_true]
    ring
  · rw [sum_indicator_offDiagonal _ _ i j hij]
    simp only [hij, ite_false, add_zero]
    exact pair_identity ψ k i j hij

theorem quadratic_le_vertex_weighted : ∀ (V : Type) [Fintype V] [DecidableEq V] (p : ℕ), 2 ≤ p →
    ∀ (ψ : (V → Fin p) → ℂ) (k : V) (u : V → ℝ), ∑ i, u i = 0 →
      ∑ i, ∑ j, u i * u j * swapEnergy p ψ i j ≤ (p : ℝ) * ∑ i, swapEnergy p ψ i k * u i ^ 2 := by
  intro V _ _ p _ ψ k u hu
  have hX := gram_nonneg u (swapDifference ψ k)
  have hY := gram_nonneg u (gramVector ψ k)
  have hsum : 0 ≤ ∑ i, ∑ j, u i * u j *
      (2 * (swapEnergy p ψ i k + swapEnergy p ψ j k - swapEnergy p ψ i j) +
        if i = j then 2 * p * swapEnergy p ψ i k else 0) := by
    have h : ∀ i j, u i * u j *
        (2 * (swapEnergy p ψ i k + swapEnergy p ψ j k - swapEnergy p ψ i j) +
          if i = j then 2 * p * swapEnergy p ψ i k else 0) =
        2 * (u i * u j * (∑ c, star (swapDifference ψ k i c) * swapDifference ψ k j c).re) +
          u i * u j * (∑ x, star (gramVector ψ k i x) * gramVector ψ k j x).re := by
      intro i j
      rw [← gram_identity ψ k i j]
      ring
    simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  have S1 : ∑ i, ∑ j, u i * u j * swapEnergy p ψ i k =
      (∑ i, u i * swapEnergy p ψ i k) * ∑ j, u j := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have S2 : ∑ i, ∑ j, u i * u j * swapEnergy p ψ j k =
      (∑ i, u i) * ∑ j, u j * swapEnergy p ψ j k := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have S3 : ∑ i, ∑ j, u i * u j * (if i = j then 2 * p * swapEnergy p ψ i k else 0) =
      2 * p * ∑ i, swapEnergy p ψ i k * u i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  have hexp : ∑ i, ∑ j, u i * u j *
      (2 * (swapEnergy p ψ i k + swapEnergy p ψ j k - swapEnergy p ψ i j) +
        if i = j then 2 * p * swapEnergy p ψ i k else 0) =
      2 * (∑ i, ∑ j, u i * u j * swapEnergy p ψ i k) +
        2 * (∑ i, ∑ j, u i * u j * swapEnergy p ψ j k) -
        2 * (∑ i, ∑ j, u i * u j * swapEnergy p ψ i j) +
          ∑ i, ∑ j, u i * u j * (if i = j then 2 * p * swapEnergy p ψ i k else 0) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hexp, S1, S2, S3, hu] at hsum
  simp only [mul_zero, zero_mul, add_zero, zero_sub] at hsum
  linarith

end

end B0118
