module

public import B0039.Info.Entropy

@[expose] public section

namespace B0039

noncomputable section

section Pi

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]

theorem sum_prod_coord (μ : ι → A → ℝ) (hμ : ∀ i, ∑ a, μ i a = 1) (c : ι) (g : A → ℝ) :
    ∑ u : ι → A, (∏ i, μ i (u i)) * g (u c) = ∑ a, μ c a * g a := by
  have e : ∀ u : ι → A, (∏ i, μ i (u i)) * g (u c) =
      ∏ i, (μ i (u i) * if i = c then g (u i) else 1) := by
    intro u
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp
  rw [Finset.sum_congr rfl fun u _ => e u,
    ← Fintype.prod_sum (fun i a => μ i a * if i = c then g a else 1), Finset.prod_eq_single c]
  · simp
  · intro i _ hi
    simp [hi, hμ i]
  · intro h
    exact absurd (Finset.mem_univ c) h

theorem sum_prod_one (μ : ι → A → ℝ) (hμ : ∀ i, ∑ a, μ i a = 1) :
    ∑ u : ι → A, ∏ i, μ i (u i) = 1 := by
  rw [← Fintype.prod_sum]
  simp [hμ]

theorem sum_prod_coord2 (μ : ι → A → ℝ) (hμ : ∀ i, ∑ a, μ i a = 1) {c c' : ι} (hcc : c ≠ c')
    (g g' : A → ℝ) :
    ∑ u : ι → A, (∏ i, μ i (u i)) * (g (u c) * g' (u c')) =
      (∑ a, μ c a * g a) * ∑ a, μ c' a * g' a := by
  have e : ∀ u : ι → A, (∏ i, μ i (u i)) * (g (u c) * g' (u c')) =
      ∏ i, (μ i (u i) * ((if i = c then g (u i) else 1) * (if i = c' then g' (u i) else 1))) := by
    intro u
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq',
      Finset.prod_ite_eq']
    simp
  rw [Finset.sum_congr rfl fun u _ => e u,
    ← Fintype.prod_sum (fun i a => μ i a *
      ((if i = c then g a else 1) * (if i = c' then g' a else 1))),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ c),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hcc.symm, Finset.mem_univ c'⟩)]
  have h1 : ∏ x ∈ (Finset.univ.erase c).erase c', ∑ a, μ x a *
      ((if x = c then g a else 1) * (if x = c' then g' a else 1)) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hi1 : i ≠ c' := Finset.ne_of_mem_erase hi
    have hi2 : i ≠ c := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
    simp [hi1, hi2, hμ i]
  rw [h1, mul_one]
  simp [hcc, hcc.symm]

theorem sum_resample (μ : A → ℝ) (hμ : ∑ a, μ a = 1) (c : ι) (Φ : (ι → A) → ℝ) :
    ∑ u : ι → A, (∏ i, μ (u i)) * ∑ x, μ x * Φ (Function.update u c x) =
      ∑ u : ι → A, (∏ i, μ (u i)) * Φ u := by
  let e : (ι → A) × A ≃ (ι → A) × A :=
    { toFun := fun p => (Function.update p.1 c p.2, p.1 c)
      invFun := fun p => (Function.update p.1 c p.2, p.1 c)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hw : ∀ (u : ι → A) (x : A), (∏ i, μ (u i)) * μ x =
      (∏ i, μ (Function.update u c x i)) * μ (u c) := by
    intro u x
    have h1 := Finset.mul_prod_erase Finset.univ (fun i => μ (u i)) (Finset.mem_univ c)
    have h2 := Finset.mul_prod_erase Finset.univ (fun i => μ (Function.update u c x i))
      (Finset.mem_univ c)
    have h3 : ∏ i ∈ Finset.univ.erase c, μ (Function.update u c x i) =
        ∏ i ∈ Finset.univ.erase c, μ (u i) :=
      Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    simp only [Function.update_self] at h2
    rw [← h1, ← h2, h3]
    ring
  calc ∑ u : ι → A, (∏ i, μ (u i)) * ∑ x, μ x * Φ (Function.update u c x)
      = ∑ p : (ι → A) × A, (∏ i, μ (p.1 i)) * μ p.2 * Φ (Function.update p.1 c p.2) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u _ => ?_
        dsimp only
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ p : (ι → A) × A, (∏ i, μ (Function.update p.1 c p.2 i)) * μ (p.1 c) *
          Φ (Function.update p.1 c p.2) := Finset.sum_congr rfl fun p _ => by rw [hw]
    _ = ∑ p : (ι → A) × A, (∏ i, μ (p.1 i)) * μ p.2 * Φ p.1 :=
        Equiv.sum_comp e (fun p => (∏ i, μ (p.1 i)) * μ p.2 * Φ p.1)
    _ = ∑ u : ι → A, (∏ i, μ (u i)) * Φ u := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u _ => ?_
        dsimp only
        rw [← Finset.sum_mul, ← Finset.mul_sum, hμ, mul_one]

theorem var_sum_gen (μ : A → ℝ) (hμ : ∑ a, μ a = 1) (g : ι → A → ℝ) :
    ∑ u : ι → A, (∏ i, μ (u i)) * (∑ i, (g i (u i) - ∑ a, μ a * g i a)) ^ 2 =
      ∑ i, ∑ a, μ a * (g i a - ∑ b, μ b * g i b) ^ 2 := by
  have hdiag : ∀ i j : ι, ∑ u : ι → A, (∏ l, μ (u l)) *
      ((g i (u i) - ∑ a, μ a * g i a) * (g j (u j) - ∑ a, μ a * g j a)) =
      if i = j then ∑ a, μ a * (g i a - ∑ b, μ b * g i b) ^ 2 else 0 := by
    intro i j
    split_ifs with hij
    · rw [← hij]
      have := sum_prod_coord (fun _ => μ) (fun _ => hμ) i
        (fun a => (g i a - ∑ b, μ b * g i b) ^ 2)
      simp only [sq] at this ⊢
      exact this
    · rw [sum_prod_coord2 (fun _ => μ) (fun _ => hμ) hij (fun a => g i a - ∑ b, μ b * g i b)
        (fun a => g j a - ∑ b, μ b * g j b)]
      have h0 : ∑ a, μ a * (g i a - ∑ b, μ b * g i b) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ, one_mul]
        ring
      rw [h0, zero_mul]
  calc ∑ u : ι → A, (∏ i, μ (u i)) * (∑ i, (g i (u i) - ∑ a, μ a * g i a)) ^ 2
      = ∑ u : ι → A, ∑ i, ∑ j, (∏ l, μ (u l)) *
          ((g i (u i) - ∑ a, μ a * g i a) * (g j (u j) - ∑ a, μ a * g j a)) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    _ = ∑ i, ∑ j, ∑ u : ι → A, (∏ l, μ (u l)) *
          ((g i (u i) - ∑ a, μ a * g i a) * (g j (u j) - ∑ a, μ a * g j a)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ i, ∑ a, μ a * (g i a - ∑ b, μ b * g i b) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [hdiag]
        simp

theorem chebyshev_gen (μ : A → ℝ) (hμ0 : ∀ a, 0 ≤ μ a) (hμ : ∑ a, μ a = 1)
    (g : ι → A → ℝ) {t : ℝ} (ht : 0 < t) :
    ∑ u : ι → A, (∏ i, μ (u i)) *
        (if t ≤ |∑ i, (g i (u i) - ∑ a, μ a * g i a)| then 1 else 0) ≤
      (∑ i, ∑ a, μ a * (g i a - ∑ b, μ b * g i b) ^ 2) / t ^ 2 := by
  have hind : ∀ u : ι → A, (if t ≤ |∑ i, (g i (u i) - ∑ a, μ a * g i a)| then (1 : ℝ) else 0) ≤
      (∑ i, (g i (u i) - ∑ a, μ a * g i a)) ^ 2 / t ^ 2 := by
    intro u
    split_ifs with h
    · rw [le_div_iff₀ (by positivity), one_mul]
      have h1 : t ^ 2 ≤ |∑ i, (g i (u i) - ∑ a, μ a * g i a)| ^ 2 := pow_le_pow_left₀ ht.le h 2
      rwa [sq_abs] at h1
    · positivity
  have hp : ∀ u : ι → A, 0 ≤ ∏ i, μ (u i) := fun u => Finset.prod_nonneg fun i _ => hμ0 _
  calc ∑ u : ι → A, (∏ i, μ (u i)) *
        (if t ≤ |∑ i, (g i (u i) - ∑ a, μ a * g i a)| then 1 else 0)
      ≤ ∑ u : ι → A, (∏ i, μ (u i)) * ((∑ i, (g i (u i) - ∑ a, μ a * g i a)) ^ 2 / t ^ 2) :=
        Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hind u) (hp u)
    _ = (∑ u : ι → A, (∏ i, μ (u i)) * (∑ i, (g i (u i) - ∑ a, μ a * g i a)) ^ 2) / t ^ 2 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun u _ => by ring
    _ = _ := by rw [var_sum_gen μ hμ g]

end Pi

end

end B0039
