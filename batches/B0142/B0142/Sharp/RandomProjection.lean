module

public import B0142.Sharp.Rademacher
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace B0142

open Real Finset

variable {K N : ℕ}

noncomputable def rowEmbedding (a : Fin K) (x : Fin N → ℝ) (p : Fin K × Fin N) : ℝ :=
  if p.1 = a then x p.2 / √K else 0

noncomputable def randomProjection (ε : Fin K × Fin N → Bool) (x : Fin N → ℝ) (a : Fin K) : ℝ :=
  ∑ j, rademacher (ε (a, j)) * x j / √K

theorem rowEmbedding_self (a : Fin K) (x : Fin N → ℝ) (j : Fin N) :
    rowEmbedding a x (a, j) = x j / √K := by simp [rowEmbedding]

theorem rowEmbedding_of_ne {a b : Fin K} (hb : b ≠ a) (x : Fin N → ℝ) (j : Fin N) :
    rowEmbedding a x (b, j) = 0 := by simp [rowEmbedding, hb]

theorem randomProjection_eq (ε : Fin K × Fin N → Bool) (x : Fin N → ℝ) (a : Fin K) :
    randomProjection ε x a = ∑ p, rademacher (ε p) * rowEmbedding a x p := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [rowEmbedding_self, mul_div_assoc]
  · intro b _ hb
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [rowEmbedding_of_ne hb, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ a) h

theorem sum_rowEmbedding_mul (a : Fin K) (x y : Fin N → ℝ) :
    ∑ p, rowEmbedding a x p * rowEmbedding a y p = (∑ j, x j * y j) / K := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a, Finset.sum_div]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [rowEmbedding_self, rowEmbedding_self, div_mul_div_comm,
      Real.mul_self_sqrt (Nat.cast_nonneg K)]
  · intro b _ hb
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [rowEmbedding_of_ne hb, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ a) h

theorem sum_sq_rowEmbedding (a : Fin K) (x : Fin N → ℝ) :
    ∑ p, rowEmbedding a x p ^ 2 = (∑ j, x j ^ 2) / K := by
  simp_rw [sq]
  exact sum_rowEmbedding_mul a x x

theorem rowEmbedding_ne_zero {a : Fin K} {x : Fin N → ℝ} {p : Fin K × Fin N}
    (h : rowEmbedding a x p ≠ 0) : p.1 = a := by
  by_contra hp
  exact h (by simp [rowEmbedding, hp])

theorem randomProjection_update {ε : Fin K × Fin N → Bool} {a : Fin K} {p : Fin K × Fin N}
    (hp : p.1 ≠ a) (v : Bool) (x : Fin N → ℝ) :
    randomProjection (Function.update ε p v) x a = randomProjection ε x a := by
  unfold randomProjection
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Function.update_of_ne]
  intro h
  exact hp (by rw [← h])

theorem sum_sq_randomProjection (x : Fin N → ℝ) (a : Fin K) :
    ∑ ε : Fin K × Fin N → Bool, randomProjection ε x a ^ 2 =
      (Fintype.card (Fin K × Fin N → Bool) : ℝ) * ((∑ j, x j ^ 2) / K) := by
  have h := sum_mul_sum_rademacher (F := fun _ ↦ (1 : ℝ)) (rowEmbedding a x) (rowEmbedding a x)
    (fun _ _ _ ↦ rfl)
  simp only [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  simp_rw [randomProjection_eq, sq]
  rw [h, sum_rowEmbedding_mul]

theorem sum_sum_sq_randomProjection (x : Fin N → ℝ) (hK : 0 < K) :
    ∑ ε : Fin K × Fin N → Bool, ∑ a, randomProjection ε x a ^ 2 =
      (Fintype.card (Fin K × Fin N → Bool) : ℝ) * ∑ j, x j ^ 2 := by
  rw [Finset.sum_comm]
  simp_rw [sum_sq_randomProjection]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  field_simp

theorem sum_pow_four_randomProjection_le (x : Fin N → ℝ) (a : Fin K) :
    ∑ ε : Fin K × Fin N → Bool, randomProjection ε x a ^ 4 ≤
      (Fintype.card (Fin K × Fin N → Bool) : ℝ) * (80 * ((∑ j, x j ^ 2) / K) ^ 2) := by
  simp_rw [randomProjection_eq]
  rw [← sum_sq_rowEmbedding]
  exact sum_pow_four_rademacher_le _

theorem sum_sq_inner_randomProjection_le (x y : Fin N → ℝ) (hK : 0 < K) :
    ∑ ε : Fin K × Fin N → Bool,
        (∑ a, randomProjection ε x a * randomProjection ε y a) ^ 2 ≤
      (Fintype.card (Fin K × Fin N → Bool) : ℝ) *
        ((∑ j, x j * y j) ^ 2 + 40 * ((∑ j, x j ^ 2) ^ 2 + (∑ j, y j ^ 2) ^ 2) / K) := by
  set c := (Fintype.card (Fin K × Fin N → Bool) : ℝ) with hc
  set s := ∑ j, x j * y j with hs
  set A := (∑ j, x j ^ 2) with hA
  set B := (∑ j, y j ^ 2) with hB
  have hK' : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hc0 : 0 ≤ c := card_fun_bool_pos.le
  have hdiag : ∀ a : Fin K, ∑ ε : Fin K × Fin N → Bool,
      (randomProjection ε x a * randomProjection ε y a) *
        (randomProjection ε x a * randomProjection ε y a) ≤
      c * (40 * (A ^ 2 + B ^ 2) / K ^ 2) := fun a ↦ by
    have h1 := sum_pow_four_randomProjection_le x a
    have h2 := sum_pow_four_randomProjection_le y a
    rw [← hc, ← hA] at h1
    rw [← hc, ← hB] at h2
    have h3 : ∀ ε : Fin K × Fin N → Bool,
        (randomProjection ε x a * randomProjection ε y a) *
          (randomProjection ε x a * randomProjection ε y a) ≤
        (randomProjection ε x a ^ 4 + randomProjection ε y a ^ 4) / 2 := fun ε ↦ by
      nlinarith [sq_nonneg (randomProjection ε x a ^ 2 - randomProjection ε y a ^ 2)]
    calc ∑ ε : Fin K × Fin N → Bool, (randomProjection ε x a * randomProjection ε y a) *
          (randomProjection ε x a * randomProjection ε y a) ≤
          ∑ ε : Fin K × Fin N → Bool,
            (randomProjection ε x a ^ 4 + randomProjection ε y a ^ 4) / 2 :=
          Finset.sum_le_sum fun ε _ ↦ h3 ε
      _ = ((∑ ε : Fin K × Fin N → Bool, randomProjection ε x a ^ 4) +
            ∑ ε : Fin K × Fin N → Bool, randomProjection ε y a ^ 4) / 2 := by
          rw [← Finset.sum_add_distrib, Finset.sum_div]
      _ ≤ (c * (80 * (A / K) ^ 2) + c * (80 * (B / K) ^ 2)) / 2 := by linarith
      _ = c * (40 * (A ^ 2 + B ^ 2) / K ^ 2) := by
          field_simp
          ring
  have hoff : ∀ a b : Fin K, a ≠ b → ∑ ε : Fin K × Fin N → Bool,
      (randomProjection ε x a * randomProjection ε y a) *
        (randomProjection ε x b * randomProjection ε y b) = c * (s / K) ^ 2 := fun a b hab ↦ by
    have h := sum_mul_sum_rademacher
      (F := fun ε ↦ randomProjection ε x a * randomProjection ε y a)
      (rowEmbedding b x) (rowEmbedding b y) fun p hp ε ↦ by
        have hpb := rowEmbedding_ne_zero hp
        have hpa : p.1 ≠ a := fun h ↦ hab (h ▸ hpb)
        simp only [randomProjection_update hpa]
    have h1 := sum_mul_sum_rademacher (F := fun _ ↦ (1 : ℝ)) (rowEmbedding a x)
      (rowEmbedding a y) (fun _ _ _ ↦ rfl)
    simp only [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
    simp_rw [← randomProjection_eq] at h h1
    rw [h, h1, sum_rowEmbedding_mul, sum_rowEmbedding_mul, ← hs, ← hc]
    ring
  have hle : ∀ a b : Fin K, ∑ ε : Fin K × Fin N → Bool,
      (randomProjection ε x a * randomProjection ε y a) *
        (randomProjection ε x b * randomProjection ε y b) ≤
      c * (s / K) ^ 2 + if a = b then c * (40 * (A ^ 2 + B ^ 2) / K ^ 2) else 0 := by
    intro a b
    by_cases hab : a = b
    · subst hab
      simp only [eq_self, ite_true]
      have := hdiag a
      have : 0 ≤ c * (s / K) ^ 2 := mul_nonneg hc0 (sq_nonneg _)
      linarith
    · simp only [hab, ite_false]
      rw [hoff a b hab, add_zero]
  calc ∑ ε : Fin K × Fin N → Bool,
        (∑ a, randomProjection ε x a * randomProjection ε y a) ^ 2 =
        ∑ a, ∑ b, ∑ ε : Fin K × Fin N → Bool,
          (randomProjection ε x a * randomProjection ε y a) *
            (randomProjection ε x b * randomProjection ε y b) := by
        simp_rw [sq, Finset.sum_mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ ≤ ∑ a : Fin K, ∑ b : Fin K,
          (c * (s / K) ^ 2 + if a = b then c * (40 * (A ^ 2 + B ^ 2) / K ^ 2) else 0) :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hle a b
    _ = K * (K * (c * (s / K) ^ 2)) + K * (c * (40 * (A ^ 2 + B ^ 2) / K ^ 2)) := by
        simp_rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = c * (s ^ 2 + 40 * (A ^ 2 + B ^ 2) / K) := by
        field_simp

theorem sum_indicator_randomProjection_le (x : Fin N → ℝ) (hx : ∑ j, x j ^ 2 ≤ 1)
    (hK : 0 < K) (a : Fin K) {r : ℝ} (hr : 0 ≤ r) :
    ∑ ε : Fin K × Fin N → Bool, (if r < |randomProjection ε x a| then (1 : ℝ) else 0) ≤
      (Fintype.card (Fin K × Fin N → Bool) : ℝ) * (2 * exp (-(r ^ 2 / 2))) := by
  have hu : ∑ p, rowEmbedding a x p ^ 2 ≤ 1 := by
    rw [sum_sq_rowEmbedding, div_le_one (Nat.cast_pos.2 hK)]
    exact hx.trans (by exact_mod_cast hK)
  simp_rw [randomProjection_eq]
  exact sum_indicator_rademacher_le _ hu hr

theorem sum_sq_sub_randomProjection_le (x : Fin N → ℝ) (hx : ∑ j, x j ^ 2 ≤ 1)
    (hK : 0 < K) (a : Fin K) (r : ℝ) :
    ∑ ε : Fin K × Fin N → Bool, max (|randomProjection ε x a| - r) 0 ^ 2 ≤
      (Fintype.card (Fin K × Fin N → Bool) : ℝ) * (7 * exp (-r)) := by
  have hu : ∑ p, rowEmbedding a x p ^ 2 ≤ 1 := by
    rw [sum_sq_rowEmbedding, div_le_one (Nat.cast_pos.2 hK)]
    exact hx.trans (by exact_mod_cast hK)
  simp_rw [randomProjection_eq]
  exact sum_sq_sub_rademacher_le _ hu r

end B0142
