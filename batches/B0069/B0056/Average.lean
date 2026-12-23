module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

namespace B0056

open Finset
open scoped BigOperators ComplexConjugate

theorem conj_expect {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    conj (𝔼 i ∈ s, f i) = 𝔼 i ∈ s, conj (f i) := by
  simp only [Finset.expect_eq_sum_div_card, map_div₀, map_sum, map_natCast]

theorem expect_prod_type {α β M : Type*} [Fintype α] [Fintype β] [AddCommMonoid M]
    [Module ℚ≥0 M] (f : α × β → M) : 𝔼 z, f z = 𝔼 a, 𝔼 b, f (a, b) := by
  rw [← Finset.univ_product_univ, Finset.expect_product]

theorem expect_fin_cons {G M : Type*} [Fintype G] [AddCommMonoid M] [Module ℚ≥0 M] (n : ℕ)
    (f : (Fin (n + 1) → G) → M) : 𝔼 h, f h = 𝔼 a, 𝔼 h' : Fin n → G, f (Fin.cons a h') := by
  rw [← Fintype.expect_equiv (Fin.consEquiv fun _ => G) (fun p => f (Fin.cons p.1 p.2)) f
    (fun _ => rfl), expect_prod_type]

theorem expect_add_right {G M : Type*} [AddCommGroup G] [Fintype G] [AddCommMonoid M]
    [Module ℚ≥0 M] (f : G → M) (a : G) : 𝔼 x, f (x + a) = 𝔼 x, f x :=
  Fintype.expect_equiv (Equiv.addRight a) _ _ (fun _ => rfl)

theorem expect_sub_right {G M : Type*} [AddCommGroup G] [Fintype G] [AddCommMonoid M]
    [Module ℚ≥0 M] (f : G → M) (a : G) : 𝔼 x, f (x - a) = 𝔼 x, f x :=
  Fintype.expect_equiv (Equiv.subRight a) _ _ (fun _ => rfl)

theorem expect_comm_three {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [AddCommMonoid M] [Module ℚ≥0 M] (f : α → β → γ → M) :
    𝔼 a, 𝔼 b, 𝔼 c, f a b c = 𝔼 c, 𝔼 b, 𝔼 a, f a b c := by
  calc 𝔼 a, 𝔼 b, 𝔼 c, f a b c = 𝔼 a, 𝔼 c, 𝔼 b, f a b c :=
        Finset.expect_congr rfl fun a _ => Finset.expect_comm _ _ _
    _ = 𝔼 c, 𝔼 a, 𝔼 b, f a b c := Finset.expect_comm _ _ _
    _ = 𝔼 c, 𝔼 b, 𝔼 a, f a b c :=
        Finset.expect_congr rfl fun c _ => Finset.expect_comm _ _ _

theorem exists_norm_expect_le {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℂ) :
    ∃ i, ‖𝔼 j, f j‖ ≤ ‖f i‖ := by
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_le_of_le_expect univ_nonempty (RCLike.norm_expect_le (K := ℝ) (f := f))
  exact ⟨i, hi⟩

theorem pow_expect_le_expect_pow {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (n : ℕ) : (𝔼 i, f i) ^ n ≤ 𝔼 i, f i ^ n := by
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h := Real.pow_arith_mean_le_arith_mean_pow univ (fun _ => (Fintype.card ι : ℝ)⁻¹) f
    (fun _ _ => by positivity) (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ hc.ne']) (fun i _ => hf i) n
  simpa only [Fintype.expect_eq_sum_div_card, ← Finset.mul_sum, div_eq_inv_mul] using h

theorem sq_expect_le_expect_sq {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (𝔼 i, f i) ^ 2 ≤ 𝔼 i, f i ^ 2 := by
  have h := Finset.expect_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) f
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Finset.univ_eq_empty]
  simpa [Finset.expect_const univ_nonempty] using h

theorem norm_expect_sq_le {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    ‖𝔼 i, f i‖ ^ 2 ≤ 𝔼 i, ‖f i‖ ^ 2 := by
  calc ‖𝔼 i, f i‖ ^ 2 ≤ (𝔼 i, ‖f i‖) ^ 2 := by gcongr; exact RCLike.norm_expect_le (K := ℝ)
    _ ≤ 𝔼 i, ‖f i‖ ^ 2 := sq_expect_le_expect_sq _

theorem norm_expect_le_one {ι : Type*} [Fintype ι] (f : ι → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) :
    ‖𝔼 i, f i‖ ≤ 1 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Finset.univ_eq_empty]
  exact (RCLike.norm_expect_le (K := ℝ)).trans (Finset.expect_le univ_nonempty fun i _ => hf i)

theorem expect_norm_sq_le_one {ι : Type*} [Fintype ι] (f : ι → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) :
    𝔼 i, ‖f i‖ ^ 2 ≤ 1 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Finset.univ_eq_empty]
  exact Finset.expect_le univ_nonempty fun i _ => pow_le_one₀ (norm_nonneg _) (hf i)

theorem norm_mul_le_one {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_mul ha hb (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem norm_mul_conj_le_one {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * conj b‖ ≤ 1 :=
  norm_mul_le_one ha (by rwa [Complex.norm_conj])

theorem norm_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → ℂ) (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖∏ i ∈ s, f i‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) hf

end B0056
