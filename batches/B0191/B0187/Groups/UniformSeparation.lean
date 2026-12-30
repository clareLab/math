module

public import B0187.Rank.Kronecker
public import B0187.Statements.Definitions
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Reindex

@[expose] public section

namespace B0187

open Matrix Statements
open B0062.Statements (IsLinearSofic)
open scoped Kronecker

noncomputable section

variable {k : Type*} [Field k]

section TensorPower

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def tensorPower (l : ℕ) (A : Matrix ι ι k) : Matrix (Fin l → ι) (Fin l → ι) k :=
  Matrix.of fun x y => ∏ i, A (x i) (y i)

omit [DecidableEq ι] in
theorem tensorPower_mul (l : ℕ) (A B : Matrix ι ι k) :
    tensorPower l A * tensorPower l B = tensorPower l (A * B) := by
  ext x y
  simp only [tensorPower, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

omit [Fintype ι] in
theorem tensorPower_one (l : ℕ) : tensorPower l (1 : Matrix ι ι k) = 1 := by
  ext x y
  simp only [tensorPower, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h
    simp
  · simp only [h, ↓reduceIte]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hc
      exact h (funext fun i => not_not.mp fun hi => hc ⟨i, hi⟩)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

def snocEquiv (l : ℕ) : (Fin (l + 1) → ι) ≃ (Fin l → ι) × ι where
  toFun x := (Fin.init x, x (Fin.last l))
  invFun p := Fin.snoc p.1 p.2
  left_inv x := Fin.snoc_init_self x
  right_inv p := by simp [Fin.init_snoc, Fin.snoc_last]

theorem tensorPower_succ (l : ℕ) (A : Matrix ι ι k) :
    tensorPower (l + 1) A =
      reindexAlgEquiv k k (snocEquiv l).symm (tensorPower l A ⊗ₖ A) := by
  ext x y
  simp [tensorPower, coe_reindexAlgEquiv, reindex_apply, snocEquiv, Fin.prod_univ_castSucc,
    Fin.init]

omit [DecidableEq ι] in
theorem card_fun_fin (l : ℕ) : Fintype.card (Fin l → ι) = Fintype.card ι ^ l := by
  simp

theorem rank_tensorPower_succ_sub_one (l : ℕ) (A : Matrix ι ι k) :
    (tensorPower (l + 1) A - 1).rank = (tensorPower l A ⊗ₖ A - 1).rank := by
  rw [tensorPower_succ, ← map_one (reindexAlgEquiv k k (snocEquiv (ι := ι) l).symm), ← map_sub,
    coe_reindexAlgEquiv, rank_reindex]

theorem rank_tensorPower_succ_sub (l : ℕ) (A B : Matrix ι ι k) :
    (tensorPower (l + 1) A - tensorPower (l + 1) B).rank =
      (tensorPower l A ⊗ₖ A - tensorPower l B ⊗ₖ B).rank := by
  rw [tensorPower_succ, tensorPower_succ, ← map_sub, coe_reindexAlgEquiv, rank_reindex]

theorem cast_tsub_ge (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
    have : (a : ℝ) ≤ b := by exact_mod_cast h
    linarith

theorem separation_step {N β ρ R X s : ℝ} (l : ℕ) (hN : 0 < N) (hs : s = 1 - 3 * β / N)
    (hs0 : 0 ≤ s) (hρ : (1 - s ^ l) / 3 * X ≤ ρ) (hR : ρ * (N - β) + (X - 2 * ρ) * β ≤ R) :
    (1 - s ^ (l + 1)) / 3 * (X * N) ≤ R := by
  have hβ : β = N * (1 - s) / 3 := by
    rw [hs]
    field_simp
    ring
  have h₁ : (1 - s ^ l) / 3 * X * (N * s) ≤ ρ * (N * s) :=
    mul_le_mul_of_nonneg_right hρ (mul_nonneg hN.le hs0)
  calc (1 - s ^ (l + 1)) / 3 * (X * N)
      = (1 - s ^ l) / 3 * X * (N * s) + X * N * (1 - s) / 3 := by ring
    _ ≤ ρ * (N * s) + X * N * (1 - s) / 3 := by linarith
    _ = ρ * (N - β) + (X - 2 * ρ) * β := by rw [hβ]; ring
    _ ≤ R := hR

theorem rank_tensorPower_sub_one_ge (A : Matrix ι ι k) (hι : 0 < Fintype.card ι)
    (hs : 3 * ((A - 1).rank : ℝ) ≤ Fintype.card ι) (l : ℕ) :
    (1 - (1 - 3 * ((A - 1).rank : ℝ) / Fintype.card ι) ^ l) / 3 * (Fintype.card ι : ℝ) ^ l ≤
      (tensorPower l A - 1).rank := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hι
  have hs0 : 0 ≤ 1 - 3 * ((A - 1).rank : ℝ) / Fintype.card ι := by
    have : 3 * ((A - 1).rank : ℝ) / Fintype.card ι ≤ 1 := by rw [div_le_one hN]; exact hs
    linarith
  induction l with
  | zero => simp
  | succ l ih =>
    rw [rank_tensorPower_succ_sub_one, pow_succ (Fintype.card ι : ℝ) l]
    have h := rank_kronecker_sub_one (tensorPower l A) A
    rw [card_fun_fin] at h
    have hβN : (A - 1).rank ≤ Fintype.card ι := rank_le_card_height _
    have hc := (Nat.cast_le (α := ℝ)).mpr h
    push_cast [Nat.cast_sub hβN] at hc
    have ht := cast_tsub_ge (Fintype.card ι ^ l) (2 * (tensorPower l A - 1).rank)
    push_cast at ht
    have hβ0 : (0 : ℝ) ≤ ((A - 1).rank : ℝ) := Nat.cast_nonneg _
    refine separation_step l hN rfl hs0 ih ?_
    have := mul_le_mul_of_nonneg_right ht hβ0
    nlinarith

theorem kronecker_sub_kronecker {m n : Type*} (A A' : Matrix m m k) (B B' : Matrix n n k) :
    A ⊗ₖ B - A' ⊗ₖ B' = (A - A') ⊗ₖ B + A' ⊗ₖ (B - B') := by
  ext x y
  simp only [Matrix.sub_apply, Matrix.add_apply, kroneckerMap_apply]
  ring

theorem rank_tensorPower_sub_le (A B : Matrix ι ι k) (l : ℕ) :
    ((tensorPower l A - tensorPower l B).rank : ℝ) ≤
      l * (Fintype.card ι : ℝ) ^ l * ((A - B).rank / Fintype.card ι) := by
  induction l with
  | zero =>
    have : tensorPower 0 A = tensorPower 0 B := by
      ext x y
      simp [tensorPower]
    simp [this]
  | succ l ih =>
    rw [rank_tensorPower_succ_sub, kronecker_sub_kronecker]
    have h₁ := rank_add_le ((tensorPower l A - tensorPower l B) ⊗ₖ A)
      (tensorPower l B ⊗ₖ (A - B))
    have h₂ := rank_kronecker_le (tensorPower l A - tensorPower l B) A
    have h₃ := rank_kronecker_le' (tensorPower l B) (A - B)
    rw [card_fun_fin] at h₃
    have h : (((tensorPower l A - tensorPower l B) ⊗ₖ A + tensorPower l B ⊗ₖ (A - B)).rank : ℝ)
        ≤ ((tensorPower l A - tensorPower l B).rank : ℝ) * Fintype.card ι +
          (Fintype.card ι : ℝ) ^ l * (A - B).rank := by
      have := h₁.trans (Nat.add_le_add h₂ h₃)
      exact_mod_cast this
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with hc | hc
    · have hzero : (A - B).rank = 0 := by
        have := rank_le_card_height (A - B)
        omega
      have hz : ((tensorPower l A - tensorPower l B).rank : ℝ) * Fintype.card ι = 0 := by
        rw [hc]; simp
      rw [hz, hzero] at h
      simp only [Nat.cast_zero, mul_zero, add_zero] at h
      have h0 : (0 : ℝ) ≤ (↑(l + 1) * (Fintype.card ι : ℝ) ^ (l + 1) *
          (((A - B).rank : ℝ) / Fintype.card ι)) := by
        rw [hzero]; simp
      linarith
    · have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hc
      have ih' := mul_le_mul_of_nonneg_right ih hN.le
      have : ↑(l + 1) * (Fintype.card ι : ℝ) ^ (l + 1) * (((A - B).rank : ℝ) / Fintype.card ι)
          = ↑l * (Fintype.card ι : ℝ) ^ l * (((A - B).rank : ℝ) / Fintype.card ι) *
              Fintype.card ι + (Fintype.card ι : ℝ) ^ l * (A - B).rank := by
        field_simp
        push_cast
        ring
      rw [this]
      linarith

end TensorPower

section Padding

def cornerIdempotent : Matrix (Fin 3) (Fin 3) k :=
  diagonal fun i => if i = 0 then 1 else 0

theorem cornerIdempotent_mul_self :
    (cornerIdempotent : Matrix (Fin 3) (Fin 3) k) * cornerIdempotent = cornerIdempotent := by
  rw [cornerIdempotent, diagonal_mul_diagonal]
  congr 1
  funext i
  split_ifs <;> simp

theorem rank_cornerIdempotent : (cornerIdempotent : Matrix (Fin 3) (Fin 3) k).rank = 1 := by
  classical
  rw [cornerIdempotent, rank_diagonal, Fintype.card_eq_one_iff]
  refine ⟨⟨0, by simp⟩, ?_⟩
  rintro ⟨i, hi⟩
  apply Subtype.ext
  by_contra h
  exact hi (by simp [h])

variable {n : ℕ}

def padding (A : Matrix (Fin n) (Fin n) k) : Matrix (Fin n × Fin 3) (Fin n × Fin 3) k :=
  A ⊗ₖ cornerIdempotent + (1 : Matrix (Fin n) (Fin n) k) ⊗ₖ (1 - cornerIdempotent)

theorem padding_sub (A B : Matrix (Fin n) (Fin n) k) :
    padding A - padding B = (A - B) ⊗ₖ cornerIdempotent := by
  ext x y
  simp only [padding, Matrix.sub_apply, Matrix.add_apply, kroneckerMap_apply]
  ring

theorem padding_one : padding (1 : Matrix (Fin n) (Fin n) k) = 1 := by
  rw [padding, ← kronecker_add, add_sub_cancel, one_kronecker_one]

theorem padding_mul (A B : Matrix (Fin n) (Fin n) k) :
    padding A * padding B = padding (A * B) := by
  have h₁ : (cornerIdempotent : Matrix (Fin 3) (Fin 3) k) * (1 - cornerIdempotent) = 0 := by
    rw [mul_sub, mul_one, cornerIdempotent_mul_self, sub_self]
  have h₂ : (1 - cornerIdempotent : Matrix (Fin 3) (Fin 3) k) * cornerIdempotent = 0 := by
    rw [sub_mul, one_mul, cornerIdempotent_mul_self, sub_self]
  have h₃ : (1 - cornerIdempotent : Matrix (Fin 3) (Fin 3) k) * (1 - cornerIdempotent) =
      1 - cornerIdempotent := by
    rw [sub_mul, one_mul, h₁, sub_zero]
  simp only [padding, add_mul, mul_add, ← mul_kronecker_mul, cornerIdempotent_mul_self, h₁, h₂,
    h₃, kronecker_zero, zero_add, add_zero, mul_one, one_mul]

theorem rank_padding_sub (A B : Matrix (Fin n) (Fin n) k) :
    (padding A - padding B).rank = (A - B).rank := by
  rw [padding_sub, rank_kronecker, rank_cornerIdempotent, mul_one]

theorem rank_padding_sub_one (A : Matrix (Fin n) (Fin n) k) :
    (padding A - 1).rank = (A - 1).rank := by
  rw [← padding_one, rank_padding_sub]

end Padding

section Amplification

variable {n : ℕ}

def amplify (l : ℕ) (A : Matrix (Fin n) (Fin n) k) :
    Matrix (Fin l → Fin n × Fin 3) (Fin l → Fin n × Fin 3) k :=
  tensorPower l (padding A)

theorem amplify_mul (l : ℕ) (A B : Matrix (Fin n) (Fin n) k) :
    amplify l A * amplify l B = amplify l (A * B) := by
  rw [amplify, amplify, tensorPower_mul, padding_mul, amplify]

theorem amplify_one (l : ℕ) : amplify l (1 : Matrix (Fin n) (Fin n) k) = 1 := by
  rw [amplify, padding_one, tensorPower_one]

def amplifyUnit (l : ℕ) (U : GL (Fin n) k) :
    GL (Fin (Fintype.card (Fin l → Fin n × Fin 3))) k :=
  Units.map (reindexAlgEquiv k k (Fintype.equivFin (Fin l → Fin n × Fin 3)) :
    Matrix (Fin l → Fin n × Fin 3) (Fin l → Fin n × Fin 3) k →* _)
    ⟨amplify l (U : Matrix (Fin n) (Fin n) k), amplify l ((U⁻¹ : GL (Fin n) k) : Matrix _ _ k),
      by rw [amplify_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, amplify_one],
      by rw [amplify_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, amplify_one]⟩

theorem amplifyUnit_val (l : ℕ) (U : GL (Fin n) k) :
    ((amplifyUnit l U : GL _ k) : Matrix _ _ k) =
      reindexAlgEquiv k k (Fintype.equivFin (Fin l → Fin n × Fin 3))
        (amplify l (U : Matrix (Fin n) (Fin n) k)) := rfl

theorem amplifyUnit_one (l : ℕ) : amplifyUnit l (1 : GL (Fin n) k) = 1 := by
  ext : 1
  rw [amplifyUnit_val, Units.val_one, amplify_one, map_one, Units.val_one]

end Amplification

theorem uniformRankSeparation :
    ∀ (k : Type*) [Field k] (G : Type*) [Group G], IsLinearSofic k G →
      ∀ (F : Finset G) (ε : ℝ), 0 < ε →
      ∃ (n : ℕ) (θ : G → GL (Fin n) k), 0 < n ∧ θ 1 = 1 ∧
        (∀ g ∈ F, ∀ h ∈ F, (((θ (g * h) : Matrix (Fin n) (Fin n) k) -
          (θ g : Matrix (Fin n) (Fin n) k) * (θ h : Matrix (Fin n) (Fin n) k)).rank : ℝ) ≤ ε * n) ∧
        ∀ g ∈ F, g ≠ 1 → (1 / 3 - ε) * n ≤
          (((θ g : Matrix (Fin n) (Fin n) k) - 1).rank : ℝ) := by
  classical
  intro k _ G _ hG F ε hε
  obtain ⟨c, hc, hmodel⟩ := hG
  obtain ⟨a, ha0, ha1, hac⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ g ∈ F, g ≠ 1 → a ≤ c g := by
    by_cases hF : (F.filter (· ≠ 1)).Nonempty
    · refine ⟨min 1 ((F.filter (· ≠ 1)).inf' hF c), lt_min one_pos ?_, min_le_left _ _, ?_⟩
      · rw [Finset.lt_inf'_iff]
        intro g hg
        exact hc g (Finset.mem_filter.mp hg).2
      · intro g hg hg1
        exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_filter.mpr ⟨hg, hg1⟩))
    · refine ⟨1, one_pos, le_rfl, fun g hg hg1 => ?_⟩
      exact absurd ⟨g, Finset.mem_filter.mpr ⟨hg, hg1⟩⟩ hF
  obtain ⟨l, hl⟩ := exists_pow_lt_of_lt_one hε
    (by linarith : 1 - a < 1)
  have hδ : 0 < ε / (l + 1) := div_pos hε (by positivity)
  obtain ⟨n, θ₀, hn, hθ₁, hdef, hsep⟩ := hmodel F (ε / (l + 1)) hδ
  have hcard : Fintype.card (Fin l → Fin n × Fin 3) = (n * 3) ^ l := by simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hX : (0 : ℝ) ≤ ((n : ℝ) * 3) ^ l := by positivity
  refine ⟨Fintype.card (Fin l → Fin n × Fin 3), fun g => amplifyUnit l (θ₀ g), ?_, ?_, ?_, ?_⟩
  · rw [hcard]
    positivity
  · simp only [hθ₁, amplifyUnit_one]
  · intro g hg h hh
    rw [amplifyUnit_val, amplifyUnit_val, amplifyUnit_val, ← map_mul, ← map_sub,
      coe_reindexAlgEquiv, rank_reindex, amplify_mul, amplify, amplify]
    have hb := rank_tensorPower_sub_le
      (padding ((θ₀ (g * h) : GL (Fin n) k) : Matrix (Fin n) (Fin n) k))
      (padding ((θ₀ g : Matrix (Fin n) (Fin n) k) * (θ₀ h : Matrix (Fin n) (Fin n) k))) l
    rw [rank_padding_sub] at hb
    simp only [Fintype.card_prod, Fintype.card_fin] at hb
    push_cast at hb
    have hd := hdef g hg h hh
    set d : ℝ := ((((θ₀ (g * h) : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) -
      (θ₀ g : Matrix (Fin n) (Fin n) k) * (θ₀ h : Matrix (Fin n) (Fin n) k)).rank : ℝ)
    rw [hcard]
    push_cast
    have hd' : d / (n * 3) ≤ ε / (l + 1) / 3 := by
      rw [div_le_iff₀ (by positivity)]
      have : ε / (l + 1) / 3 * (n * 3) = ε / (l + 1) * n := by ring
      rw [this]
      exact hd
    have hl1 : (l : ℝ) / (l + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hεX : 0 ≤ ε * ((n : ℝ) * 3) ^ l := by positivity
    calc _ ≤ l * ((n : ℝ) * 3) ^ l * (d / (n * 3)) := hb
      _ ≤ l * ((n : ℝ) * 3) ^ l * (ε / (l + 1) / 3) :=
          mul_le_mul_of_nonneg_left hd' (by positivity)
      _ = (l / (l + 1)) * (ε * ((n : ℝ) * 3) ^ l) / 3 := by ring
      _ ≤ 1 * (ε * ((n : ℝ) * 3) ^ l) / 3 := by gcongr
      _ ≤ ε * ((n : ℝ) * 3) ^ l := by linarith
  · intro g hg hg1
    rw [amplifyUnit_val, ← map_one (reindexAlgEquiv k k (Fintype.equivFin
      (Fin l → Fin n × Fin 3))), ← map_sub, coe_reindexAlgEquiv, rank_reindex, amplify]
    have hρ := hsep g hg hg1
    have hρn : (((θ₀ g : Matrix (Fin n) (Fin n) k) - 1).rank : ℝ) ≤ n := by
      have := rank_le_card_height ((θ₀ g : Matrix (Fin n) (Fin n) k) - 1)
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have hι : 0 < Fintype.card (Fin n × Fin 3) := by simp; omega
    have hs : 3 * ((padding (θ₀ g : Matrix (Fin n) (Fin n) k) - 1).rank : ℝ) ≤
        Fintype.card (Fin n × Fin 3) := by
      rw [rank_padding_sub_one]
      simp only [Fintype.card_prod, Fintype.card_fin]
      push_cast
      linarith
    have hb := rank_tensorPower_sub_one_ge (padding (θ₀ g : Matrix (Fin n) (Fin n) k)) hι hs l
    rw [rank_padding_sub_one] at hb
    simp only [Fintype.card_prod, Fintype.card_fin] at hb
    push_cast at hb
    rw [hcard]
    push_cast
    set ρ : ℝ := (((θ₀ g : Matrix (Fin n) (Fin n) k) - 1).rank : ℝ)
    have hs0 : 0 ≤ 1 - 3 * ρ / (n * 3) := by
      rw [sub_nonneg, div_le_one (by positivity)]
      linarith
    have hsa : 1 - 3 * ρ / (n * 3) ≤ 1 - a := by
      have h₁ : a * n ≤ ρ := (mul_le_mul_of_nonneg_right (hac g hg hg1) hn'.le).trans hρ
      have h₂ : a ≤ 3 * ρ / (n * 3) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      linarith
    have hpow : (1 - 3 * ρ / (n * 3)) ^ l ≤ ε :=
      (pow_le_pow_left₀ hs0 hsa l).trans hl.le
    have hq : (1 / 3 - ε) * ((n : ℝ) * 3) ^ l ≤
        (1 - (1 - 3 * ρ / (n * 3)) ^ l) / 3 * ((n : ℝ) * 3) ^ l :=
      mul_le_mul_of_nonneg_right (by linarith) hX
    linarith

end

end B0187
