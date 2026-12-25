module

public import B0112.Representation
public import B0112.Transfer
public import Mathlib.NumberTheory.FrobeniusNumber

@[expose] public section

namespace B0112

open Matrix

universe u

theorem mem_of_mem_span_nat {S : Set ℕ} (h0 : 0 ∈ S) (hadd : ∀ a b, a ∈ S → b ∈ S → a + b ∈ S)
    {t : Finset ℕ} (ht : ↑t ⊆ S) {x : ℕ} (hx : x ∈ Ideal.span (t : Set ℕ)) : x ∈ S := by
  refine Submodule.span_induction (fun y hy => ht hy) h0 (fun a b _ _ ha hb => hadd a b ha hb)
    (fun a b _ hb => ?_) hx
  rw [smul_eq_mul]
  induction a with
  | zero =>
    rw [Nat.zero_mul]
    exact h0
  | succ a ih =>
    rw [Nat.succ_mul]
    exact hadd _ _ ih hb

theorem sameSizeRankStable_iff_setGcd_le_one :
    ∀ (F : Type u) [Field F] (I : Ideal (MvPolynomial (Fin 2) F)) (d r : ℕ)
      (P : Fin r → FreeAlgebra F (Fin d))
      (φ : FreeAlgebra F (Fin d) →ₐ[F] MvPolynomial (Fin 2) F ⧸ I),
      Function.Surjective φ → (∀ a, φ a = 0 ↔ a ∈ TwoSidedIdeal.span (Set.range P)) →
      ((∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ n : ℕ, 1 ≤ n → ∀ A : Fin d → Matrix (Fin n) (Fin n) F,
            (∀ i, ((FreeAlgebra.lift F A (P i)).rank : ℝ) < δ * n) →
            ∃ C : Fin d → Matrix (Fin n) (Fin n) F, (∀ i, FreeAlgebra.lift F C (P i) = 0) ∧
              ∀ k, ((A k - C k).rank : ℝ) < ε * n) ↔
        Nat.setGcd {m : ℕ | Nonempty (MvPolynomial (Fin 2) F ⧸ I →ₐ[F]
          Matrix (Fin m) (Fin m) F)} ≤ 1) := by
  intro F _ I d r P φ hφ hker
  set S := {m : ℕ | Nonempty (MvPolynomial (Fin 2) F ⧸ I →ₐ[F] Matrix (Fin m) (Fin m) F)}
    with hSdef
  have hS : ∀ m, m ∈ S ↔
      ∃ C : Fin d → Matrix (Fin m) (Fin m) F, ∀ i, FreeAlgebra.lift F C (P i) = 0 :=
    fun m => mem_representationDimensions_iff P φ hφ hker m
  have h0 : 0 ∈ S := (hS 0).2 (exists_lift_eq_zero_zero P)
  have hadd : ∀ a b, a ∈ S → b ∈ S → a + b ∈ S := fun a b ha hb =>
    (hS _).2 (exists_lift_eq_zero_add P ((hS a).1 ha) ((hS b).1 hb))
  constructor
  · intro hstab
    by_contra hg
    have hg' : 1 < Nat.setGcd S := lt_of_not_ge hg
    obtain ⟨d₀, hd₀S, hd₀⟩ := Nat.exists_ne_zero_of_setGcd_ne_zero (s := S) (by omega)
    obtain ⟨δ, hδ, H⟩ := hstab 1 one_pos
    set k := ⌈1 / δ⌉₊ + 1 with hk
    obtain ⟨E, hE⟩ := exists_lift_eq_zero_mul P ((hS d₀).1 hd₀S) k
    have hkd : k ≤ k * d₀ := Nat.le_mul_of_pos_right k (Nat.pos_of_ne_zero hd₀)
    set A : Fin d → Matrix (Fin (k * d₀ + 1)) (Fin (k * d₀ + 1)) F :=
      fun j => blockSum rfl (E j, (0 : Matrix (Fin 1) (Fin 1) F)) with hA
    have hδn : (1 : ℝ) < δ * ((k * d₀ + 1 : ℕ) : ℝ) := by
      have h₁ : 1 / δ ≤ (⌈1 / δ⌉₊ : ℝ) := Nat.le_ceil _
      have h₂ : ((⌈1 / δ⌉₊ : ℕ) : ℝ) + 1 ≤ ((k * d₀ + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : ⌈1 / δ⌉₊ + 1 ≤ k * d₀ + 1)
      have h₃ : 1 / δ < ((k * d₀ + 1 : ℕ) : ℝ) := by linarith
      rw [div_lt_iff₀ hδ] at h₃
      linarith
    have hrank : ∀ i, ((FreeAlgebra.lift F A (P i)).rank : ℝ) < δ * ((k * d₀ + 1 : ℕ) : ℝ) := by
      intro i
      have e : FreeAlgebra.lift F A (P i) = blockSum rfl
          ((0 : Matrix (Fin (k * d₀)) (Fin (k * d₀)) F),
            FreeAlgebra.lift F (fun _ : Fin d => (0 : Matrix (Fin 1) (Fin 1) F)) (P i)) := by
        rw [hA, lift_blockSum, hE]
      have h₁ := rank_blockSum_sub_padding_le (rfl : k * d₀ + 1 = k * d₀ + 1)
        (0 : Matrix (Fin (k * d₀)) (Fin (k * d₀)) F)
        (FreeAlgebra.lift F (fun _ : Fin d => (0 : Matrix (Fin 1) (Fin 1) F)) (P i))
      rw [Matrix.mul_zero, Matrix.zero_mul, sub_zero] at h₁
      rw [e]
      calc _ ≤ (1 : ℝ) := by exact_mod_cast h₁
        _ < _ := hδn
    obtain ⟨C, hC, -⟩ := H (k * d₀ + 1) (by omega) A hrank
    have h₁ := Nat.setGcd_dvd_of_mem ((hS _).2 ⟨C, hC⟩)
    have h₂ := Nat.setGcd_dvd_of_mem ((hS _).2 ⟨E, hE⟩)
    have h₃ : Nat.setGcd S ∣ 1 := (Nat.dvd_add_right h₂).1 h₁
    have h₄ := Nat.le_of_dvd one_pos h₃
    omega
  · intro hg ε hε
    rcases Nat.lt_or_ge (Nat.setGcd S) 1 with h | h
    · have hS0 : S ⊆ {0} := Nat.setGcd_eq_zero_iff.1 (by omega)
      obtain ⟨δ, hδ, H⟩ := exists_close_exact_solution I P φ hφ hker (1 / 2) (by norm_num)
      refine ⟨δ, hδ, fun n hn A hA => ?_⟩
      obtain ⟨m, -, hm, -, C, hC, -⟩ := H n hn A hA
      have h₁ := hS0 ((hS m).2 ⟨C, hC⟩)
      rw [Set.mem_singleton_iff] at h₁
      omega
    · have hg1 : Nat.setGcd S = 1 := by omega
      obtain ⟨t, N, ht, hN⟩ := Nat.exists_mem_span_nat_finset_of_ge (s := S)
      set c₀ := N + 1 with hc₀
      have hbig : ∀ m, c₀ ≤ m → m ∈ S := fun m hm =>
        mem_of_mem_span_nat h0 hadd ht (hN m (by omega) (by rw [hg1]; exact one_dvd m))
      choose Kq hKq using fun i => exists_rank_lift_sub_padding_le (P i)
      set Kp := ∑ i, Kq i with hKp
      have hKqKp : ∀ i, Kq i ≤ Kp := fun i =>
        Finset.single_le_sum (f := Kq) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      obtain ⟨δB, hδB, HB⟩ := exists_close_exact_solution I P φ hφ hker (ε / 4) (by positivity)
      set N₀ : ℝ := 2 * c₀ + 12 * Kp * c₀ / δB + 12 * c₀ / ε + 1 with hN₀
      have hN₀0 : 0 < N₀ := by positivity
      refine ⟨min (δB / 4) (1 / N₀), lt_min (by positivity) (by positivity), ?_⟩
      intro n hn A hA
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      by_cases hsmall : (n : ℝ) < N₀
      · have hzero : ∀ i, FreeAlgebra.lift F A (P i) = 0 := by
          intro i
          have h₁ : ((FreeAlgebra.lift F A (P i)).rank : ℝ) < 1 := by
            calc _ < min (δB / 4) (1 / N₀) * n := hA i
              _ ≤ 1 / N₀ * n :=
                  mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
              _ < 1 / N₀ * N₀ := mul_lt_mul_of_pos_left hsmall (by positivity)
              _ = 1 := by field_simp
          have h₂ : (FreeAlgebra.lift F A (P i)).rank < 1 := by exact_mod_cast h₁
          exact eq_zero_of_rank_eq_zero _ (by omega)
        refine ⟨A, hzero, fun k => ?_⟩
        rw [sub_self, Matrix.rank_zero]
        push_cast
        positivity
      · replace hsmall := not_lt.1 hsmall
        have hpos₁ : (0 : ℝ) ≤ 12 * Kp * c₀ / δB := by positivity
        have hpos₂ : (0 : ℝ) ≤ 12 * c₀ / ε := by positivity
        have hpos₃ : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg _
        have hcn₁ : 2 * (c₀ : ℝ) ≤ n := by linarith
        have hcn₂ : 3 * (Kp : ℝ) * c₀ ≤ δB / 4 * n := by
          have h₁ : 12 * (Kp : ℝ) * c₀ / δB ≤ n := by linarith
          rw [div_le_iff₀ hδB] at h₁
          linarith
        have hcn₃ : 3 * (c₀ : ℝ) ≤ ε / 4 * n := by
          have h₁ : 12 * (c₀ : ℝ) / ε ≤ n := by linarith
          rw [div_le_iff₀ hε] at h₁
          linarith
        have hc₀n : 2 * c₀ ≤ n := by exact_mod_cast hcn₁
        set n₀ := n - c₀ with hn₀
        have hn₀n : n₀ ≤ n := Nat.sub_le n c₀
        have hn₀1 : 1 ≤ n₀ := by omega
        have hnn₀ : n - n₀ = c₀ := by omega
        have hn₀half : (n : ℝ) ≤ 2 * n₀ := by exact_mod_cast (by omega : n ≤ 2 * n₀)
        set A₀ : Fin d → Matrix (Fin n₀) (Fin n₀) F :=
          fun k => projection n₀ n * A k * inclusion n₀ n with hA₀
        have hAA₀ : ∀ k, (A k - inclusion n₀ n * A₀ k * projection n₀ n).rank ≤ 2 * c₀ := by
          intro k
          have e : A k - inclusion n₀ n * A₀ k * projection n₀ n =
              (1 - inclusion n₀ n * projection n₀ n) * A k +
                (inclusion n₀ n * projection n₀ n * A k) *
                  (1 - (inclusion n₀ n : Matrix (Fin n) (Fin n₀) F) * projection n₀ n) := by
            simp only [hA₀, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
              Matrix.mul_assoc]
            abel
          rw [e]
          have h₁ : ((1 - (inclusion n₀ n : Matrix (Fin n) (Fin n₀) F) * projection n₀ n) *
              A k).rank ≤ c₀ :=
            (rank_mul_le_left _ _).trans
              ((rank_one_sub_inclusion_mul_projection_le hn₀n).trans (by omega))
          have h₂ := rank_mul_one_sub_le hn₀n (inclusion n₀ n * projection n₀ n * A k)
          exact (rank_add_le _ _).trans (by omega)
        have hP₀ : ∀ i, ((FreeAlgebra.lift F A₀ (P i)).rank : ℝ) < δB * n₀ := by
          intro i
          have h₁ := hKq i n n₀ hn₀n A A₀ (2 * c₀) hAA₀
          have h₂ : (FreeAlgebra.lift F A₀ (P i)).rank ≤
              (FreeAlgebra.lift F A (P i)).rank + Kq i * (2 * c₀ + (n - n₀)) := by
            have h₂a := rank_le_rank_padding hn₀n (FreeAlgebra.lift F A₀ (P i))
            have h₂b := rank_sub_le (FreeAlgebra.lift F A (P i))
              (FreeAlgebra.lift F A (P i) -
                inclusion n₀ n * FreeAlgebra.lift F A₀ (P i) * projection n₀ n)
            rw [sub_sub_cancel] at h₂b
            omega
          have h₃ : Kq i * (2 * c₀ + (n - n₀)) ≤ 3 * Kp * c₀ := by
            rw [hnn₀]
            have := hKqKp i
            nlinarith
          have h₄ : ((FreeAlgebra.lift F A₀ (P i)).rank : ℝ) ≤
              ((FreeAlgebra.lift F A (P i)).rank : ℝ) + 3 * Kp * c₀ := by
            exact_mod_cast h₂.trans (Nat.add_le_add_left h₃ _)
          have h₅ : ((FreeAlgebra.lift F A (P i)).rank : ℝ) < δB / 4 * n :=
            lt_of_lt_of_le (hA i)
              (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
          have h₆ : δB / 4 * n + δB / 4 * n ≤ δB * n₀ := by nlinarith
          linarith
        obtain ⟨m, hmn₀, hm1, hnm, C, hC, hclose⟩ := HB n₀ hn₀1 A₀ hP₀
        have hmn : m ≤ n := hmn₀.trans hn₀n
        obtain ⟨E, hE⟩ := (hS (n - m)).1 (hbig (n - m) (by omega))
        have hsum : m + (n - m) = n := by omega
        refine ⟨fun k => blockSum hsum (C k, E k), lift_blockSum_eq_zero hsum P C E hC hE,
          fun k => ?_⟩
        have h₁ : ((A k - inclusion n₀ n * A₀ k * projection n₀ n).rank : ℝ) ≤ 2 * c₀ := by
          exact_mod_cast hAA₀ k
        have h₂ : ((inclusion n₀ n * A₀ k * projection n₀ n -
            inclusion m n * C k * projection m n).rank : ℝ) < ε / 4 * n := by
          rw [← padding_padding hmn₀ (C k), padding_sub]
          have h₃ := rank_padding_le (n := n) (A₀ k - inclusion m n₀ * C k * projection m n₀)
          have h₄ : ε / 4 * (n₀ : ℝ) ≤ ε / 4 * n :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hn₀n) (by positivity)
          calc _ ≤ ((A₀ k - inclusion m n₀ * C k * projection m n₀).rank : ℝ) := by
                exact_mod_cast h₃
            _ < ε / 4 * n₀ := hclose k
            _ ≤ ε / 4 * n := h₄
        have h₃ : ((inclusion m n * C k * projection m n - blockSum hsum (C k, E k)).rank : ℝ) ≤
            ((n - m : ℕ) : ℝ) := by
          rw [rank_sub_comm]
          exact_mod_cast rank_blockSum_sub_padding_le hsum (C k) (E k)
        have h₄ : ((n - m : ℕ) : ℝ) = c₀ + ((n₀ - m : ℕ) : ℝ) := by
          rw [show n - m = c₀ + (n₀ - m) by omega]
          push_cast
          ring
        have h₅ : ((n₀ - m : ℕ) : ℝ) < ε / 4 * n := lt_of_lt_of_le hnm
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hn₀n) (by positivity))
        have htri₁ := rank_sub_le_add (A k) (inclusion n₀ n * A₀ k * projection n₀ n)
          (blockSum hsum (C k, E k))
        have htri₂ := rank_sub_le_add (inclusion n₀ n * A₀ k * projection n₀ n)
          (inclusion m n * C k * projection m n) (blockSum hsum (C k, E k))
        have htri : ((A k - blockSum hsum (C k, E k)).rank : ℝ) ≤
            ((A k - inclusion n₀ n * A₀ k * projection n₀ n).rank : ℝ) +
              ((inclusion n₀ n * A₀ k * projection n₀ n -
                inclusion m n * C k * projection m n).rank : ℝ) +
              ((inclusion m n * C k * projection m n - blockSum hsum (C k, E k)).rank : ℝ) := by
          have := htri₁.trans (Nat.add_le_add_left htri₂ _)
          rw [← add_assoc] at this
          exact_mod_cast this
        have hεn : 0 < ε * n := by positivity
        linarith

end B0112
