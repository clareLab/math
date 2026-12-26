module

public import B0138.Main.QuarticGowers
public import B0138.Rank.Extension
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section

namespace B0138

open Finset B0055 B0055.Statements

def LargeFieldLinearRankBound (Q C : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (n : ℕ)
    (T : (Fin 4 → Fin n → K) →ₘₗ[K] K) (s : ℝ), Q ≤ Fintype.card K → 0 ≤ s →
    ((Fintype.card K : ℝ) ^ n) ^ 3 ≤ (Fintype.card K : ℝ) ^ s *
      #(univ.filter fun h : Fin 3 → Fin n → K => ∀ y, T (Fin.snoc h y) = 0) →
    PartitionRankLE (⇑T) ⌊C * s⌋₊

theorem quarticLinearRankBound_of_large {Q C : ℕ} (hQ : 1 ≤ Q)
    (hL : LargeFieldLinearRankBound Q C) : QuarticLinearRankBound := by
  obtain ⟨l, rfl⟩ : ∃ l, Q = l + 1 := ⟨Q - 1, by omega⟩
  refine ⟨C * (l + 1) ^ 3, fun p n _ T s hs hyp => ?_⟩
  classical
  let K := GaloisField p (l + 1)
  let _ : Fintype K := Fintype.ofFinite K
  have hfin : Module.finrank (ZMod p) K = l + 1 := GaloisField.finrank p (Nat.succ_ne_zero l)
  let b : Module.Basis (Fin (l + 1)) (ZMod p) K := Module.finBasisOfFinrankEq (ZMod p) K hfin
  have hcardK : Fintype.card K = p ^ (l + 1) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p (l + 1) (Nat.succ_ne_zero l)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hext := pow_le_ratio_extendScalars (K := K) b T
  rw [ZMod.card] at hext
  set ZF := (#(univ.filter fun h : Fin 3 → Fin n → ZMod p => ∀ y, T (Fin.snoc h y) = 0) : ℝ)
  set ZK := (#(univ.filter fun h : Fin 3 → Fin n → K =>
    ∀ y, extendScalars T (Fin.snoc h y) = 0) : ℝ)
  set m := (l + 1) ^ 3 with hm
  have hX : (0 : ℝ) < ((p : ℝ) ^ n) ^ 3 := by positivity
  have hXK : (0 : ℝ) < (((p : ℝ) ^ n) ^ (l + 1)) ^ 3 := by positivity
  have hps : (0 : ℝ) < (p : ℝ) ^ s := Real.rpow_pos_of_pos hp0 s
  have hρ : ((p : ℝ) ^ s)⁻¹ ≤ ZF / ((p : ℝ) ^ n) ^ 3 := by
    rw [le_div_iff₀ hX, inv_mul_le_iff₀ hps]
    have h1 : (p : ℝ) ^ (3 * n) = ((p : ℝ) ^ n) ^ 3 := by rw [mul_comm, pow_mul]
    rw [← h1]
    exact hyp
  have hρm : (((p : ℝ) ^ s) ^ m)⁻¹ ≤ ZK / (((p : ℝ) ^ n) ^ (l + 1)) ^ 3 := by
    rw [← inv_pow]
    exact (pow_le_pow_left₀ (by positivity) hρ m).trans hext
  have hsm : ((p : ℝ) ^ s) ^ m = ((Fintype.card K : ℝ)) ^ (s * (l + 1) ^ 2) := by
    rw [hcardK, Nat.cast_pow, ← Real.rpow_natCast_mul hp0.le, ← Real.rpow_mul_natCast hp0.le,
      hm]
    push_cast
    ring_nf
  have hbig : ((Fintype.card K : ℝ) ^ n) ^ 3 ≤
      (Fintype.card K : ℝ) ^ (s * (l + 1) ^ 2) * ZK := by
    rw [← hsm]
    have hpm : (0 : ℝ) < ((p : ℝ) ^ s) ^ m := by positivity
    have h7 : (((p : ℝ) ^ s) ^ m)⁻¹ * (((p : ℝ) ^ n) ^ (l + 1)) ^ 3 ≤ ZK :=
      (le_div_iff₀ hXK).1 hρm
    have hK : ((Fintype.card K : ℝ) ^ n) ^ 3 = (((p : ℝ) ^ n) ^ (l + 1)) ^ 3 := by
      rw [hcardK, Nat.cast_pow]
      ring
    rw [hK]
    have h8 : (((p : ℝ) ^ n) ^ (l + 1)) ^ 3 =
        ((p : ℝ) ^ s) ^ m * ((((p : ℝ) ^ s) ^ m)⁻¹ * (((p : ℝ) ^ n) ^ (l + 1)) ^ 3) := by
      rw [← mul_assoc, mul_inv_cancel₀ hpm.ne', one_mul]
    rw [h8]
    gcongr
  have hs' : 0 ≤ s * (l + 1) ^ 2 := by positivity
  have hcard : l + 1 ≤ Fintype.card K := by
    rw [hcardK]
    exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _)
  have hPRK := hL K n (extendScalars T) _ hcard hs' hbig
  have hPR := partitionRankLE_of_extendScalars b (by norm_num) T hPRK
  refine partitionRankLE_mono (by norm_num) hPR ?_
  refine Nat.le_floor ?_
  have hfl := Nat.floor_le (mul_nonneg (Nat.cast_nonneg C) hs')
  push_cast
  have hl : (0 : ℝ) ≤ l + 1 := by positivity
  calc (⌊(C : ℝ) * (s * (l + 1) ^ 2)⌋₊ : ℝ) * (l + 1) ≤ (C * (s * (l + 1) ^ 2)) * (l + 1) :=
        mul_le_mul_of_nonneg_right hfl hl
    _ = C * m * s := by rw [hm]; push_cast; ring

end B0138
