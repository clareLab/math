module

public import B0180.Section.Size
import Mathlib.Tactic.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

open B0041

namespace B0180

open Finset

def alphaB (d : ℕ) : ℕ := 2 ^ (d * d + 1)

def muB (d : ℕ) : ℕ := (2 * tau d) ^ d * 2 ^ (d * d)

def qB (d : ℕ) : ℕ := alphaB d * tau d * (1 + 2 ^ (d + 1))

variable {d : ℕ} [NeZero d] (Λ : AddSubgroup (Fin d → ℤ))

theorem one_le_tau (i : ℕ) : 1 ≤ tau i := by
  cases i with
  | zero => exact le_rfl
  | succ i =>
    show 1 ≤ 2 ^ (i + 1) + 2 ^ (i + 2) * tau i
    have : 1 ≤ 2 ^ (i + 1) := Nat.one_le_two_pow
    omega

theorem ms_mul_cl_le {i : ℕ} (hout : ∀ m < i + 1, Out Λ (Wc Λ m)) :
    ms Λ i * cl Λ i ≤ muB d * ms Λ (i + 1) := by
  have hid : i + 1 ≤ d := by have := lt_d_of_out Λ (hout i (Nat.lt_succ_self i)); omega
  have h1 := ms_le Λ (secOK Λ i fun m hm => hout m (by omega))
  have h2 := prod_le_ms Λ hout
  have hcl : ∀ j < i + 1, 1 ≤ cl Λ j := fun j hj => one_le_cl Λ (hout j hj)
  have h3 : ms Λ i ≤ (2 * tau d) ^ i * ∏ j ∈ range i, cl Λ j := by
    refine h1.trans ?_
    rw [← card_range i, ← prod_const, card_range, ← prod_mul_distrib]
    refine Finset.prod_le_prod fun j hj => ?_
    have hj' := mem_range.1 hj
    have h4 := tau_mono (show j ≤ d by omega)
    have h5 := hcl j (by omega)
    have h6 := one_le_tau j
    calc tau j * cl Λ j + 1 ≤ 2 * (tau j * cl Λ j) := by nlinarith
      _ ≤ 2 * (tau d * cl Λ j) := by
          have := Nat.mul_le_mul_right (cl Λ j) h4
          omega
      _ = 2 * tau d * cl Λ j := by ring
  have h7 : ∏ j ∈ range (i + 1), cl Λ j ≤ (2 ^ d) ^ (i + 1) * ms Λ (i + 1) := by
    calc ∏ j ∈ range (i + 1), cl Λ j ≤
          ∏ j ∈ range (i + 1), 2 ^ d * (1 + (cl Λ j - 1) / 2 ^ d) := by
          refine Finset.prod_le_prod fun j hj => ?_
          have := hcl j (mem_range.1 hj)
          have h8 := Nat.div_add_mod (cl Λ j - 1) (2 ^ d)
          have h9 := Nat.mod_lt (cl Λ j - 1) (show 0 < 2 ^ d by positivity)
          rw [mul_add, mul_one]
          omega
      _ = (2 ^ d) ^ (i + 1) * ∏ j ∈ range (i + 1), (1 + (cl Λ j - 1) / 2 ^ d) := by
          rw [prod_mul_distrib, prod_const, card_range]
      _ ≤ (2 ^ d) ^ (i + 1) * ms Λ (i + 1) := Nat.mul_le_mul_left _ h2
  calc ms Λ i * cl Λ i ≤ (2 * tau d) ^ i * (∏ j ∈ range i, cl Λ j) * cl Λ i :=
        Nat.mul_le_mul_right _ h3
    _ = (2 * tau d) ^ i * ∏ j ∈ range (i + 1), cl Λ j := by rw [prod_range_succ]; ring
    _ ≤ (2 * tau d) ^ i * ((2 ^ d) ^ (i + 1) * ms Λ (i + 1)) := Nat.mul_le_mul_left _ h7
    _ ≤ (2 * tau d) ^ d * ((2 ^ d) ^ d * ms Λ (i + 1)) := by
        have h10 : (2 * tau d) ^ i ≤ (2 * tau d) ^ d :=
          Nat.pow_le_pow_right (by have := one_le_tau d; omega) (by omega)
        have h11 : (2 ^ d) ^ (i + 1) ≤ (2 ^ d) ^ d :=
          Nat.pow_le_pow_right (by positivity) hid
        have := Nat.mul_le_mul h10 (Nat.mul_le_mul_right (ms Λ (i + 1)) h11)
        exact this
    _ = muB d * ms Λ (i + 1) := by
        unfold muB
        rw [← pow_mul]
        ring

omit [NeZero d] in
theorem eps_le {i : ℕ} (ho : Out Λ (Wc Λ i)) : eps Λ i ≤ 2 ^ d * tau d * cl Λ i := by
  unfold eps
  have hid := lt_d_of_out Λ ho
  have h1 : (2 : ℚ) ^ i - 1 ≤ 2 ^ d := by
    have : (2 : ℚ) ^ i ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hid.le
    linarith
  have h2 : (tau (i - 1) : ℚ) ≤ tau d := by exact_mod_cast tau_mono (by omega)
  have h3 : (0 : ℚ) ≤ 2 ^ i - 1 := by
    have : (1 : ℚ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    linarith
  have hc : (0 : ℚ) ≤ cl Λ i := Nat.cast_nonneg _
  calc ((2 : ℚ) ^ i - 1) * (tau (i - 1) * cl Λ i) ≤ 2 ^ d * (tau d * cl Λ i) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 hc)
          (mul_nonneg (Nat.cast_nonneg _) hc) (by positivity)
    _ = 2 ^ d * tau d * cl Λ i := by ring

section Enum

variable {Λ} {i : ℕ} (h : IsSection Λ i) (ho : Out Λ (Wc Λ i))
include h ho

theorem IsSection.exists_redS_succ (y : Fin d → ℤ) :
    ∃ k : ℤ, redS Λ (i + 1) y = redS Λ i (y + k • hv Λ i) := by
  have h' := h.succ ho
  obtain ⟨k, hk0, hkmin⟩ := h.exists_kstar ho y
  refine ⟨k, h'.uniq _ _ (h'.red_mem y) ?_ ?_⟩
  · refine (mem_canS_succ Λ).2 ⟨h.red_mem _, hk0, fun k' hk' => ?_⟩
    have e : redS Λ i (redS Λ i (y + k • hv Λ i) + k' • hv Λ i) =
        redS Λ i (y + (k + k') • hv Λ i) := by
      rw [h.red_red, add_smul, add_assoc]
    rw [e]
    by_contra hneg
    push Not at hneg
    have := hkmin (k + k') hneg
    omega
  · have e : redS Λ i (y + k • hv Λ i) - redS Λ (i + 1) y =
        (redS Λ i (y + k • hv Λ i) - (y + k • hv Λ i)) + k • hv Λ i -
          (redS Λ (i + 1) y - y) := by abel
    rw [e]
    refine (Hs Λ (i + 1)).sub_mem ((Hs Λ (i + 1)).add_mem
      (Hs_mono Λ (Nat.le_succ i) (h.red_sub _)) ((Hs Λ (i + 1)).zsmul_mem (hv_spec ho).1 k))
      (h'.red_sub y)

theorem IsSection.orbit_unique (y : Fin d → ℤ) {k k' : ℤ}
    (hk : redS Λ i (y + k • hv Λ i) ∈ canS Λ (i + 1))
    (hk' : redS Λ i (y + k' • hv Λ i) ∈ canS Λ (i + 1)) : k = k' := by
  have h' := h.succ ho
  have hg : HasPivots (cv Λ) i := (hasPivots_succ ho).mono _ (Nat.le_succ i)
  have e1 : redS Λ i (y + k • hv Λ i) = redS Λ i (y + k' • hv Λ i) := by
    refine h'.uniq _ _ hk hk' ?_
    have e : redS Λ i (y + k' • hv Λ i) - redS Λ i (y + k • hv Λ i) =
        (redS Λ i (y + k' • hv Λ i) - (y + k' • hv Λ i)) -
          (redS Λ i (y + k • hv Λ i) - (y + k • hv Λ i)) + (k' - k) • hv Λ i := by
      rw [sub_smul]
      abel
    rw [e]
    exact (Hs Λ (i + 1)).add_mem ((Hs Λ (i + 1)).sub_mem
      (Hs_mono Λ (Nat.le_succ i) (h.red_sub _)) (Hs_mono Λ (Nat.le_succ i) (h.red_sub _)))
      ((Hs Λ (i + 1)).zsmul_mem (hv_spec ho).1 _)
  have hmem : (k - k') • hv Λ i ∈ Hs Λ i := by
    have e : (k - k') • hv Λ i =
        (redS Λ i (y + k' • hv Λ i) - (y + k' • hv Λ i)) -
          (redS Λ i (y + k • hv Λ i) - (y + k • hv Λ i)) := by
      rw [e1, sub_smul]
      abel
    rw [e]
    exact (Hs Λ i).sub_mem (h.red_sub _) (h.red_sub _)
  have h0 := lam_eq_zero_of_mem (cv Λ) hg (z := toQ ((k - k') • hv Λ i))
    (by rw [Wsp_cv]; exact hmem.2)
  rw [toQ_zsmul, map_smul, (hv_spec ho).2.1, smul_eq_mul] at h0
  rcases mul_eq_zero.1 h0 with h1 | h1
  · have : k - k' = 0 := by exact_mod_cast h1
    omega
  · exact absurd h1 (ht_pos ho).ne'

theorem IsSection.abs_k_le {y : Fin d → ℤ} {Y : ℚ}
    (hy : ∀ j ≤ i, |(y (pv (cv Λ) j) : ℚ)| ≤ Y) {k : ℤ}
    (hk : redS Λ i (y + k • hv Λ i) ∈ canS Λ (i + 1)) :
    |(k : ℚ)| * ht Λ i ≤ tau i * cl Λ i + 2 ^ i * Y + eps Λ i := by
  have h' := h.succ ho
  have hg : HasPivots (cv Λ) (i + 1) := hasPivots_succ ho
  obtain ⟨hw0, hw1⟩ := h'.piv _ hk i (Nat.lt_succ_self i)
  have hor := h.orbit ho y k
  have hl := abs_lam_le (cv Λ) i (hg.mono _ (Nat.le_succ i)) (toQ y) Y (fun j hj => by
    rw [toQ_apply]
    exact hy j hj)
  have hpos := ht_pos ho
  have hw0' : (0 : ℚ) ≤ redS Λ i (y + k • hv Λ i) (pv (cv Λ) i) := by exact_mod_cast hw0
  rw [← abs_of_pos hpos, ← abs_mul]
  have a1 := (abs_le.1 hor).1
  have a2 := (abs_le.1 hor).2
  have b1 := (abs_le.1 hl).1
  have b2 := (abs_le.1 hl).2
  rw [abs_le]
  constructor <;> nlinarith

theorem IsSection.mem_succ_iff_finite {z : Fin d → ℤ} (hz : z ∈ canS Λ i)
    (hz0 : 0 ≤ z (pv (cv Λ) i)) (hz1 : (z (pv (cv Λ) i) : ℚ) ≤ tau d * cl Λ i) :
    z ∈ canS Λ (i + 1) ↔ ∀ q : ℕ, 1 ≤ q → q ≤ qB d →
      redS Λ i (z + (-(q : ℤ)) • hv Λ i) (pv (cv Λ) i) < 0 := by
  constructor
  · intro hz' q hq _
    exact ((mem_canS_succ Λ).1 hz').2.2 _ (by omega)
  · intro hq
    refine (mem_canS_succ Λ).2 ⟨hz, hz0, fun k hk => ?_⟩
    by_cases hkq : (-k).toNat ≤ qB d
    · have := hq (-k).toNat (by omega) hkq
      have e : (-(((-k).toNat : ℕ) : ℤ)) = k := by omega
      rwa [e] at this
    · push Not at hkq
      have hor0 := h.orbit ho z 0
      rw [zero_smul, add_zero, h.red_eq_self hz] at hor0
      have hor := h.orbit ho z k
      have hpos := ht_pos ho
      have hα := cl_le_alpha_ht ho
      have he := eps_le Λ ho
      have hcl := one_le_cl Λ ho
      have hcl' : (1 : ℚ) ≤ cl Λ i := by exact_mod_cast hcl
      have hk' : (qB d : ℚ) + 1 ≤ -k := by
        have : (qB d : ℤ) + 1 ≤ -k := by omega
        exact_mod_cast this
      have a1 := (abs_le.1 hor0).1
      have a2 := (abs_le.1 hor).2
      push_cast at a1
      have hka : ((qB d : ℚ) + 1) * cl Λ i ≤ (-k) * (alphaB d * ht Λ i) := by
        have h1 : ((qB d : ℚ) + 1) * cl Λ i ≤ (-k) * cl Λ i :=
          mul_le_mul_of_nonneg_right hk' (by linarith)
        have h2 : (-(k : ℚ)) * cl Λ i ≤ (-k) * (2 ^ (d * d + 1) * ht Λ i) :=
          mul_le_mul_of_nonneg_left hα (by linarith)
        unfold alphaB
        push_cast
        linarith
      have hQ : (qB d : ℚ) = alphaB d * tau d * (1 + 2 ^ (d + 1)) := by
        unfold qB
        push_cast
        ring
      have hαpos : (0 : ℚ) < alphaB d := by unfold alphaB; positivity
      have hφ : (redS Λ i (z + k • hv Λ i) (pv (cv Λ) i) : ℚ) < 0 := by
        have e2 : (2 : ℚ) ^ (d + 1) = 2 * 2 ^ d := by ring
        have ht0 : (0 : ℚ) ≤ tau d := Nat.cast_nonneg _
        have hcl0 : (0 : ℚ) ≤ cl Λ i := Nat.cast_nonneg _
        have key :
            (alphaB d : ℚ) * ((z (pv (cv Λ) i) : ℚ) + 2 * eps Λ i + k * ht Λ i) < 0 := by
          have hb : (z (pv (cv Λ) i) : ℚ) + 2 * eps Λ i ≤
              tau d * cl Λ i * (1 + 2 ^ (d + 1)) := by
            rw [e2]
            nlinarith
          have : (alphaB d : ℚ) * (tau d * cl Λ i * (1 + 2 ^ (d + 1))) <
              (-k) * (alphaB d * ht Λ i) := by
            have : (alphaB d : ℚ) * (tau d * cl Λ i * (1 + 2 ^ (d + 1))) = qB d * cl Λ i := by
              rw [hQ]
              ring
            rw [this]
            nlinarith
          nlinarith
        have : (z (pv (cv Λ) i) : ℚ) + 2 * eps Λ i + k * ht Λ i < 0 := by
          by_contra hge
          push Not at hge
          have := mul_nonneg hαpos.le hge
          linarith
        linarith
      exact_mod_cast hφ

end Enum

end B0180
