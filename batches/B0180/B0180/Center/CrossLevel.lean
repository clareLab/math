module

public import B0180.Center.Neighbor
import Mathlib.Tactic.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

open B0041 B0041.Statements

namespace B0180

open Finset

variable {d : ℕ} [NeZero d]

noncomputable def xexpNorm (Λ : AddSubgroup (Fin d → ℤ)) (b K : ℕ) :
    ℕ → Finset (Cut d) → Finset (Cut d)
  | 0, A => A
  | t + 1, A => xexpNorm Λ b K t ((A.image (nrmA Λ (b + t + 1))).biUnion (expand Λ (b + t) K))

variable {Λ : AddSubgroup (Fin d → ℤ)}

theorem card_xexpNorm_le (b K : ℕ) : ∀ (t : ℕ) (A : Finset (Cut d)),
    (xexpNorm Λ b K t A).card ≤ A.card * ((2 * K + 1) * (qB d + 3)) ^ t
  | 0, A => by simp [xexpNorm]
  | t + 1, A => by
    have ih := card_xexpNorm_le b K t ((A.image (nrmA Λ (b + t + 1))).biUnion (expand Λ (b + t) K))
    have h1 : ((A.image (nrmA Λ (b + t + 1))).biUnion (expand Λ (b + t) K)).card ≤
        A.card * ((2 * K + 1) * (qB d + 3)) := by
      refine card_biUnion_le.trans ?_
      calc ∑ a ∈ A.image (nrmA Λ (b + t + 1)), (expand Λ (b + t) K a).card
          ≤ ∑ _a ∈ A.image (nrmA Λ (b + t + 1)), (2 * K + 1) * (qB d + 3) :=
            sum_le_sum fun a _ => card_expand_le Λ _ _ a
        _ = (A.image (nrmA Λ (b + t + 1))).card * ((2 * K + 1) * (qB d + 3)) := by
            rw [sum_const, smul_eq_mul]
        _ ≤ A.card * ((2 * K + 1) * (qB d + 3)) := Nat.mul_le_mul_right _ card_image_le
    calc (xexpNorm Λ b K (t + 1) A).card
        ≤ ((A.image (nrmA Λ (b + t + 1))).biUnion (expand Λ (b + t) K)).card *
            ((2 * K + 1) * (qB d + 3)) ^ t := ih
      _ ≤ A.card * ((2 * K + 1) * (qB d + 3)) * ((2 * K + 1) * (qB d + 3)) ^ t :=
          Nat.mul_le_mul_right _ h1
      _ = A.card * ((2 * K + 1) * (qB d + 3)) ^ (t + 1) := by ring

theorem xexpNorm_succ (b K t : ℕ) (A : Finset (Cut d)) :
    xexpNorm Λ b K (t + 1) A =
      xexpNorm Λ b K t ((A.image (nrmA Λ (b + t + 1))).biUnion (expand Λ (b + t) K)) := rfl

theorem xexpNorm_free {r : ℕ} (b K t : ℕ) : ∀ A : Finset (Cut d),
    b + t ≤ lev Λ r → (∀ a ∈ A, a.2.1 ∉ Piv Λ (b + t)) →
      ∀ a ∈ xexpNorm Λ b K t A, a.2.1 ∉ Piv Λ b := by
  induction t with
  | zero => exact fun A _ hA a ha => hA a ha
  | succ t ih =>
    intro A hle hA
    rw [xexpNorm_succ]
    refine ih _ (by omega) fun a ha => ?_
    obtain ⟨a', ha', hb⟩ := mem_biUnion.1 ha
    obtain ⟨a'', ha'', he⟩ := mem_image.1 ha'
    have hg : HasPivots (cv Λ) (b + t + 1) := (hasPivots_cv_lev Λ r).mono _ (by omega)
    have h1 : a'.2.1 ∉ Piv Λ (b + t + 1) := by
      rw [← he]
      exact hA a'' ha''
    exact expand_free hg h1 hb

theorem cross_step_norm {r j : ℕ} (hj1 : lev Λ r ≤ j) (hj2 : j < lev Λ (2 * r)) {Y : ℕ}
    {a : Cut d} {z z' : Fin d → ℤ} (hz : nrm z ≤ Y * r) (hz' : nrm z' ≤ Y * r)
    (hzz : ∀ b ∈ expand Λ j (kX d (Y + tau d)) (nrmA Λ (j + 1) a),
      cutHolds Λ j b z ↔ cutHolds Λ j b z') :
    cutHolds Λ (j + 1) a z ↔ cutHolds Λ (j + 1) a z' := by
  have ho : Out Λ (Wc Λ j) := (out_of_lt_lev Λ hj2).1
  have h : IsSection Λ j := secOK_lev Λ (2 * r) hj2.le
  have h' := h.succ ho
  have hid := lt_d_of_out Λ ho
  have hlj : r < cl Λ j := by
    have ho' : Out Λ (Wc Λ (lev Λ r)) := out_of_le Λ hj1 ho
    rcases lev_spec Λ r with h1 | h1
    · exact absurd ho' h1
    · exact h1.trans_le (cl_mono Λ hj1 ho)
  have hβ : (nrmA Λ (j + 1) a).1 ∈ canS Λ (j + 1) := h'.red_mem _
  have hK : ∀ w : Fin d → ℤ, nrm w ≤ Y * r → ∀ k : ℤ,
      redS Λ j (w + (nrmA Λ (j + 1) a).1 + k • hv Λ j) ∈ canS Λ (j + 1) →
        |k| ≤ kX d (Y + tau d) := by
    intro w hw k hk
    have hl : (r : ℚ) < cl Λ j := by exact_mod_cast hlj
    have hr0 : (0 : ℚ) ≤ r := Nat.cast_nonneg _
    have hl0 : (0 : ℚ) < cl Λ j := by linarith
    have hY : (0 : ℚ) ≤ Y := Nat.cast_nonneg _
    have hτ : (0 : ℚ) ≤ tau d := Nat.cast_nonneg _
    have hy : ∀ m ≤ j, |((w + (nrmA Λ (j + 1) a).1) (pv (cv Λ) m) : ℚ)| ≤
        ((Y : ℚ) + tau d) * cl Λ j := by
      intro m hm
      obtain ⟨a2, b2⟩ := h'.piv _ hβ m (by omega)
      have hb : (tau m : ℚ) * cl Λ m ≤ tau d * cl Λ j :=
        mul_le_mul (by exact_mod_cast tau_mono (by omega)) (by exact_mod_cast cl_mono Λ hm ho)
          (Nat.cast_nonneg _) hτ
      have a2' : (0 : ℚ) ≤ (nrmA Λ (j + 1) a).1 (pv (cv Λ) m) := by exact_mod_cast a2
      have hw1 := abs_le_of_natAbs_le ((natAbs_le_nrm w (pv (cv Λ) m)).trans hw)
      have hw2 : ((Y * r : ℕ) : ℚ) ≤ Y * cl Λ j := by
        push_cast
        exact mul_le_mul_of_nonneg_left hl.le hY
      rw [Pi.add_apply]
      push_cast
      calc |(w (pv (cv Λ) m) : ℚ) + (nrmA Λ (j + 1) a).1 (pv (cv Λ) m)|
          ≤ |(w (pv (cv Λ) m) : ℚ)| + |((nrmA Λ (j + 1) a).1 (pv (cv Λ) m) : ℚ)| :=
            abs_add_le _ _
        _ ≤ Y * cl Λ j + tau d * cl Λ j := by
            rw [abs_of_nonneg a2']
            linarith
        _ = ((Y : ℚ) + tau d) * cl Λ j := by ring
    have hkb := h.abs_k_le ho hy hk
    have hα := cl_le_alpha_ht ho
    have he := eps_le Λ ho
    have hti : (tau j : ℚ) * cl Λ j ≤ tau d * cl Λ j :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast tau_mono hid.le) hl0.le
    have h2j : (2 : ℚ) ^ j ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hid.le
    have a2 : (2 : ℚ) ^ j * (((Y : ℚ) + tau d) * cl Λ j) ≤ 2 ^ d * ((Y + tau d) * cl Λ j) :=
      mul_le_mul_of_nonneg_right h2j (by positivity)
    have h1 : |(k : ℚ)| * ht Λ j ≤
        (tau d + 2 ^ d * ((Y : ℚ) + tau d) + 2 ^ d * tau d) * cl Λ j := by
      linarith
    have hαpos : (0 : ℚ) ≤ 2 ^ (d * d + 1) := by positivity
    have h2a := mul_le_mul_of_nonneg_left hα (abs_nonneg (k : ℚ))
    have h2b := mul_le_mul_of_nonneg_left h1 hαpos
    have h3 : |(k : ℚ)| * cl Λ j ≤
        (2 ^ (d * d + 1) * (tau d + 2 ^ d * ((Y : ℚ) + tau d) + 2 ^ d * tau d)) * cl Λ j := by
      linarith
    have h4 := le_of_mul_le_mul_right h3 hl0
    have h5 : ((|k| : ℤ) : ℚ) ≤ ((kX d (Y + tau d) : ℕ) : ℚ) := by
      rw [Int.cast_abs]
      unfold kX alphaB
      push_cast
      exact h4
    exact_mod_cast h5
  rw [← h'.cutHolds_nrmA a z, ← h'.cutHolds_nrmA a z']
  unfold cutHolds
  rw [h.red_succ_iff ho (hK z hz) _ _, h.red_succ_iff ho (hK z' hz') _ _]
  exact expand_iff Λ j (kX d (Y + tau d)) z z' _ _ _ hzz

theorem cross_level_norm {r b : ℕ} (hb : lev Λ r ≤ b) (Y t : ℕ) : ∀ A : Finset (Cut d),
    b + t ≤ lev Λ (2 * r) → ∀ z z' : Fin d → ℤ, nrm z ≤ Y * r → nrm z' ≤ Y * r →
      (∀ a ∈ xexpNorm Λ b (kX d (Y + tau d)) t A, cutHolds Λ b a z ↔ cutHolds Λ b a z') →
      ∀ a ∈ A, cutHolds Λ (b + t) a z ↔ cutHolds Λ (b + t) a z' := by
  induction t with
  | zero => exact fun A _ z z' _ _ hzz a ha => hzz a ha
  | succ t ih =>
    intro A hlev z z' hz hz' hzz
    rw [xexpNorm_succ] at hzz
    have ih' := ih _ (by omega) z z' hz hz' hzz
    intro a ha
    exact cross_step_norm (j := b + t) (by omega) (by omega) hz hz' fun b' hb' =>
      ih' b' (mem_biUnion.2 ⟨_, mem_image_of_mem _ ha, hb'⟩)

end B0180
