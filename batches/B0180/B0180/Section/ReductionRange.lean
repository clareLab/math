module

public import B0180.Center.Neighbor
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open B0041 B0041.Statements

namespace B0180

variable {d : ℕ} [NeZero d] {Λ : AddSubgroup (Fin d → ℤ)} {i B : ℕ}

def reductionFactor (d : ℕ) := 1 + 2 ^ d * kX d 1

noncomputable def reductionLimit (Λ : AddSubgroup (Fin d → ℤ)) (i B : ℕ) :=
  kX d 1 * B / cl Λ i

omit [NeZero d] in
theorem reductionLimit_le (Λ : AddSubgroup (Fin d → ℤ)) (i B : ℕ) :
    reductionLimit Λ i B ≤ kX d 1 * B := Nat.div_le_self _ _

theorem reductionArgument_le (ho : Out Λ (Wc Λ i)) {z : Fin d → ℤ} (hz : nrm z ≤ B)
    {k : ℤ} (hk : k.natAbs ≤ reductionLimit Λ i B) :
    nrm (z + k • hv Λ i) ≤ reductionFactor d * B := by
  have hd := lt_d_of_out Λ ho
  have he : k.natAbs * cl Λ i ≤ kX d 1 * B :=
    (Nat.le_div_iff_mul_le (one_le_cl Λ ho)).1 hk
  calc
    _ ≤ nrm z + k.natAbs * nrm (hv Λ i) :=
      (nrm_add_le _ _).trans (Nat.add_le_add_left (nrm_zsmul_le _ _) _)
    _ ≤ B + k.natAbs * (2 ^ d * cl Λ i) :=
      Nat.add_le_add hz (Nat.mul_le_mul_left _
        ((hv_spec ho).2.2.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hd))))
    _ = B + 2 ^ d * (k.natAbs * cl Λ i) := by ring
    _ ≤ B + 2 ^ d * (kX d 1 * B) := by gcongr
    _ = _ := by unfold reductionFactor; ring

theorem IsSection.reductionLimit_bound (h : IsSection Λ i) (ho : Out Λ (Wc Λ i))
    (hc : cl Λ i ≤ B) {z : Fin d → ℤ} (hz : nrm z ≤ B) {k : ℤ}
    (hk : redS Λ i (z + k • hv Λ i) ∈ canS Λ (i + 1)) :
    k.natAbs ≤ reductionLimit Λ i B := by
  have hid := lt_d_of_out Λ ho
  have hn := h.abs_k_le ho (Y := (B : ℚ))
    (fun j _ => (abs_le_nrm z _).trans (by exact_mod_cast hz)) hk
  have h1 : (tau i : ℚ) * cl Λ i ≤ tau d * B :=
    mul_le_mul (by exact_mod_cast tau_mono hid.le) (by exact_mod_cast hc)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h2 : (2 : ℚ) ^ i * B ≤ 2 ^ d * B :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hid.le) (Nat.cast_nonneg _)
  have h3 : eps Λ i ≤ 2 ^ d * (tau d : ℚ) * B := (eps_le Λ ho).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by positivity))
  have h4 := add_le_add (add_le_add h1 h2) h3
  have ha := mul_le_mul_of_nonneg_left (cl_le_alpha_ht ho) (abs_nonneg (k : ℚ))
  have hb := mul_le_mul_of_nonneg_left (hn.trans h4)
    (show (0 : ℚ) ≤ 2 ^ (d * d + 1) by positivity)
  have hle : |(k : ℚ)| * cl Λ i ≤ (kX d 1 : ℚ) * B := by
    unfold kX alphaB
    push_cast
    linarith
  apply (Nat.le_div_iff_mul_le (one_le_cl Λ ho)).2
  rw [← Int.cast_abs, Int.abs_eq_natAbs] at hle
  exact_mod_cast hle

noncomputable def reductionPoint (Λ : AddSubgroup (Fin d → ℤ)) (i B : ℕ)
    (z : Fin d → ℤ) (j : ℕ) : Fin d → ℤ :=
  z + ((j : ℤ) - reductionLimit Λ i B) • hv Λ i

theorem reductionPoint_le (ho : Out Λ (Wc Λ i)) {z : Fin d → ℤ} (hz : nrm z ≤ B)
    {j : ℕ} (hj : j < 2 * reductionLimit Λ i B + 1) :
    nrm (reductionPoint Λ i B z j) ≤ reductionFactor d * B :=
  reductionArgument_le ho hz (by omega)

theorem IsSection.reduction_scan (h : IsSection Λ i) (ho : Out Λ (Wc Λ i))
    (hc : cl Λ i ≤ B) {z : Fin d → ℤ} (hz : nrm z ≤ B) :
    ∃ j < 2 * reductionLimit Λ i B + 1,
      redS Λ i (reductionPoint Λ i B z j) = redS Λ (i + 1) z ∧
      0 ≤ redS Λ i (reductionPoint Λ i B z j) (pv (cv Λ) i) ∧
      ∀ m < j, redS Λ i (reductionPoint Λ i B z m) (pv (cv Λ) i) < 0 := by
  obtain ⟨k, hk⟩ := h.exists_redS_succ ho z
  have hcan := (h.succ ho).red_mem z
  rw [hk] at hcan
  have hlim := h.reductionLimit_bound ho hc hz hcan
  obtain ⟨-, hp, hn⟩ := (mem_canS_succ Λ).1 hcan
  let j := (k + (reductionLimit Λ i B : ℤ)).toNat
  have hj : (j : ℤ) - reductionLimit Λ i B = k := by unfold j; omega
  refine ⟨j, by omega, ?_, ?_, fun m hm => ?_⟩
  · rw [reductionPoint, hj, hk]
  · rw [reductionPoint, hj]
    exact hp
  · have hneg := hn ((m : ℤ) - j) (by omega)
    rw [h.red_red, add_assoc, ← add_smul,
      show k + ((m : ℤ) - j) = (m : ℤ) - reductionLimit Λ i B by omega] at hneg
    exact hneg

def reductionRadius (d B i : ℕ) := reductionFactor d ^ (d - i) * B

theorem reductionRadius_ge (d B i : ℕ) : B ≤ reductionRadius d B i :=
  Nat.le_mul_of_pos_left _ (pow_pos (by unfold reductionFactor; omega) _)

theorem reductionRadius_succ {i d : ℕ} (hi : i < d) (B : ℕ) :
    reductionRadius d B i = reductionFactor d * reductionRadius d B (i + 1) := by
  unfold reductionRadius
  rw [show d - i = d - (i + 1) + 1 by omega, pow_succ', Nat.mul_assoc]

end B0180
