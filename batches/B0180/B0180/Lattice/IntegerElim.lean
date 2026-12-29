module

public import B0180.Lattice.Elim
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

open B0041

namespace B0180

open Finset

variable {d : ℕ} [NeZero d]

theorem exists_natAbs_le (y : Fin d → ℤ) : ∃ k, ∀ k', (y k').natAbs ≤ (y k).natAbs := by
  obtain ⟨k, -, hk⟩ := univ.exists_max_image (fun k => (y k).natAbs) univ_nonempty
  exact ⟨k, fun k' => hk k' (mem_univ _)⟩

def maxIndex (y : Fin d → ℤ) : Fin d :=
  (univ.filter fun k => ∀ k', (y k').natAbs ≤ (y k).natAbs).min'
    (by
      obtain ⟨k, hk⟩ := exists_natAbs_le y
      exact ⟨k, mem_filter.2 ⟨mem_univ k, hk⟩⟩)

theorem piv_smul_toQ {c : ℚ} (hc : c ≠ 0) (y : Fin d → ℤ) : piv (c • toQ y) = maxIndex y := by
  have e : (univ.filter fun k => ∀ k', |(c • toQ y) k'| ≤ |(c • toQ y) k|) =
      univ.filter fun k => ∀ k', (y k').natAbs ≤ (y k).natAbs := by
    ext k
    simp only [mem_filter, mem_univ, true_and, Pi.smul_apply, toQ_apply, smul_eq_mul, abs_mul]
    refine forall_congr' fun k' => ?_
    rw [mul_le_mul_iff_right₀ (abs_pos.2 hc), ← natAbs_cast, ← natAbs_cast]
    exact_mod_cast Iff.rfl
  unfold piv maxIndex
  congr 1

variable (v : ℕ → Fin d → ℤ)

def elimNum : ℕ → (Fin d → ℤ) → Fin d → ℤ
  | 0, z => z
  | i + 1, z => fun t => elimNum i (v i) (maxIndex (elimNum i (v i))) * elimNum i z t -
      elimNum i z (maxIndex (elimNum i (v i))) * elimNum i (v i) t

def elimDen : ℕ → ℤ
  | 0 => 1
  | i + 1 => elimDen i * elimNum v i (v i) (maxIndex (elimNum v i (v i)))

theorem elim_spec : ∀ i, HasPivots v i →
    elimDen v i ≠ 0 ∧ (∀ z, El v i (toQ z) = ((elimDen v i : ℚ))⁻¹ • toQ (elimNum v i z)) ∧
      ∀ j < i, pv v j = maxIndex (elimNum v j (v j)) := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨one_ne_zero, fun z => ?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    simp [elimDen, elimNum]
  | succ i ih =>
    intro hg
    obtain ⟨hD, hEl, hpv⟩ := ih (hg.mono v (Nat.le_succ i))
    set D := elimDen v i with hDdef
    set Y := elimNum v i (v i) with hY
    have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD
    have hyv : yv v i = ((D : ℚ))⁻¹ • toQ Y := hEl (v i)
    have hyv0 : yv v i ≠ 0 := hg i (Nat.lt_succ_self i)
    have hpi : pv v i = maxIndex Y := by
      show piv (yv v i) = _
      rw [hyv]
      exact piv_smul_toQ (inv_ne_zero hD') Y
    have hYp : Y (maxIndex Y) ≠ 0 := by
      have h := piv_ne_zero hyv0
      change yv v i (pv v i) ≠ 0 at h
      rw [hyv, hpi] at h
      simp only [Pi.smul_apply, toQ_apply, smul_eq_mul] at h
      exact_mod_cast right_ne_zero_of_mul h
    have hYp' : (Y (maxIndex Y) : ℚ) ≠ 0 := by exact_mod_cast hYp
    refine ⟨?_, fun z => ?_, fun j hj => ?_⟩
    · show D * Y (maxIndex Y) ≠ 0
      exact mul_ne_zero hD hYp
    · rw [El_succ, hEl z]
      funext t
      have hl : lam v i (toQ z) = ((D : ℚ))⁻¹ * (elimNum v i z (maxIndex Y) : ℚ) := by
        rw [lam_apply, hEl z, hpi]
        rfl
      have hg' : gv v i = ((Y (maxIndex Y) : ℚ))⁻¹ • toQ Y := by
        unfold gv
        rw [hyv, hpi]
        funext t'
        simp only [Pi.smul_apply, toQ_apply, smul_eq_mul]
        field_simp
      rw [hl, hg']
      simp only [Pi.sub_apply, Pi.smul_apply, toQ_apply, smul_eq_mul]
      show _ = ((D * Y (maxIndex Y) : ℤ) : ℚ)⁻¹ *
        ((Y (maxIndex Y) * elimNum v i z t - elimNum v i z (maxIndex Y) * Y t : ℤ) : ℚ)
      push_cast
      field_simp
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
      · exact hpv j h
      · subst h
        exact hpi

theorem elimDen_ne_zero {i : ℕ} (hg : HasPivots v i) : elimDen v i ≠ 0 := (elim_spec v i hg).1

theorem El_toQ_eq {i : ℕ} (hg : HasPivots v i) (z : Fin d → ℤ) :
    El v i (toQ z) = ((elimDen v i : ℚ))⁻¹ • toQ (elimNum v i z) := (elim_spec v i hg).2.1 z

theorem pv_eq_maxIndex {i j : ℕ} (hg : HasPivots v i) (hj : j < i) :
    pv v j = maxIndex (elimNum v j (v j)) := (elim_spec v i hg).2.2 j hj

theorem mem_Wsp_iff_elimNum {i : ℕ} (hg : HasPivots v i) (z : Fin d → ℤ) :
    toQ z ∈ Wsp v i ↔ elimNum v i z = 0 := by
  rw [← El_eq_zero_iff v hg, El_toQ_eq v hg z]
  have hD : ((elimDen v i : ℚ))⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast elimDen_ne_zero v hg)
  constructor
  · intro h
    funext t
    have := congrFun h t
    simp only [Pi.smul_apply, toQ_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero, hD,
      false_or] at this
    exact_mod_cast this
  · intro h
    rw [h, map_zero, smul_zero]

theorem lam_toQ_eq {i : ℕ} (hg : HasPivots v (i + 1)) (z : Fin d → ℤ) :
    lam v i (toQ z) = ((elimDen v i : ℚ))⁻¹ *
      (elimNum v i z (maxIndex (elimNum v i (v i))) : ℚ) := by
  rw [lam_apply, El_toQ_eq v (hg.mono v (Nat.le_succ i)) z,
    pv_eq_maxIndex v hg (Nat.lt_succ_self i)]
  rfl

end B0180
