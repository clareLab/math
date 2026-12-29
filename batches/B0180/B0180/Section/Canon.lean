module

public import B0180.Lattice.Heights
public import Mathlib.Order.Int.LeastGreatest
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

variable {d : ℕ} [NeZero d]

def tau : ℕ → ℕ
  | 0 => 1
  | i + 1 => 2 ^ (i + 1) + 2 ^ (i + 2) * tau i

theorem tau_le_succ (i : ℕ) : tau i ≤ tau (i + 1) := by
  show tau i ≤ 2 ^ (i + 1) + 2 ^ (i + 2) * tau i
  have : tau i ≤ 2 ^ (i + 2) * tau i := Nat.le_mul_of_pos_left _ (by positivity)
  exact this.trans (Nat.le_add_left _ _)

theorem tau_mono {i j : ℕ} (h : i ≤ j) : tau i ≤ tau j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (tau_le_succ _)

theorem tau_step (i : ℕ) :
    (2 : ℚ) ^ i + 2 * (2 ^ i - 1) * tau (i - 1) ≤ tau i := by
  cases i with
  | zero => simp [tau]
  | succ m =>
    show (2 : ℚ) ^ (m + 1) + 2 * (2 ^ (m + 1) - 1) * tau m ≤
      ((2 ^ (m + 1) + 2 ^ (m + 2) * tau m : ℕ) : ℚ)
    push_cast
    have h1 : (0 : ℚ) ≤ tau m := Nat.cast_nonneg _
    have h2 : (2 : ℚ) ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
    rw [h2]
    nlinarith

variable (Λ : AddSubgroup (Fin d → ℤ))

noncomputable def sec : ℕ → Set (Fin d → ℤ) × ((Fin d → ℤ) → Fin d → ℤ)
  | 0 => (Set.univ, id)
  | i + 1 =>
    ({z | z ∈ (sec i).1 ∧ 0 ≤ z (pv (cv Λ) i) ∧
        ∀ k : ℤ, k < 0 → (sec i).2 (z + k • hv Λ i) (pv (cv Λ) i) < 0},
     fun z => Classical.epsilon fun w => (w ∈ (sec i).1 ∧ 0 ≤ w (pv (cv Λ) i) ∧
        ∀ k : ℤ, k < 0 → (sec i).2 (w + k • hv Λ i) (pv (cv Λ) i) < 0) ∧ w - z ∈ Hs Λ (i + 1))

noncomputable def canS (i : ℕ) : Set (Fin d → ℤ) := (sec Λ i).1

noncomputable def redS (i : ℕ) : (Fin d → ℤ) → Fin d → ℤ := (sec Λ i).2

@[simp] theorem canS_zero : canS Λ 0 = Set.univ := rfl

@[simp] theorem redS_zero (z : Fin d → ℤ) : redS Λ 0 z = z := rfl

theorem mem_canS_succ {i : ℕ} {z : Fin d → ℤ} : z ∈ canS Λ (i + 1) ↔
    z ∈ canS Λ i ∧ 0 ≤ z (pv (cv Λ) i) ∧
      ∀ k : ℤ, k < 0 → redS Λ i (z + k • hv Λ i) (pv (cv Λ) i) < 0 := Iff.rfl

theorem redS_succ (i : ℕ) (z : Fin d → ℤ) : redS Λ (i + 1) z =
    Classical.epsilon fun w => w ∈ canS Λ (i + 1) ∧ w - z ∈ Hs Λ (i + 1) := rfl

structure IsSection (i : ℕ) : Prop where
  red_sub : ∀ z, redS Λ i z - z ∈ Hs Λ i
  red_mem : ∀ z, redS Λ i z ∈ canS Λ i
  uniq : ∀ z z', z ∈ canS Λ i → z' ∈ canS Λ i → z' - z ∈ Hs Λ i → z = z'
  shift : ∀ z f, (∀ j < i, f (pv (cv Λ) j) = 0) → z ∈ canS Λ i → z + f ∈ canS Λ i
  piv : ∀ z ∈ canS Λ i, ∀ j < i,
    0 ≤ z (pv (cv Λ) j) ∧ (z (pv (cv Λ) j) : ℚ) ≤ tau j * cl Λ j

noncomputable def eps (i : ℕ) : ℚ := (2 ^ i - 1) * (tau (i - 1) * cl Λ i)

section Canonical

variable {Λ} {i : ℕ} (h : IsSection Λ i)
include h

theorem IsSection.red_eq_self {z : Fin d → ℤ} (hz : z ∈ canS Λ i) : redS Λ i z = z :=
  (h.uniq z (redS Λ i z) hz (h.red_mem z) (h.red_sub z)).symm

theorem IsSection.red_add {z η : Fin d → ℤ} (hη : η ∈ Hs Λ i) : redS Λ i (z + η) = redS Λ i z := by
  refine (h.uniq _ _ (h.red_mem z) (h.red_mem (z + η)) ?_).symm
  have e : redS Λ i (z + η) - redS Λ i z =
      (redS Λ i (z + η) - (z + η)) - (redS Λ i z - z) + η := by abel
  rw [e]
  exact (Hs Λ i).add_mem ((Hs Λ i).sub_mem (h.red_sub _) (h.red_sub _)) hη

theorem IsSection.red_congr {z z' : Fin d → ℤ} (hzz : z' - z ∈ Hs Λ i) : redS Λ i
      z' = redS Λ i z := by
  have e : z' = z + (z' - z) := by abel
  rw [e, h.red_add hzz]

theorem IsSection.shift_iff {z f : Fin d → ℤ} (hf : ∀ j < i, f (pv (cv Λ) j) = 0) :
    z + f ∈ canS Λ i ↔ z ∈ canS Λ i := by
  refine ⟨fun hz => ?_, h.shift z f hf⟩
  have := h.shift (z + f) (-f) (fun j hj => by simp [hf j hj]) hz
  rwa [add_neg_cancel_right] at this

theorem IsSection.red_shift {z f : Fin d → ℤ} (hf : ∀ j < i, f (pv (cv Λ) j) = 0) :
    redS Λ i (z + f) = redS Λ i z + f := by
  refine (h.uniq _ _ (h.shift _ f hf (h.red_mem z)) (h.red_mem (z + f)) ?_).symm
  have e : redS Λ i (z + f) - (redS Λ i z + f) =
      (redS Λ i (z + f) - (z + f)) - (redS Λ i z - z) := by abel
  rw [e]
  exact (Hs Λ i).sub_mem (h.red_sub _) (h.red_sub _)

theorem IsSection.red_red (a c : Fin d → ℤ) : redS Λ i (redS Λ i a + c) = redS Λ i (a + c) := by
  apply h.red_congr
  have e : redS Λ i a + c - (a + c) = redS Λ i a - a := by abel
  rw [e]
  exact h.red_sub a

theorem IsSection.abs_piv_le (ho : Out Λ (Wc Λ i)) {w : Fin d → ℤ} (hw : w ∈ canS Λ i) {j : ℕ}
    (hj : j < i) : |(w (pv (cv Λ) j) : ℚ)| ≤ tau (i - 1) * cl Λ i := by
  obtain ⟨h0, h1⟩ := h.piv w hw j hj
  rw [abs_of_nonneg (by exact_mod_cast h0)]
  refine h1.trans ?_
  have ht : (tau j : ℚ) ≤ tau (i - 1) := by exact_mod_cast tau_mono (by omega)
  have hc : (cl Λ j : ℚ) ≤ cl Λ i := by exact_mod_cast cl_mono Λ hj.le ho
  exact mul_le_mul ht hc (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem IsSection.orbit (ho : Out Λ (Wc Λ i)) (z : Fin d → ℤ) (k : ℤ) :
    |(redS Λ i (z + k • hv Λ i) (pv (cv Λ) i) : ℚ) - lam (cv Λ) i (toQ z) - k * ht Λ i| ≤
      eps Λ i := by
  have hg : HasPivots (cv Λ) (i + 1) := hasPivots_succ ho
  have hgi : HasPivots (cv Λ) i := hg.mono _ (Nat.le_succ i)
  set w := redS Λ i (z + k • hv Λ i) with hw
  have hlw : lam (cv Λ) i (toQ w) = lam (cv Λ) i (toQ z) + k * ht Λ i := by
    have hmem : toQ (w - (z + k • hv Λ i)) ∈ Wsp (cv Λ) i := by
      rw [Wsp_cv]
      exact (h.red_sub _).2
    have h0 := lam_eq_zero_of_mem (cv Λ) hgi hmem
    rw [map_sub, map_sub, map_add, map_add, toQ_zsmul, map_smul, (hv_spec ho).2.1,
      smul_eq_mul] at h0
    linarith
  have hB : (0 : ℚ) ≤ tau (i - 1) * cl Λ i := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hres := abs_sub_El_le (cv Λ) hgi hB (z := toQ w)
    (fun j hj => by
      rw [toQ_apply]
      exact h.abs_piv_le ho (h.red_mem _) hj) (pv (cv Λ) i)
  rw [Pi.sub_apply, toQ_apply, ← lam_apply] at hres
  have e : (w (pv (cv Λ) i) : ℚ) - lam (cv Λ) i (toQ z) - k * ht Λ i =
      (w (pv (cv Λ) i) : ℚ) - lam (cv Λ) i (toQ w) := by
    rw [hlw]
    ring
  rw [e]
  unfold eps
  linarith

theorem IsSection.exists_kstar (ho : Out Λ (Wc Λ i)) (z : Fin d → ℤ) :
    ∃ k : ℤ, 0 ≤ redS Λ i (z + k • hv Λ i) (pv (cv Λ) i) ∧
      ∀ k' : ℤ, 0 ≤ redS Λ i (z + k' • hv Λ i) (pv (cv Λ) i) → k ≤ k' := by
  have ha := ht_pos ho
  set l := lam (cv Λ) i (toQ z)
  set e := eps Λ i
  apply Int.exists_least_of_bdd
  · refine ⟨⌊-(l + e) / ht Λ i⌋, fun k hk => ?_⟩
    have h1 := h.orbit ho z k
    have h2 : (0 : ℚ) ≤ redS Λ i (z + k • hv Λ i) (pv (cv Λ) i) := by exact_mod_cast hk
    have h3 : -(l + e) ≤ k * ht Λ i := by
      have := (abs_le.1 h1).2
      linarith
    have h4 : -(l + e) / ht Λ i ≤ k := by
      rw [div_le_iff₀ ha]
      exact h3
    exact Int.cast_le.1 ((Int.floor_le _).trans h4)
  · refine ⟨⌈(e - l) / ht Λ i⌉, ?_⟩
    have h1 := h.orbit ho z ⌈(e - l) / ht Λ i⌉
    have h2 : (e - l) / ht Λ i ≤ ⌈(e - l) / ht Λ i⌉ := Int.le_ceil _
    have h3 : e - l ≤ ⌈(e - l) / ht Λ i⌉ * ht Λ i := (div_le_iff₀ ha).1 h2
    have h4 := (abs_le.1 h1).1
    have h5 : (0 : ℚ) ≤ redS Λ i (z + ⌈(e - l) / ht Λ i⌉ • hv Λ i) (pv (cv Λ) i) := by linarith
    exact_mod_cast h5

theorem IsSection.succ (ho : Out Λ (Wc Λ i)) : IsSection Λ (i + 1) := by
  have hpos := ht_pos ho
  have hHi : Hs Λ i ≤ Hs Λ (i + 1) := Hs_mono Λ (Nat.le_succ i)
  have hhv := (hv_spec ho).1
  have hex : ∀ z, ∃ w, w ∈ canS Λ (i + 1) ∧ w - z ∈ Hs Λ (i + 1) := by
    intro z
    obtain ⟨k, hk0, hkmin⟩ := h.exists_kstar ho z
    refine ⟨redS Λ i (z + k • hv Λ i), ⟨h.red_mem _, hk0, fun k' hk' => ?_⟩, ?_⟩
    · have e : redS Λ i (redS Λ i (z + k • hv Λ i) + k' • hv Λ i) =
          redS Λ i (z + (k + k') • hv Λ i) := by
        rw [h.red_red, add_smul, add_assoc]
      show redS Λ i (redS Λ i (z + k • hv Λ i) + k' • hv Λ i) (pv (cv Λ) i) < 0
      rw [e]
      by_contra hneg
      push Not at hneg
      have := hkmin (k + k') hneg
      omega
    · have e : redS Λ i (z + k • hv Λ i) - z =
          (redS Λ i (z + k • hv Λ i) - (z + k • hv Λ i)) + k • hv Λ i := by abel
      rw [e]
      exact (Hs Λ (i + 1)).add_mem (hHi (h.red_sub _)) ((Hs Λ (i + 1)).zsmul_mem hhv k)
  have hspec : ∀ z, redS Λ (i + 1) z ∈ canS Λ (i + 1) ∧ redS Λ (i + 1) z - z ∈ Hs Λ (i + 1) :=
    fun z => Classical.epsilon_spec (hex z)
  refine ⟨fun z => (hspec z).2, fun z => (hspec z).1, ?_, ?_, ?_⟩
  · intro z z' hz hz' hzz
    obtain ⟨k, hk⟩ := exists_sub_hv_mem ho hzz
    obtain ⟨hzi, hzp, hzneg⟩ := (mem_canS_succ Λ).1 hz
    obtain ⟨hzi', hzp', hzneg'⟩ := (mem_canS_succ Λ).1 hz'
    have e1 : redS Λ i (z + k • hv Λ i) = z' := by
      rw [← h.red_eq_self hzi']
      apply h.red_congr
      have e : z + k • hv Λ i - z' = -(z' - z - k • hv Λ i) := by abel
      rw [e]
      exact (Hs Λ i).neg_mem hk
    have e2 : redS Λ i (z' + (-k) • hv Λ i) = z := by
      rw [← h.red_eq_self hzi]
      apply h.red_congr
      have e : z' + (-k) • hv Λ i - z = z' - z - k • hv Λ i := by rw [neg_smul]; abel
      rw [e]
      exact hk
    have hk0 : k = 0 := by
      rcases lt_trichotomy k 0 with hlt | heq | hgt
      · have := hzneg k hlt
        rw [e1] at this
        omega
      · exact heq
      · have := hzneg' (-k) (by omega)
        rw [e2] at this
        omega
    rw [hk0, zero_smul, sub_zero] at hk
    exact h.uniq z z' hzi hzi' hk
  · intro z f hf hz
    obtain ⟨hzi, hzp, hzneg⟩ := (mem_canS_succ Λ).1 hz
    refine (mem_canS_succ Λ).2 ⟨h.shift z f (fun j hj => hf j (by omega)) hzi, ?_, ?_⟩
    · rw [Pi.add_apply, hf i (Nat.lt_succ_self i), add_zero]
      exact hzp
    · intro k hk
      have e : z + f + k • hv Λ i = (z + k • hv Λ i) + f := by abel
      rw [e, h.red_shift (fun j hj => hf j (by omega)), Pi.add_apply,
        hf i (Nat.lt_succ_self i), add_zero]
      exact hzneg k hk
  · intro z hz j hj
    obtain ⟨hzi, hzp, hzneg⟩ := (mem_canS_succ Λ).1 hz
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · exact h.piv z hzi j hj
    · rw [hj]
      refine ⟨hzp, ?_⟩
      have h0 := h.orbit ho z 0
      rw [zero_smul, add_zero, h.red_eq_self hzi] at h0
      have h1 := h.orbit ho z (-1)
      have hneg := hzneg (-1) (by norm_num)
      have hneg' : (redS Λ i (z + (-1 : ℤ) • hv Λ i) (pv (cv Λ) i) : ℚ) < 0 := by
        exact_mod_cast hneg
      have hup : (z (pv (cv Λ) i) : ℚ) < ht Λ i + 2 * eps Λ i := by
        have a1 := (abs_le.1 h0).2
        have a2 := (abs_le.1 h1).1
        push_cast at a1 a2
        linarith
      have hle := ht_le ho
      have hstep := tau_step i
      have hcl : (0 : ℚ) ≤ cl Λ i := Nat.cast_nonneg _
      have : ht Λ i + 2 * eps Λ i ≤ tau i * cl Λ i := by
        unfold eps
        have := mul_le_mul_of_nonneg_right hstep hcl
        nlinarith
      linarith

end Canonical

theorem secOK_zero : IsSection Λ 0 := by
  refine ⟨fun z => by simp, fun z => Set.mem_univ _, ?_, fun _ _ _ _ => Set.mem_univ _,
    fun _ _ j hj => absurd hj (Nat.not_lt_zero j)⟩
  intro z z' _ _ hzz
  have h0 : toQ (z' - z) = 0 := by
    have := ((mem_Hs Λ).1 hzz).2
    rwa [Wc_zero, Submodule.mem_bot] at this
  have : z' - z = 0 := toQ_injective (by rw [h0, map_zero])
  exact (sub_eq_zero.1 this).symm

theorem secOK : ∀ i, (∀ m < i, Out Λ (Wc Λ m)) → IsSection Λ i
  | 0, _ => secOK_zero Λ
  | i + 1, h => (secOK i fun m hm => h m (by omega)).succ (h i (Nat.lt_succ_self i))

theorem secOK_lev (r : ℕ) {i : ℕ} (hi : i ≤ lev Λ r) : IsSection Λ i :=
  secOK Λ i fun m hm => (out_of_lt_lev Λ (r := r) (i := m) (by omega)).1

end B0180
