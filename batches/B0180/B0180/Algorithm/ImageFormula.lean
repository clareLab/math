module

public import B0180.Algorithm.SetupReduction
public import B0180.Algorithm.CutBound
public import B0180.Algorithm.ReductionCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open B0180.Statements Finset

variable {d n K j : ℕ} [NeZero d] {s : Fin d → Equiv.Perm (Fin n)} {x : Fin n}

def valueBound (d n : ℕ) := 4 * (n + 2) ^ 2 ^ (d * 6 + 1)

theorem two_pow_le_big (n m : ℕ) : 2 ^ m ≤ (n + 2) ^ 2 ^ m :=
  (Nat.pow_le_pow_right (by omega) (Nat.lt_two_pow_self (n := m)).le).trans
    (Nat.pow_le_pow_left (by omega) _)

theorem big_sq (n e : ℕ) : (n + 2) ^ 2 ^ e * (n + 2) ^ 2 ^ e = (n + 2) ^ 2 ^ (e + 1) := by
  rw [← pow_add, pow_succ, mul_two]

omit [NeZero d] in
theorem valueBound_values (hd : 2 ≤ d) {c l : ℕ} (hc : 11 ≤ c) (hl : l ≤ d) :
    8 * (3 * valueBound d n + 2 * l + 4) * (3 * valueBound d n + 2 * l + 4) ≤
      (n + 2) ^ 2 ^ (d * c) := by
  obtain ⟨P, hPdef⟩ : ∃ P, P = (n + 2) ^ 2 ^ (d * 6 + 1) := ⟨_, rfl⟩
  have hv : valueBound d n = 4 * P := by unfold valueBound; rw [hPdef]
  have hP : 2 ^ (d * 6 + 1) ≤ P := hPdef ▸ two_pow_le_big n _
  have hd' : 2 * d + 4 ≤ 2 ^ (d * 6 + 1) := by
    have := Nat.lt_two_pow_self (n := d * 6 + 1)
    omega
  have h1 : 3 * valueBound d n + 2 * l + 4 ≤ 16 * P := by omega
  have h2 : 8 * (3 * valueBound d n + 2 * l + 4) * (3 * valueBound d n + 2 * l + 4) ≤
      2 ^ 11 * (P * P) :=
    calc _ ≤ 8 * (16 * P) * (16 * P) := by gcongr
      _ = 2 ^ 11 * (P * P) := by ring
  have h3 : 2 ^ 11 ≤ (n + 2) ^ 11 := Nat.pow_le_pow_left (by omega) 11
  have h4 : P * P = (n + 2) ^ 2 ^ (d * 6 + 2) := by rw [hPdef]; exact big_sq n _
  have h5 : 11 + 2 ^ (d * 6 + 2) ≤ 2 ^ (d * c) := by
    have a1 : 2 ^ (d * 6 + 2) * 2 ≤ 2 ^ (d * c) := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by omega) (by nlinarith)
    have a2 : 2 ^ 4 ≤ 2 ^ (d * 6 + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have a3 : (2 : ℕ) ^ 4 = 16 := by norm_num
    omega
  calc _ ≤ 2 ^ 11 * (P * P) := h2
    _ ≤ (n + 2) ^ 11 * (n + 2) ^ 2 ^ (d * 6 + 2) := by rw [h4]; exact Nat.mul_le_mul_right _ h3
    _ = (n + 2) ^ (11 + 2 ^ (d * 6 + 2)) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) h5

theorem imageMath_of (hd : 2 ≤ d) {c : ℕ} (hc : 11 ≤ c) (hj : j ≤ K) (hx : x ∈ cent s K j)
    (hr : scl K j ≤ n) (a : Fin d) {z : Fin d → ℤ} (hz : z ∈ QS s x (scl K j)) :
    ImageFormula (latC s x (scl K j)) (levC s x (scl K j)) (radiusMultiplier d * scl K j)
      (valueBound d n) (blockCuts s K j x) a z ((n + 2) ^ 2 ^ (d * c)) := by
  classical
  have hr1 : 1 ≤ scl K j := one_le_scl K j
  have hzC : z ∈ QC s x (scl K j) := (mem_filter.1 hz).1
  have hzn : nrm z ≤ c0B d * scl K j := nrm_le_of_mem_QC hzC
  have hl : levC s x (scl K j) ≤ d := lev_le_d _ _
  have hB : radiusMultiplier d * scl K j ≤ (n + 2) ^ 2 ^ (d * 6) := radiusMultiplier_mul_le d hr
  have hc0 : c0B d ≤ radiusMultiplier d := (radiusMultiplier_ge hd).2
  have hc0pos : 0 < c0B d := by unfold c0B; positivity
  have hRB : radiusMultiplier d ≤ radiusMultiplier d * scl K j := Nat.le_mul_of_pos_right _ hr1
  have hWP : (n + 2) ^ 2 ^ (d * 6) * (n + 2) ^ 2 ^ (d * 6) ≤ valueBound d n := by
    unfold valueBound
    rw [big_sq]
    omega
  have hat : cutRadius d (scl K j) 0 ≤ radiusMultiplier d * scl K j := cutRadius_le hd (by omega)
  have hW1 : c0B d * cutRadius d (scl K j) 0 ≤ valueBound d n :=
    (Nat.mul_le_mul (hc0.trans (hRB.trans hB)) (hat.trans hB)).trans hWP
  have hat0 : c0B d * scl K j + 1 ≤ cutRadius d (scl K j) 0 := by
    have hf : c0B d + 1 ≤ cutFactor d := by unfold cutFactor; omega
    have e : cutRadius d (scl K j) 0 = cutFactor d * scl K j := by
      unfold cutRadius
      rw [zero_add, pow_one]
    rw [e]
    nlinarith [Nat.mul_le_mul_right (scl K j) hf]
  have hcr : c0B d * scl K j ≤ valueBound d n :=
    (by omega : c0B d * scl K j ≤ c0B d * scl K j + 1).trans
      (hat0.trans ((Nat.le_mul_of_pos_left _ hc0pos).trans hW1))
  have hshift : nrm (z + Pi.single a 1) ≤ c0B d * scl K j + 1 := by
    rw [nrm_le_iff]
    intro t
    have h1 := natAbs_le_nrm z t
    simp only [Pi.add_apply, Pi.single_apply]
    refine (Int.natAbs_add_le _ _).trans ?_
    split_ifs
    · simp only [Int.natAbs_one]
      omega
    · simp only [Int.natAbs_zero]
      omega
  have hs : ReductionSizes d (radiusMultiplier d * scl K j) ((n + 2) ^ 2 ^ (d * c)) :=
    reductionSizes_of_bound hd (by omega) hB
  have hQd : d * d + 8 * d + 8 ≤ (n + 2) ^ 2 ^ (d * c) := by
    have h1 : d * d + 8 * d + 8 ≤ 2 ^ (d * c) := by
      have : d + 4 ≤ 2 ^ (d + 2) := by
        have := Nat.lt_two_pow_self (n := d)
        rw [pow_add]
        omega
      calc d * d + 8 * d + 8 ≤ (d + 4) * (d + 4) := by nlinarith
        _ ≤ 2 ^ (d + 2) * 2 ^ (d + 2) := Nat.mul_le_mul this this
        _ = 2 ^ (d + 2 + (d + 2)) := (pow_add _ _ _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by nlinarith)
    exact h1.trans (two_pow_le_big n _)
  have hone : 1 ≤ valueBound d n := by
    unfold valueBound
    have : 0 < (n + 2) ^ 2 ^ (d * 6 + 1) := by positivity
    omega
  have hll : levC s x (scl K j) * d ≤ d * d := Nat.mul_le_mul_right d hl
  refine ⟨hasPivots_cv_lev _ _, blockCuts_free hj hx, hone,
    fun t => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi t => ?_, fun i hi => ?_, by omega,
    ⟨by omega, by omega⟩, valueBound_values hd hc hl, fun i hi => ?_⟩
  · have := natAbs_le_nrm z t
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (this.trans hzn).trans hcr
  · obtain ⟨ho, hcl⟩ := out_of_lt_lev (latC s x (scl K j)) hi
    exact ⟨one_le_cl (Λ := latC s x (scl K j)) ho,
      hcl.trans ((Nat.le_mul_of_pos_left _ hc0pos).trans hcr)⟩
  · obtain ⟨-, hcl⟩ := out_of_lt_lev (latC s x (scl K j)) hi
    calc tau i * cl (latC s x (scl K j)) i ≤ c0B d * scl K j :=
          Nat.mul_le_mul ((tau_mono (by omega)).trans (tau_le_c0B d)) hcl
      _ ≤ _ := hcr
  · have hi2 : i ≤ lev (latC s x (scl K j)) (2 * scl K j) :=
      hi.trans (lev_mono (latC s x (scl K j)) (by omega))
    have h := redS_radius (Λ := latC s x (scl K j)) (r := scl K j) (t := 0) hi2
      (hshift.trans hat0)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast ((natAbs_le_nrm _ t).trans h).trans hW1
  · have h1 := reductionRadius_ge d (radiusMultiplier d * scl K j) i
    have h2 : c0B d * scl K j + 1 ≤ radiusMultiplier d * scl K j := by
      have : c0B d + 1 ≤ radiusMultiplier d := by
        have a1 := c0B_le d
        have a2 := radiusMultiplier_bound hd
        have a3 : 2 ^ (d ^ 2 + 3 * d + 2) * 2 ≤ 2 ^ (d ^ 2 + 6 * d + 11) := by
          rw [← pow_succ]
          exact Nat.pow_le_pow_right (by omega) (by omega)
        omega
      nlinarith
    omega
  · have hb := hs.bounds (hi.trans hl)
    refine ⟨hb.radius, hb.address, ?_⟩
    have h1 := hb.address
    have h2 : tableOffset d (radiusMultiplier d * scl K j) i +
        (2 * reductionRadius d (radiusMultiplier d * scl K j) i + 1) ^ d ≤
        (tableOffset d (radiusMultiplier d * scl K j) i +
          (2 * reductionRadius d (radiusMultiplier d * scl K j) i + 1) ^ d) * d :=
      Nat.le_mul_of_pos_right _ (NeZero.pos d)
    omega

omit [NeZero d] in
theorem c0B_mul_le_valueBound (hd : 2 ≤ d) {r : ℕ} (hr : r ≤ n) : c0B d * r ≤ valueBound d n := by
  refine (Nat.mul_le_mul_right r (radiusMultiplier_ge hd).2).trans
    ((radiusMultiplier_mul_le d hr).trans ?_)
  unfold valueBound
  rw [← big_sq]
  have : 1 ≤ (n + 2) ^ 2 ^ (d * 6) := Nat.one_le_pow _ _ (by omega)
  nlinarith

def SetupCore (setup : Command) (c : ℕ) : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∃ U Nc : ℕ, ∀ (n : ℕ) (s : Fin d → Equiv.Perm (Fin n)),
    ¬PairwiseCommuting s → ∀ j ≤ scaleIndex s, ∀ x ∈ cent s (scaleIndex s) j,
      ∃ F : State → Prop,
      SetupFrame s (scaleIndex s) j x F ((n + 2) ^ 2 ^ (d * c)) (2 + 2 * d * n) ∧
      Nc * (n + 1) ≤ (n + 2) ^ 2 ^ (d * c) ∧
      Triple ((n + 2) ^ 2 ^ (d * c)) (2 + 2 * d * n) setup
        (BlockInput s (scaleIndex s) j x)
        (SetupOutput s (scaleIndex s) j x F (radiusMultiplier d * scl (scaleIndex s) j)
          (Nc * (n + 1)) (valueBound d n)) (U * (n + 1) ^ 2)

theorem polyTime_of_setupCore (setup : Command) (c : ℕ) (hc : 11 ≤ c)
    (hs : setup.writesArray 29 = false) (hw : setup.wf 256 2 = true)
    (h : SetupCore setup c) :
    CorrectionProgram (fun d => 2 ^ (d * c + 1) + 3 * d + 522) := by
  refine polyTime_of_setup setup c (by omega) hs hw fun d _ hd => ?_
  obtain ⟨U, Nc, hu⟩ := h d hd
  refine ⟨U, Nc, fun n s hnc j hj x hx => ?_⟩
  obtain ⟨F, hf, hN, ht⟩ := hu n s hnc j hj x hx
  have hr := scale_le_card hnc j
  exact ⟨F, valueBound d n, hf, c0B_mul_le_valueBound hd hr, hN,
    fun a z hz => imageMath_of hd hc hj hx hr a hz, ht⟩

end B0180.Ram
