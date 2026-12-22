module

public import B0041.Lattice.Elim
public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace B0041

open Finset

variable {d : ℕ} [NeZero d]

section Reduce

variable (v : ℕ → Fin d → ℤ)

theorem lam_toQ_v_lt {i j : ℕ} (hg : HasPivots v i) (hj : j < i) : lam v i (toQ (v j)) = 0 :=
  lam_eq_zero_of_mem v hg (toQ_mem_spanBelow v hj)

theorem lam_v_ne_zero {i : ℕ} (hg : HasPivots v (i + 1)) : lam v i (toQ (v i)) ≠ 0 := by
  rw [lam_v]
  exact piv_ne_zero (hg i (Nat.lt_succ_self i))

theorem lam_toQ_comb {i : ℕ} (hg : HasPivots v i) (x : Fin d → ℤ) (n : ℕ → ℤ) :
    lam v i (toQ (x - ∑ j ∈ range i, n j • v j)) = lam v i (toQ x) := by
  rw [map_sub, map_sub, map_sum, map_sum]
  have : ∑ j ∈ range i, lam v i (toQ (n j • v j)) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [toQ_zsmul, map_smul, lam_toQ_v_lt v hg (mem_range.1 hj), smul_zero]
  rw [this, sub_zero]

theorem exists_reduce : ∀ i, HasPivots v i → ∀ x : Fin d → ℤ, ∃ n : ℕ → ℤ, ∀ k < i,
    0 ≤ lam v k (toQ (x - ∑ j ∈ range i, n j • v j)) / lam v k (toQ (v k)) ∧
      lam v k (toQ (x - ∑ j ∈ range i, n j • v j)) / lam v k (toQ (v k)) < 1 := by
  intro i
  induction i with
  | zero => intro _ x; exact ⟨0, fun k hk => by omega⟩
  | succ i ih =>
    intro hg x
    have hgi : HasPivots v i := hg.mono v (Nat.le_succ i)
    set c := lam v i (toQ x) / lam v i (toQ (v i)) with hc
    obtain ⟨n', hn'⟩ := ih hgi (x - ⌊c⌋ • v i)
    refine ⟨fun j => if j = i then ⌊c⌋ else n' j, ?_⟩
    have hsum : x - ∑ j ∈ range (i + 1), (if j = i then ⌊c⌋ else n' j) • v j =
        (x - ⌊c⌋ • v i) - ∑ j ∈ range i, n' j • v j := by
      rw [sum_range_succ, ite_eq_left rfl]
      have : ∑ j ∈ range i, (if j = i then ⌊c⌋ else n' j) • v j = ∑ j ∈ range i, n' j • v j :=
        Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (Nat.ne_of_lt (mem_range.1 hj))]
      rw [this]
      abel
    intro k hk
    rw [hsum]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
    · exact hn' k hk
    · rw [hk, lam_toQ_comb v hgi, map_sub, map_sub, toQ_zsmul, map_smul, smul_eq_mul, sub_div,
        mul_div_assoc, div_self (lam_v_ne_zero v hg), mul_one, ← hc, Int.self_sub_floor]
      exact ⟨Int.fract_nonneg c, Int.fract_lt_one c⟩

end Reduce

variable (Λ : AddSubgroup (Fin d → ℤ))

theorem exists_den (i : ℕ) : ∃ Δ : ℕ, 0 < Δ ∧ ∀ z : Fin d → ℤ, ∃ m : ℤ,
    (Δ : ℚ) * lam (cv Λ) i (toQ z) = m := by
  set c : Fin d → ℚ := fun t => lam (cv Λ) i (Pi.single t 1) with hcdef
  refine ⟨∏ t, (c t).den, Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.2 fun t _ => (c t).den_nz),
    fun z => ?_⟩
  have hint : ∀ t, ∃ m : ℤ, ((∏ t, (c t).den : ℕ) : ℚ) * c t = m := by
    intro t
    obtain ⟨e, he⟩ : (c t).den ∣ ∏ t, (c t).den :=
      Finset.dvd_prod_of_mem (fun t => (c t).den) (Finset.mem_univ t)
    refine ⟨e * (c t).num, ?_⟩
    rw [he]
    push_cast
    rw [mul_comm ((c t).den : ℚ) (e : ℚ), mul_assoc, mul_comm ((c t).den : ℚ), Rat.mul_den_eq_num]
  choose m hm using hint
  refine ⟨∑ t, z t * m t, ?_⟩
  have hz : toQ z = ∑ t, (z t : ℚ) • (Pi.single t 1 : Fin d → ℚ) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hz, map_sum, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_smul, smul_eq_mul, ← hm t]
  simp only [hcdef]
  push_cast
  ring

theorem exists_height {i : ℕ} (ho : Out Λ (chainSpan Λ i)) : ∃ a : ℚ, 0 < a ∧
    (∀ h ∈ chainGroup Λ (i + 1), ∃ k : ℤ, lam (cv Λ) i (toQ h) = k * a) ∧
    ∃ h ∈ chainGroup Λ (i + 1), lam (cv Λ) i (toQ h) = a := by
  classical
  have hg : HasPivots (cv Λ) (i + 1) := hasPivots_cv Λ fun m hm => out_of_le Λ (by omega) ho
  obtain ⟨Δ, hΔ, hden⟩ := exists_den Λ i
  have hΔq : (0 : ℚ) < Δ := by exact_mod_cast hΔ
  have hvi : cv Λ i ∈ chainGroup Λ (i + 1) := cv_mem_chainGroup Λ (Nat.lt_succ_self i) ho
  have hne := lam_v_ne_zero (cv Λ) hg
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ h ∈ chainGroup Λ (i + 1), (Δ : ℚ) * lam (cv Λ) i (toQ h) = n := by
    obtain ⟨m, hm⟩ := hden (cv Λ i)
    have hm0 : m ≠ 0 := by
      rintro rfl
      apply hne
      have : (Δ : ℚ) * lam (cv Λ) i (toQ (cv Λ i)) = 0 := by rw [hm]; simp
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hΔq.ne'
      · exact h
    rcases lt_or_gt_of_ne hm0 with hlt | hgt
    · refine ⟨(-m).toNat, by omega, -cv Λ i, (chainGroup Λ (i + 1)).neg_mem hvi, ?_⟩
      rw [map_neg, map_neg, mul_neg, hm]
      have : ((-m).toNat : ℤ) = -m := Int.toNat_of_nonneg (by omega)
      rw [← Int.cast_natCast, this, Int.cast_neg]
    · refine ⟨m.toNat, by omega, cv Λ i, hvi, ?_⟩
      rw [hm]
      have : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
      rw [← Int.cast_natCast, this]
  set n0 := Nat.find hex with hn0
  obtain ⟨hn0pos, h0, hh0, hh0v⟩ := Nat.find_spec hex
  refine ⟨n0 / Δ, div_pos (by exact_mod_cast hn0pos) hΔq, fun h hh => ?_, h0, hh0, ?_⟩
  · obtain ⟨m, hm⟩ := hden h
    have hn0z : (0 : ℤ) < n0 := by exact_mod_cast hn0pos
    have hdef := Int.emod_def m n0
    have hr0 := Int.emod_nonneg m hn0z.ne'
    have hrlt := Int.emod_lt_of_pos m hn0z
    set q := m / n0
    set r := m % n0
    have hmr : m = r + n0 * q := by omega
    have hr : r = 0 := by
      by_contra hr
      have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
      have hmem : h - q • h0 ∈ chainGroup Λ (i + 1) :=
        (chainGroup Λ (i + 1)).sub_mem hh ((chainGroup Λ (i + 1)).zsmul_mem hh0 q)
      have hval : (Δ : ℚ) * lam (cv Λ) i (toQ (h - q • h0)) = ((r.toNat : ℕ) : ℚ) := by
        rw [map_sub, map_sub, toQ_zsmul, map_smul, smul_eq_mul, mul_sub, hm, mul_left_comm, hh0v]
        have : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr0
        rw [← Int.cast_natCast (r.toNat), this, hmr]
        push_cast
        ring
      have hle := Nat.find_min' hex ⟨by omega, _, hmem, hval⟩
      omega
    refine ⟨q, ?_⟩
    have e : (Δ : ℚ) * lam (cv Λ) i (toQ h) = (q : ℚ) * n0 := by
      rw [hm, hmr, hr]
      push_cast
      ring
    rw [← mul_div_assoc, eq_div_iff hΔq.ne', mul_comm]
    exact e
  · rw [eq_div_iff hΔq.ne', mul_comm]
    exact hh0v

noncomputable def ht (i : ℕ) : ℚ :=
  Classical.epsilon fun a : ℚ => 0 < a ∧
    (∀ h ∈ chainGroup Λ (i + 1), ∃ k : ℤ, lam (cv Λ) i (toQ h) = k * a) ∧
    ∃ h ∈ chainGroup Λ (i + 1), lam (cv Λ) i (toQ h) = a

section Height

variable {Λ} {i : ℕ} (ho : Out Λ (chainSpan Λ i))
include ho

theorem ht_spec : 0 < ht Λ i ∧
    (∀ h ∈ chainGroup Λ (i + 1), ∃ k : ℤ, lam (cv Λ) i (toQ h) = k * ht Λ i) ∧
    ∃ h ∈ chainGroup Λ (i + 1), lam (cv Λ) i (toQ h) = ht Λ i :=
  Classical.epsilon_spec (exists_height Λ ho)

theorem ht_pos : 0 < ht Λ i := (ht_spec ho).1

theorem hasPivots_succ : HasPivots (cv Λ) (i + 1) := hasPivots_cv Λ fun _ hm =>
    out_of_le Λ (by omega) ho

theorem ht_le : ht Λ i ≤ 2 ^ i * cl Λ i := by
  obtain ⟨k, hk⟩ := (ht_spec ho).2.1 (cv Λ i) (cv_mem_chainGroup Λ (Nat.lt_succ_self i) ho)
  have hne := lam_v_ne_zero (cv Λ) (hasPivots_succ ho)
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [hk] at hne
    simp at hne
  have h1 : |lam (cv Λ) i (toQ (cv Λ i))| ≤ 2 ^ i * cl Λ i :=
    abs_lam_v_le (cv Λ) ((hasPivots_succ ho).mono _ (Nat.le_succ i))
  have hpos := ht_pos ho
  have h2 : ht Λ i ≤ |(k : ℚ)| * ht Λ i := by
    have : (1 : ℚ) ≤ |(k : ℚ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hk0
    nlinarith
  rw [hk, abs_mul, abs_of_pos hpos] at h1
  linarith

end Height

noncomputable def hv (i : ℕ) : Fin d → ℤ :=
  Classical.epsilon fun h => h ∈ chainGroup Λ (i + 1) ∧ lam (cv Λ) i (toQ h) = ht Λ i ∧
    nrm h ≤ 2 ^ (i + 1) * cl Λ i

section Gen

variable {Λ} {i : ℕ} (ho : Out Λ (chainSpan Λ i))
include ho

theorem abs_le_of_lam_small {w : Fin d → ℚ} (hw : w ∈ spanBelow (cv Λ) i) {B : ℚ} (hB : 0 ≤ B)
    (hl : ∀ k < i, |lam (cv Λ) k w| ≤ 2 ^ k * B) (t : Fin d) : |w t| ≤ (2 ^ i - 1) * B := by
  have hgi : HasPivots (cv Λ) i := (hasPivots_succ ho).mono _ (Nat.le_succ i)
  have e := congrFun (sub_elimMap (cv Λ) i w) t
  rw [elimMap_eq_zero_of_mem (cv Λ) hgi hw, sub_zero, Finset.sum_apply] at e
  simp only [Pi.smul_apply, smul_eq_mul] at e
  rw [e]
  calc |∑ k ∈ range i, lam (cv Λ) k w * gv (cv Λ) k t|
      ≤ ∑ k ∈ range i, |lam (cv Λ) k w * gv (cv Λ) k t| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range i, 2 ^ k * B := sum_le_sum fun k hk => by
        have hk' := mem_range.1 hk
        rw [abs_mul]
        calc |lam (cv Λ) k w| * |gv (cv Λ) k t| ≤ 2 ^ k * B * 1 :=
              mul_le_mul (hl k hk') (abs_gv_le (cv Λ) (hgi k hk') t) (abs_nonneg _)
                (mul_nonneg (pow_nonneg (by norm_num) _) hB)
          _ = 2 ^ k * B := mul_one _
    _ = (2 ^ i - 1) * B := by rw [← sum_mul, sum_range_pow_two]

theorem lam_gv_of_lt {k : ℕ} (hk : k < i) : lam (cv Λ) k (gv (cv Λ) i) = 0 := by
  have hgi : HasPivots (cv Λ) i := (hasPivots_succ ho).mono _ (Nat.le_succ i)
  rw [lam_apply, elimMap_eq_self (cv Λ) (i := k) (z := gv (cv Λ) i)
    fun j hj => gv_piv_of_lt (cv Λ) hgi (by omega)]
  exact gv_piv_of_lt (cv Λ) hgi hk

theorem abs_lam_v_le_cl {k : ℕ} (hk : k ≤ i) :
    |lam (cv Λ) k (toQ (cv Λ k))| ≤ 2 ^ k * cl Λ i := by
  have hgk : HasPivots (cv Λ) k := (hasPivots_succ ho).mono _ (by omega)
  refine (abs_lam_v_le (cv Λ) hgk).trans ?_
  have := cl_mono Λ hk ho
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast this) (pow_nonneg (by norm_num) _)

theorem exists_short_gen : ∃ h, h ∈ chainGroup Λ (i + 1) ∧ lam (cv Λ) i (toQ h) = ht Λ i ∧
    nrm h ≤ 2 ^ (i + 1) * cl Λ i := by
  have hg := hasPivots_succ ho
  have hgi : HasPivots (cv Λ) i := hg.mono _ (Nat.le_succ i)
  obtain ⟨h', hh', hh'v⟩ := (ht_spec ho).2.2
  obtain ⟨n, hn⟩ := exists_reduce (cv Λ) i hgi h'
  set x := h' - ∑ j ∈ range i, n j • cv Λ j with hx
  have hxH : x ∈ chainGroup Λ (i + 1) := by
    refine (chainGroup Λ (i + 1)).sub_mem hh' ((chainGroup Λ (i + 1)).sum_mem fun j hj => ?_)
    exact (chainGroup Λ (i + 1)).zsmul_mem
      (cv_mem_chainGroup Λ (by have := mem_range.1 hj; omega)
        (out_of_le Λ (mem_range.1 hj).le ho)) _
  have hxv : lam (cv Λ) i (toQ x) = ht Λ i := by
    rw [hx, lam_toQ_comb (cv Λ) hgi, hh'v]
  refine ⟨x, hxH, hxv, ?_⟩
  set w := toQ x - ht Λ i • gv (cv Λ) i with hw
  have hxW : toQ x ∈ spanBelow (cv Λ) (i + 1) := by
    rw [spanBelow_cv]
    exact hxH.2
  have hwW : w ∈ spanBelow (cv Λ) i := by
    have := sub_lam_mem (cv Λ) hg hxW
    rwa [hxv] at this
  have hlw : ∀ k < i, |lam (cv Λ) k w| ≤ 2 ^ k * cl Λ i := by
    intro k hk
    have hgk : HasPivots (cv Λ) (k + 1) := hg.mono _ (by omega)
    have e : lam (cv Λ) k w = lam (cv Λ) k (toQ x) := by
      rw [hw, map_sub, map_smul, lam_gv_of_lt ho hk, smul_zero, sub_zero]
    rw [e]
    have hv0 := lam_v_ne_zero (cv Λ) hgk
    obtain ⟨h1, h2⟩ := hn k hk
    have habs : |lam (cv Λ) k (toQ x)| ≤ |lam (cv Λ) k (toQ (cv Λ k))| := by
      have h3 : |lam (cv Λ) k (toQ x) / lam (cv Λ) k (toQ (cv Λ k))| < 1 := by
        rw [abs_of_nonneg h1]
        exact h2
      rw [abs_div, div_lt_one (abs_pos.2 hv0)] at h3
      exact h3.le
    exact habs.trans (abs_lam_v_le_cl ho hk.le)
  have hcl0 : (0 : ℚ) ≤ cl Λ i := Nat.cast_nonneg _
  have hwt := abs_le_of_lam_small ho hwW hcl0 hlw
  rw [nrm_le_iff]
  intro t
  apply natAbs_le_of_abs_le
  have ex : ((x t : ℤ) : ℚ) = ht Λ i * gv (cv Λ) i t + w t := by
    rw [hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, toQ_apply]
    ring
  rw [ex]
  have hgt := abs_gv_le (cv Λ) (hg i (Nat.lt_succ_self i)) t
  have hpos := ht_pos ho
  have hle := ht_le ho
  have h1 : |ht Λ i * gv (cv Λ) i t| ≤ 2 ^ i * cl Λ i := by
    rw [abs_mul, abs_of_pos hpos]
    calc ht Λ i * |gv (cv Λ) i t| ≤ ht Λ i * 1 := mul_le_mul_of_nonneg_left hgt hpos.le
      _ ≤ 2 ^ i * cl Λ i := by linarith
  calc |ht Λ i * gv (cv Λ) i t + w t| ≤ |ht Λ i * gv (cv Λ) i t| + |w t| := abs_add_le _ _
    _ ≤ 2 ^ i * cl Λ i + (2 ^ i - 1) * cl Λ i := add_le_add h1 (hwt t)
    _ ≤ ((2 ^ (i + 1) * cl Λ i : ℕ) : ℚ) := by
        push_cast
        rw [pow_succ]
        nlinarith

theorem hv_spec : hv Λ i ∈ chainGroup Λ (i + 1) ∧ lam (cv Λ) i (toQ (hv Λ i)) = ht Λ i ∧
    nrm (hv Λ i) ≤ 2 ^ (i + 1) * cl Λ i :=
  Classical.epsilon_spec (exists_short_gen ho)

theorem exists_sub_hv_mem {h : Fin d → ℤ} (hh : h ∈ chainGroup Λ (i + 1)) :
    ∃ k : ℤ, h - k • hv Λ i ∈ chainGroup Λ i := by
  obtain ⟨k, hk⟩ := (ht_spec ho).2.1 h hh
  refine ⟨k, ?_⟩
  have hm : h - k • hv Λ i ∈ chainGroup Λ (i + 1) :=
    (chainGroup Λ (i + 1)).sub_mem hh ((chainGroup Λ (i + 1)).zsmul_mem (hv_spec ho).1 k)
  refine ⟨hm.1, ?_⟩
  have hl : lam (cv Λ) i (toQ (h - k • hv Λ i)) = 0 := by
    rw [map_sub, map_sub, toQ_zsmul, map_smul, (hv_spec ho).2.1, hk, smul_eq_mul, sub_self]
  have hmW : toQ (h - k • hv Λ i) ∈ spanBelow (cv Λ) (i + 1) := by
    rw [spanBelow_cv]
    exact hm.2
  have := sub_lam_mem (cv Λ) (hasPivots_succ ho) hmW
  rw [hl, zero_smul, sub_zero, spanBelow_cv] at this
  exact this

theorem cl_le_two_mul_ht : (cl Λ i : ℚ) ≤ 2 * (2 ^ (i + 1)) ^ i * ht Λ i := by
  classical
  have hg := hasPivots_succ ho
  have hgi : HasPivots (cv Λ) i := hg.mono _ (Nat.le_succ i)
  set T : ℕ := 2 ^ (i + 1) with hT
  set N : ℕ := T ^ i with hN
  have hTpos : (0 : ℚ) < T := by positivity
  obtain ⟨hhH, hhv, -⟩ := hv_spec ho
  have hred := fun k : ℕ => exists_reduce (cv Λ) i hgi ((k : ℤ) • hv Λ i)
  choose n hn using hred
  set R : ℕ → Fin d → ℤ := fun k => (k : ℤ) • hv Λ i - ∑ j ∈ range i, n k j • cv Λ j with hR
  set c : ℕ → Fin i → ℚ := fun k j =>
    lam (cv Λ) j (toQ (R k)) / lam (cv Λ) j (toQ (cv Λ j)) with hc
  have hc01 : ∀ k (j : Fin i), 0 ≤ c k j ∧ c k j < 1 := fun k j => hn k j j.2
  set f : ℕ → Fin i → ℕ := fun k j => (⌊(T : ℚ) * c k j⌋).toNat with hfdef
  have hfl : ∀ k (j : Fin i), 0 ≤ ⌊(T : ℚ) * c k j⌋ := fun k j =>
    Int.floor_nonneg.2 (mul_nonneg hTpos.le (hc01 k j).1)
  have hf : ∀ k ∈ range (N + 1), f k ∈ Fintype.piFinset fun _ : Fin i => range T := by
    intro k _
    rw [Fintype.mem_piFinset]
    intro j
    rw [mem_range]
    have h1 : ⌊(T : ℚ) * c k j⌋ < T := by
      rw [Int.floor_lt]
      push_cast
      nlinarith [(hc01 k j).2]
    have := hfl k j
    simp only [hfdef]
    omega
  have hcard : (Fintype.piFinset fun _ : Fin i => range T).card < (range (N + 1)).card := by
    rw [Fintype.card_piFinset, card_range]
    simp [hN]
  obtain ⟨k1, hk1, k2, hk2, hne, hfe⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hf
  have key : ∀ k k' : ℕ, k < k' → k' ≤ N → f k = f k' →
      (cl Λ i : ℚ) ≤ 2 * N * ht Λ i := by
    intro k k' hkk hk'N hfkk
    set δ := R k' - R k with hδ
    have hδe : δ = ((k' : ℤ) - k) • hv Λ i -
        ∑ j ∈ range i, (n k' j - n k j) • cv Λ j := by
      simp only [hδ, hR, sub_smul, Finset.sum_sub_distrib]
      abel
    have hδH : δ ∈ chainGroup Λ (i + 1) := by
      rw [hδe]
      refine (chainGroup Λ (i + 1)).sub_mem ((chainGroup Λ (i + 1)).zsmul_mem hhH _)
        ((chainGroup Λ (i + 1)).sum_mem fun j hj => (chainGroup Λ (i + 1)).zsmul_mem
          (cv_mem_chainGroup Λ (by have := mem_range.1 hj; omega)
            (out_of_le Λ (mem_range.1 hj).le ho)) _)
    have hpos := ht_pos ho
    have hlδ : lam (cv Λ) i (toQ δ) = ((k' : ℚ) - k) * ht Λ i := by
      rw [hδe, lam_toQ_comb (cv Λ) hgi, toQ_zsmul, map_smul, hhv, smul_eq_mul]
      push_cast
      ring
    have hkk' : (0 : ℚ) < (k' : ℚ) - k := by
      have : (k : ℚ) < k' := by exact_mod_cast hkk
      linarith
    have hδout : toQ δ ∉ chainSpan Λ i := by
      intro hmem
      have := lam_eq_zero_of_mem (cv Λ) hgi (z := toQ δ) (by rw [spanBelow_cv]; exact hmem)
      rw [hlδ] at this
      exact (mul_pos hkk' hpos).ne' this
    have hlow := cl_le_of_notMem ho hδH.1 hδout
    set w := toQ δ - lam (cv Λ) i (toQ δ) • gv (cv Λ) i with hw
    have hδW : toQ δ ∈ spanBelow (cv Λ) (i + 1) := by
      rw [spanBelow_cv]
      exact hδH.2
    have hwW : w ∈ spanBelow (cv Λ) i := sub_lam_mem (cv Λ) hg hδW
    have hlw : ∀ j < i, |lam (cv Λ) j w| * T ≤ 2 ^ j * cl Λ i := by
      intro j hj
      have e : lam (cv Λ) j w = lam (cv Λ) j (toQ (R k')) - lam (cv Λ) j (toQ (R k)) := by
        rw [hw, map_sub, map_smul, lam_gv_of_lt ho hj, smul_zero, sub_zero, hδ, map_sub,
          map_sub]
      have hv0 := lam_v_ne_zero (cv Λ) (hg.mono _ (by omega : j + 1 ≤ i + 1))
      have hck : ∀ m, lam (cv Λ) j (toQ (R m)) = c m ⟨j, hj⟩ * lam (cv Λ) j (toQ (cv Λ j)) :=
        fun m => (div_mul_cancel₀ _ hv0).symm
      have hfl' : ⌊(T : ℚ) * c k ⟨j, hj⟩⌋ = ⌊(T : ℚ) * c k' ⟨j, hj⟩⌋ := by
        have h1 := congrFun hfkk ⟨j, hj⟩
        simp only [hfdef] at h1
        have h2 := hfl k ⟨j, hj⟩
        have h3 := hfl k' ⟨j, hj⟩
        omega
      have hclose := Int.abs_sub_lt_one_of_floor_eq_floor hfl'
      have e2 : (T : ℚ) * c k ⟨j, hj⟩ - T * c k' ⟨j, hj⟩ = T * (c k ⟨j, hj⟩ - c k' ⟨j, hj⟩) := by
        ring
      rw [e2, abs_mul, abs_of_pos hTpos, abs_sub_comm] at hclose
      rw [e, hck k', hck k, ← sub_mul, abs_mul]
      have h4 : |c k' ⟨j, hj⟩ - c k ⟨j, hj⟩| * T ≤ 1 := by linarith
      calc |c k' ⟨j, hj⟩ - c k ⟨j, hj⟩| * |lam (cv Λ) j (toQ (cv Λ j))| * T
          = (|c k' ⟨j, hj⟩ - c k ⟨j, hj⟩| * T) * |lam (cv Λ) j (toQ (cv Λ j))| := by ring
        _ ≤ 1 * |lam (cv Λ) j (toQ (cv Λ j))| :=
            mul_le_mul_of_nonneg_right h4 (abs_nonneg _)
        _ ≤ 2 ^ j * cl Λ i := by rw [one_mul]; exact abs_lam_v_le_cl ho hj.le
    have hcl0 : (0 : ℚ) ≤ cl Λ i := Nat.cast_nonneg _
    have hwt : ∀ t, |w t| ≤ (2 ^ i - 1) * (cl Λ i / T) := by
      have hB : (0 : ℚ) ≤ cl Λ i / T := div_nonneg hcl0 hTpos.le
      refine abs_le_of_lam_small ho hwW hB fun j hj => ?_
      rw [← mul_div_assoc, le_div_iff₀ hTpos]
      exact hlw j hj
    obtain ⟨t0, -, ht0⟩ := Finset.exists_mem_eq_sup univ univ_nonempty (fun t => (δ t).natAbs)
    have hnrm : nrm δ = (δ t0).natAbs := ht0
    have hl1 : (cl Λ i : ℚ) ≤ |(δ t0 : ℚ)| := by
      rw [← natAbs_cast]
      exact_mod_cast hlow.trans hnrm.le
    have ex : ((δ t0 : ℤ) : ℚ) = lam (cv Λ) i (toQ δ) * gv (cv Λ) i t0 + w t0 := by
      rw [hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, toQ_apply]
      ring
    have hg0 := abs_gv_le (cv Λ) (hg i (Nat.lt_succ_self i)) t0
    have hkN : ((k' : ℚ) - k) ≤ N := by
      have h1 : (k' : ℚ) ≤ N := by exact_mod_cast hk'N
      have h2 : (0 : ℚ) ≤ k := Nat.cast_nonneg _
      linarith
    have h1 : |lam (cv Λ) i (toQ δ) * gv (cv Λ) i t0| ≤ N * ht Λ i := by
      rw [hlδ, abs_mul, abs_mul, abs_of_pos hkk', abs_of_pos hpos]
      calc ((k' : ℚ) - k) * ht Λ i * |gv (cv Λ) i t0| ≤ ((k' : ℚ) - k) * ht Λ i * 1 :=
            mul_le_mul_of_nonneg_left hg0 (mul_nonneg hkk'.le hpos.le)
        _ ≤ N * ht Λ i := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_right hkN hpos.le
    have hT2 : (T : ℚ) = 2 * 2 ^ i := by
      rw [hT]
      push_cast
      ring
    have h3 : ((2 : ℚ) ^ i - 1) * ((cl Λ i : ℚ) / T) ≤ (cl Λ i : ℚ) / 2 := by
      have hpow : (0 : ℚ) < 2 ^ i := by positivity
      calc ((2 : ℚ) ^ i - 1) * ((cl Λ i : ℚ) / T) ≤ 2 ^ i * ((cl Λ i : ℚ) / T) :=
            mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hcl0 hTpos.le)
        _ = cl Λ i / 2 := by
            rw [hT2, mul_div_assoc', mul_comm (2 : ℚ) ((2 : ℚ) ^ i),
              mul_div_mul_left _ _ hpow.ne']
    have h4 : |(δ t0 : ℚ)| ≤ N * ht Λ i + cl Λ i / 2 := by
      rw [ex]
      calc |lam (cv Λ) i (toQ δ) * gv (cv Λ) i t0 + w t0|
          ≤ |lam (cv Λ) i (toQ δ) * gv (cv Λ) i t0| + |w t0| := abs_add_le _ _
        _ ≤ N * ht Λ i + cl Λ i / 2 := add_le_add h1 ((hwt t0).trans h3)
    linarith
  have hk1' : k1 ≤ N := by have := mem_range.1 hk1; omega
  have hk2' : k2 ≤ N := by have := mem_range.1 hk2; omega
  have hmain : (cl Λ i : ℚ) ≤ 2 * N * ht Λ i := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact key k1 k2 h hk2' hfe
    · exact key k2 k1 h hk1' hfe.symm
  rw [hN, hT] at hmain
  push_cast at hmain
  exact hmain

theorem cl_le_alpha_ht : (cl Λ i : ℚ) ≤ 2 ^ (d * d + 1) * ht Λ i := by
  have hid := lt_d_of_out Λ ho
  have h1 := cl_le_two_mul_ht ho
  have hpos := ht_pos ho
  have h2 : (2 : ℚ) * (2 ^ (i + 1)) ^ i ≤ 2 ^ (d * d + 1) := by
    rw [← pow_mul, ← pow_succ']
    refine pow_le_pow_right₀ (by norm_num) ?_
    have : (i + 1) * i ≤ d * d := Nat.mul_le_mul (by omega) (by omega)
    omega
  calc (cl Λ i : ℚ) ≤ 2 * (2 ^ (i + 1)) ^ i * ht Λ i := h1
    _ ≤ 2 ^ (d * d + 1) * ht Λ i := mul_le_mul_of_nonneg_right h2 hpos.le

end Gen

end B0041
