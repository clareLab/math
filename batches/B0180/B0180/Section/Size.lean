module

public import B0180.Section.Canon
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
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

variable {d : ℕ} [NeZero d] (Λ : AddSubgroup (Fin d → ℤ))

noncomputable def Piv (i : ℕ) : Finset (Fin d) := (range i).image (pv (cv Λ))

theorem pv_mem_Piv {i j : ℕ} (hj : j < i) : pv (cv Λ) j ∈ Piv Λ i :=
  mem_image_of_mem _ (mem_range.2 hj)

theorem mem_Piv {i : ℕ} {t : Fin d} : t ∈ Piv Λ i ↔ ∃ j < i, pv (cv Λ) j = t := by
  simp [Piv]

noncomputable def pp (i : ℕ) (z : Fin d → ℤ) : Fin d → ℤ := fun t => if t ∈ Piv Λ i then z t else 0

theorem pp_apply_piv {i j : ℕ} (hj : j < i) (z : Fin d → ℤ) :
    pp Λ i z (pv (cv Λ) j) = z (pv (cv Λ) j) := by
  simp [pp, pv_mem_Piv Λ hj]

theorem free_sub_pp (i : ℕ) (z : Fin d → ℤ) : ∀ j < i, (z - pp Λ i z) (pv (cv Λ) j) = 0 := by
  intro j hj
  rw [Pi.sub_apply, pp_apply_piv Λ hj, sub_self]

theorem pp_add_sub (i : ℕ) (z : Fin d → ℤ) : pp Λ i z + (z - pp Λ i z) = z := by abel

theorem pp_pp (i : ℕ) (z : Fin d → ℤ) : pp Λ i (pp Λ i z) = pp Λ i z := by
  funext t
  by_cases ht : t ∈ Piv Λ i <;> simp [pp, ht]

theorem pp_eq_self {i : ℕ} {z : Fin d → ℤ} (hz : ∀ t ∉ Piv Λ i, z t = 0) : pp Λ i z = z := by
  funext t
  by_cases ht : t ∈ Piv Λ i
  · simp [pp, ht]
  · simp [pp, ht, hz t ht]

section Canonical

variable {Λ} {i : ℕ} (h : IsSection Λ i)
include h

theorem IsSection.mem_iff_pp {z : Fin d → ℤ} : z ∈ canS Λ i ↔ pp Λ i z ∈ canS Λ i := by
  rw [← h.shift_iff (z := pp Λ i z) (free_sub_pp Λ i z), pp_add_sub]

theorem IsSection.red_pp (z : Fin d → ℤ) :
    redS Λ i z = redS Λ i (pp Λ i z) + (z - pp Λ i z) := by
  rw [← h.red_shift (free_sub_pp Λ i z), pp_add_sub]

end Canonical

noncomputable def pbd (i : ℕ) : ℕ := ∑ j ∈ range i, tau j * cl Λ j

open Classical in
noncomputable def U (i : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun t => if t ∈ Piv Λ i then Icc (0 : ℤ) (pbd Λ i) else {0}).filter
    (· ∈ canS Λ i)

noncomputable def ms (i : ℕ) : ℕ := (U Λ i).card

theorem mem_U {i : ℕ} (h : IsSection Λ i) {u : Fin d → ℤ} :
    u ∈ U Λ i ↔ u ∈ canS Λ i ∧ ∀ t ∉ Piv Λ i, u t = 0 := by
  classical
  simp only [U, mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨hu, hc⟩
    refine ⟨hc, fun t ht => ?_⟩
    have := hu t
    rw [ite_eq_right ht, mem_singleton] at this
    exact this
  · rintro ⟨hc, hz⟩
    refine ⟨fun t => ?_, hc⟩
    by_cases ht : t ∈ Piv Λ i
    · rw [ite_eq_left ht, mem_Icc]
      obtain ⟨j, hj, rfl⟩ := (mem_Piv Λ).1 ht
      obtain ⟨h0, h1⟩ := h.piv u hc j hj
      refine ⟨h0, ?_⟩
      have h2 : u (pv (cv Λ) j) ≤ (tau j * cl Λ j : ℕ) := by
        have : (u (pv (cv Λ) j) : ℚ) ≤ ((tau j * cl Λ j : ℕ) : ℚ) := by push_cast; exact h1
        exact_mod_cast this
      have h3 : tau j * cl Λ j ≤ pbd Λ i :=
        single_le_sum (f := fun j => tau j * cl Λ j) (fun _ _ => Nat.zero_le _) (mem_range.2 hj)
      exact h2.trans (by exact_mod_cast h3)
    · rw [ite_eq_right ht, mem_singleton]
      exact hz t ht

theorem ms_le {i : ℕ} (h : IsSection Λ i) : ms Λ i ≤ ∏ j ∈ range i, (tau j * cl Λ j + 1) := by
  classical
  have hmap : ∀ u ∈ U Λ i, (fun j : Fin i => (u (pv (cv Λ) j)).toNat) ∈
      Fintype.piFinset fun j : Fin i => range (tau j * cl Λ j + 1) := by
    intro u hu
    rw [Fintype.mem_piFinset]
    intro j
    obtain ⟨hc, -⟩ := (mem_U Λ h).1 hu
    obtain ⟨h0, h1⟩ := h.piv u hc j j.2
    rw [mem_range]
    have h2 : u (pv (cv Λ) j) ≤ (tau j * cl Λ j : ℕ) := by
      have : (u (pv (cv Λ) j) : ℚ) ≤ ((tau j * cl Λ j : ℕ) : ℚ) := by push_cast; exact h1
      exact_mod_cast this
    omega
  have hinj : Set.InjOn (fun u : Fin d → ℤ => fun j : Fin i => (u (pv (cv Λ) j)).toNat)
      ↑(U Λ i) := by
    intro u hu u' hu' he
    obtain ⟨hc, hz⟩ := (mem_U Λ h).1 hu
    obtain ⟨hc', hz'⟩ := (mem_U Λ h).1 hu'
    funext t
    by_cases ht : t ∈ Piv Λ i
    · obtain ⟨j, hj, rfl⟩ := (mem_Piv Λ).1 ht
      have e := congrFun he ⟨j, hj⟩
      have a := (h.piv u hc j hj).1
      have a' := (h.piv u' hc' j hj).1
      simp only at e
      omega
    · rw [hz t ht, hz' t ht]
  calc ms Λ i ≤ (Fintype.piFinset fun j : Fin i => range (tau j * cl Λ j + 1)).card :=
        card_le_card_of_injOn _ hmap hinj
    _ = ∏ j ∈ range i, (tau j * cl Λ j + 1) := by
        rw [Fintype.card_piFinset]
        simp only [card_range]
        exact Fin.prod_univ_eq_prod_range (fun j => tau j * cl Λ j + 1) i

noncomputable def emb (i : ℕ) (y : Fin i → ℕ) : Fin d → ℤ :=
  ∑ j : Fin i, (y j : ℤ) • (Pi.single (pv (cv Λ) j) 1 : Fin d → ℤ)

theorem emb_piv {i : ℕ} (hg : HasPivots (cv Λ) i) (y : Fin i → ℕ) (j : Fin i) :
    emb Λ i y (pv (cv Λ) j) = y j := by
  unfold emb
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    have hne : pv (cv Λ) j' ≠ pv (cv Λ) j := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj') with hlt | hgt
      · exact pv_ne (cv Λ) (hg.mono _ (by omega : (j : ℕ) + 1 ≤ i)) hlt
      · exact (pv_ne (cv Λ) (hg.mono _ (by omega : (j' : ℕ) + 1 ≤ i)) hgt).symm
    simp [hne.symm]
  · intro hj
    exact absurd (mem_univ j) hj

theorem emb_off {i : ℕ} (y : Fin i → ℕ) {t : Fin d} (ht : t ∉ Piv Λ i) : emb Λ i y t = 0 := by
  unfold emb
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hne : t ≠ pv (cv Λ) j := fun e => ht (e ▸ pv_mem_Piv Λ j.2)
  simp [hne]

theorem eq_zero_of_small {i : ℕ} (hout : ∀ m < i, Out Λ (Wc Λ m)) {δ : Fin d → ℤ}
    (hδ : δ ∈ Hs Λ i) (N : ℕ → ℕ) (hN : ∀ j < i, 2 ^ d * (N j - 1) < cl Λ j)
    (hNmono : ∀ j k, j ≤ k → k < i → N j ≤ N k)
    (hsmall : ∀ j < i, |(δ (pv (cv Λ) j) : ℚ)| ≤ N j - 1) (hNpos : ∀ j < i, 1 ≤ N j) :
    δ = 0 := by
  classical
  have hg : HasPivots (cv Λ) i := hasPivots_cv Λ hout
  have hW : toQ δ ∈ Wsp (cv Λ) i := by
    rw [Wsp_cv]
    exact hδ.2
  by_cases hS : ∃ j < i, lam (cv Λ) j (toQ δ) ≠ 0
  · exfalso
    have hex : ∃ k0, k0 < i ∧ lam (cv Λ) k0 (toQ δ) ≠ 0 ∧
        ∀ j, k0 < j → j < i → lam (cv Λ) j (toQ δ) = 0 := by
      obtain ⟨j0, hj0, hne⟩ := hS
      let S := (range i).filter fun j => lam (cv Λ) j (toQ δ) ≠ 0
      have hSn : S.Nonempty := ⟨j0, mem_filter.2 ⟨mem_range.2 hj0, hne⟩⟩
      refine ⟨S.max' hSn, ?_, ?_, fun j hj hji => ?_⟩
      · exact mem_range.1 (mem_filter.1 (S.max'_mem hSn)).1
      · exact (mem_filter.1 (S.max'_mem hSn)).2
      · by_contra hj'
        have := S.le_max' j (mem_filter.2 ⟨mem_range.2 hji, hj'⟩)
        omega
    obtain ⟨k0, hk0, hne0, hzero⟩ := hex
    have hW1 : toQ δ ∈ Wsp (cv Λ) (k0 + 1) := by
      have e := sub_El (cv Λ) i (toQ δ)
      rw [El_eq_zero_of_mem (cv Λ) hg hW, sub_zero] at e
      rw [e]
      refine Submodule.sum_mem _ fun j hj => ?_
      by_cases hjk : j ≤ k0
      · exact Submodule.smul_mem _ _ (Wsp_mono (cv Λ) (by omega) (gv_mem (cv Λ) j))
      · rw [hzero j (by omega) (mem_range.1 hj), zero_smul]
        exact Submodule.zero_mem _
    have hnot : toQ δ ∉ Wc Λ k0 := by
      intro hmem
      apply hne0
      exact lam_eq_zero_of_mem (cv Λ) (hg.mono _ hk0.le) (by rw [Wsp_cv]; exact hmem)
    have hlow := cl_le_of_notMem (hout k0 hk0) hδ.1 hnot
    have hB : (0 : ℚ) ≤ (N k0 : ℚ) - 1 := by
      have := hNpos k0 hk0
      have : (1 : ℚ) ≤ N k0 := by exact_mod_cast this
      linarith
    have hup := abs_le_of_mem_Wsp (cv Λ) (hg.mono _ (by omega : k0 + 1 ≤ i)) hW1 hB
      (fun j hj => (hsmall j (by omega)).trans (by
        have := hNmono j k0 (by omega) hk0
        have : (N j : ℚ) ≤ N k0 := by exact_mod_cast this
        linarith))
    obtain ⟨t0, -, ht0⟩ := Finset.exists_mem_eq_sup univ univ_nonempty (fun t => (δ t).natAbs)
    have hnrm : nrm δ = (δ t0).natAbs := ht0
    have h1 : (cl Λ k0 : ℚ) ≤ |(δ t0 : ℚ)| := by
      rw [← natAbs_cast]
      exact_mod_cast hlow.trans hnrm.le
    have h2 := hup t0
    rw [toQ_apply] at h2
    have h3 : ((2 : ℚ) ^ (k0 + 1) - 1) * ((N k0 : ℚ) - 1) < cl Λ k0 := by
      have hk0d : k0 + 1 ≤ d := by have := lt_d_of_out Λ (hout k0 hk0); omega
      have h4 : (2 : ℚ) ^ (k0 + 1) ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hk0d
      have h5 : ((2 ^ d * (N k0 - 1) : ℕ) : ℚ) < cl Λ k0 := by exact_mod_cast hN k0 hk0
      have h6 : ((N k0 - 1 : ℕ) : ℚ) = (N k0 : ℚ) - 1 := by
        have := hNpos k0 hk0
        push_cast [Nat.cast_sub this]
        ring
      push_cast at h5
      rw [h6] at h5
      have h7 : ((2 : ℚ) ^ (k0 + 1) - 1) * ((N k0 : ℚ) - 1) ≤ 2 ^ d * ((N k0 : ℚ) - 1) :=
        mul_le_mul_of_nonneg_right (by linarith) hB
      linarith
    linarith
  · push Not at hS
    have e := sub_El (cv Λ) i (toQ δ)
    rw [El_eq_zero_of_mem (cv Λ) hg hW, sub_zero] at e
    have h0 : toQ δ = 0 := by
      rw [e]
      exact Finset.sum_eq_zero fun j hj => by rw [hS j (mem_range.1 hj), zero_smul]
    exact toQ_injective (by rw [h0, map_zero])

theorem prod_le_ms {i : ℕ} (hout : ∀ m < i, Out Λ (Wc Λ m)) :
    ∏ j ∈ range i, (1 + (cl Λ j - 1) / 2 ^ d) ≤ ms Λ i := by
  classical
  have h := secOK Λ i hout
  have hg : HasPivots (cv Λ) i := hasPivots_cv Λ hout
  set N : ℕ → ℕ := fun j => 1 + (cl Λ j - 1) / 2 ^ d with hNdef
  have hcl1 : ∀ j < i, 1 ≤ cl Λ j := fun j hj => one_le_cl Λ (hout j hj)
  have hN : ∀ j < i, 2 ^ d * (N j - 1) < cl Λ j := by
    intro j hj
    have h1 := hcl1 j hj
    have h2 : 2 ^ d * ((cl Λ j - 1) / 2 ^ d) ≤ cl Λ j - 1 := Nat.mul_div_le _ _
    simp only [hNdef]
    rw [Nat.add_sub_cancel_left]
    omega
  have hNmono : ∀ j k, j ≤ k → k < i → N j ≤ N k := by
    intro j k hjk hk
    have := cl_mono Λ hjk (hout k hk)
    simp only [hNdef]
    have : (cl Λ j - 1) / 2 ^ d ≤ (cl Λ k - 1) / 2 ^ d := Nat.div_le_div_right (by omega)
    omega
  set f : (Fin i → ℕ) → Fin d → ℤ := fun y => pp Λ i (redS Λ i (emb Λ i y)) with hf
  have hmap : ∀ y ∈ Fintype.piFinset fun j : Fin i => range (N j), f y ∈ U Λ i := by
    intro y _
    refine (mem_U Λ h).2 ⟨?_, fun t ht => by simp [hf, pp, ht]⟩
    rw [← h.mem_iff_pp]
    exact h.red_mem _
  have hinj : Set.InjOn f ↑(Fintype.piFinset fun j : Fin i => range (N j)) := by
    intro y hy y' hy' he
    have hy1 := Fintype.mem_piFinset.1 (mem_coe.1 hy)
    have hy2 := Fintype.mem_piFinset.1 (mem_coe.1 hy')
    set δ := (emb Λ i y - redS Λ i (emb Λ i y)) - (emb Λ i y' - redS Λ i (emb Λ i y')) with hδ
    have hδH : δ ∈ Hs Λ i := by
      have a := (Hs Λ i).neg_mem (h.red_sub (emb Λ i y))
      have b := (Hs Λ i).neg_mem (h.red_sub (emb Λ i y'))
      rw [neg_sub] at a b
      exact (Hs Λ i).sub_mem a b
    have hδp : ∀ j : Fin i, δ (pv (cv Λ) j) = (y j : ℤ) - y' j := by
      intro j
      have e := congrFun he (pv (cv Λ) j)
      simp only [hf, pp_apply_piv Λ j.2] at e
      rw [hδ, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, emb_piv Λ hg, emb_piv Λ hg, e]
      ring
    have hδ0 := eq_zero_of_small Λ hout hδH N hN hNmono (fun j hj => by
      rw [hδp ⟨j, hj⟩]
      have a := mem_range.1 (hy1 ⟨j, hj⟩)
      have b := mem_range.1 (hy2 ⟨j, hj⟩)
      rw [abs_le]
      push_cast
      constructor
      · have : ((y' ⟨j, hj⟩ : ℕ) : ℚ) ≤ (N j : ℚ) - 1 := by
          have : y' ⟨j, hj⟩ + 1 ≤ N j := b
          have : ((y' ⟨j, hj⟩ + 1 : ℕ) : ℚ) ≤ N j := by exact_mod_cast this
          push_cast at this
          linarith
        have : (0 : ℚ) ≤ y ⟨j, hj⟩ := Nat.cast_nonneg _
        linarith
      · have : ((y ⟨j, hj⟩ : ℕ) : ℚ) ≤ (N j : ℚ) - 1 := by
          have : y ⟨j, hj⟩ + 1 ≤ N j := a
          have : ((y ⟨j, hj⟩ + 1 : ℕ) : ℚ) ≤ N j := by exact_mod_cast this
          push_cast at this
          linarith
        have : (0 : ℚ) ≤ y' ⟨j, hj⟩ := Nat.cast_nonneg _
        linarith) (fun j _ => by simp only [hNdef]; exact Nat.le_add_right 1 _)
    funext j
    have := hδp j
    rw [hδ0, Pi.zero_apply] at this
    omega
  calc ∏ j ∈ range i, (1 + (cl Λ j - 1) / 2 ^ d)
      = (Fintype.piFinset fun j : Fin i => range (N j)).card := by
        rw [Fintype.card_piFinset]
        simp only [card_range, hNdef]
        exact (Fin.prod_univ_eq_prod_range (fun j => 1 + (cl Λ j - 1) / 2 ^ d) i).symm
    _ ≤ ms Λ i := card_le_card_of_injOn f hmap hinj

end B0180
