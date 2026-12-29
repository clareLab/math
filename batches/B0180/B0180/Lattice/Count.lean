module

public import B0180.Lattice.Heights
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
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

def gammaB (d : ℕ) : ℕ := 1 + 2 ^ (2 * d + 1) * 2 ^ (d * d + 1)

def betaB (d : ℕ) : ℕ := 2 ^ d * 2 ^ (d * d + 1) * gammaB d ^ d

variable {d : ℕ} [NeZero d] (Λ : AddSubgroup (Fin d → ℤ))

open Classical in
noncomputable def hbox (i R : ℕ) : Finset (Fin d → ℤ) := (box R).filter (· ∈ Hs Λ i)

omit [NeZero d] in
theorem card_hbox_zero (R : ℕ) : (hbox Λ 0 R).card = 1 := by
  classical
  rw [card_eq_one]
  refine ⟨0, ?_⟩
  ext h
  simp only [hbox, mem_filter, mem_box, mem_singleton]
  constructor
  · rintro ⟨-, hh⟩
    have h0 : toQ h = 0 := by
      have := ((mem_Hs Λ).1 hh).2
      rwa [Wc_zero, Submodule.mem_bot] at this
    exact toQ_injective (by rw [h0, map_zero])
  · rintro rfl
    exact ⟨by simp, (Hs Λ 0).zero_mem⟩

theorem card_hbox_succ_le {i : ℕ} (ho : Out Λ (Wc Λ i)) (R : ℕ) :
    ((hbox Λ (i + 1) R).card : ℚ) ≤
      (2 ^ (i + 1) * 2 ^ (d * d + 1) * R / cl Λ i + 1) * (hbox Λ i (gammaB d * R)).card := by
  classical
  have hg := hasPivots_succ ho
  have hpos := ht_pos ho
  have hα := cl_le_alpha_ht ho
  have hcl := one_le_cl Λ ho
  have hclq : (1 : ℚ) ≤ cl Λ i := by exact_mod_cast hcl
  have hid := lt_d_of_out Λ ho
  obtain ⟨hhH, hhv, hhn⟩ := hv_spec ho
  set kf : (Fin d → ℤ) → ℤ := fun h => ⌊lam (cv Λ) i (toQ h) / ht Λ i⌋ with hkf
  have hk : ∀ h ∈ Hs Λ (i + 1), lam (cv Λ) i (toQ h) = kf h * ht Λ i := by
    intro h hh
    obtain ⟨k, hk⟩ := (ht_spec ho).2.1 h hh
    have : kf h = k := by
      simp only [hkf, hk, mul_div_assoc, div_self hpos.ne', mul_one, Int.floor_intCast]
    rw [this, hk]
  set K : ℕ := ⌊(2 : ℚ) ^ i * R / ht Λ i⌋.toNat with hK
  have hR0 : (0 : ℚ) ≤ R := Nat.cast_nonneg _
  have hKq : (K : ℚ) ≤ 2 ^ i * R / ht Λ i := by
    have h0 : (0 : ℚ) ≤ 2 ^ i * R / ht Λ i := div_nonneg (by positivity) hpos.le
    have := Int.floor_le ((2 : ℚ) ^ i * R / ht Λ i)
    have e : ((K : ℤ) : ℚ) = (⌊(2 : ℚ) ^ i * R / ht Λ i⌋ : ℚ) := by
      rw [hK, Int.toNat_of_nonneg (Int.floor_nonneg.2 h0)]
    push_cast at e
    linarith
  have hKl : (K : ℚ) * cl Λ i ≤ 2 ^ i * 2 ^ (d * d + 1) * R := by
    have h1 : (K : ℚ) * ht Λ i ≤ 2 ^ i * R := by
      have := mul_le_mul_of_nonneg_right hKq hpos.le
      rwa [div_mul_cancel₀ _ hpos.ne'] at this
    have h2 : (K : ℚ) * cl Λ i ≤ K * (2 ^ (d * d + 1) * ht Λ i) :=
      mul_le_mul_of_nonneg_left hα (Nat.cast_nonneg _)
    have h3 : (0 : ℚ) ≤ 2 ^ (d * d + 1) := by positivity
    nlinarith
  have hmap : ∀ h ∈ hbox Λ (i + 1) R,
      (kf h, h - kf h • hv Λ i) ∈ (Icc (-(K : ℤ)) K) ×ˢ hbox Λ i (gammaB d * R) := by
    intro h hh
    obtain ⟨hb, hH⟩ := mem_filter.1 hh
    have hnr : nrm h ≤ R := mem_box.1 hb
    have hlam : |lam (cv Λ) i (toQ h)| ≤ 2 ^ i * R :=
      abs_lam_le (cv Λ) i (hg.mono _ (Nat.le_succ i)) (toQ h) R (fun k _ => by
        rw [toQ_apply]
        exact (abs_le_nrm h _).trans (by exact_mod_cast hnr))
    rw [hk h hH, abs_mul, abs_of_pos hpos] at hlam
    have hkK : |(kf h : ℚ)| ≤ K := by
      have h1 : |(kf h : ℚ)| ≤ 2 ^ i * R / ht Λ i := by
        rw [le_div_iff₀ hpos]
        exact hlam
      have h2 : |kf h| ≤ ⌊(2 : ℚ) ^ i * R / ht Λ i⌋ := by
        rw [Int.le_floor]
        push_cast
        exact h1
      have h3 : 0 ≤ ⌊(2 : ℚ) ^ i * R / ht Λ i⌋ := (abs_nonneg _).trans h2
      have h4 : |kf h| ≤ (K : ℤ) := by rw [hK, Int.toNat_of_nonneg h3]; exact h2
      have : ((|kf h| : ℤ) : ℚ) ≤ K := by exact_mod_cast h4
      rwa [Int.cast_abs] at this
    refine mem_product.2 ⟨mem_Icc.2 ⟨?_, ?_⟩, mem_filter.2 ⟨mem_box.2 ?_, ?_⟩⟩
    · have := (abs_le.1 hkK).1
      exact_mod_cast this
    · have := (abs_le.1 hkK).2
      exact_mod_cast this
    · rw [nrm_le_iff]
      intro t
      apply natAbs_le_of_abs_le
      have h1 := abs_le_nrm h t
      have h2 := abs_le_nrm (hv Λ i) t
      have h3 : (nrm (hv Λ i) : ℚ) ≤ 2 ^ (i + 1) * cl Λ i := by exact_mod_cast hhn
      have e : (((h - kf h • hv Λ i) t : ℤ) : ℚ) = h t - kf h * hv Λ i t := by
        simp
      rw [e]
      calc |(h t : ℚ) - kf h * hv Λ i t| ≤ |(h t : ℚ)| + |(kf h : ℚ)| * |(hv Λ i t : ℚ)| := by
            rw [← abs_mul]
            exact abs_sub_le_add _ _
        _ ≤ R + K * (2 ^ (i + 1) * cl Λ i) := by
            refine add_le_add (h1.trans (by exact_mod_cast hnr)) ?_
            exact mul_le_mul hkK (h2.trans h3) (abs_nonneg _) (Nat.cast_nonneg _)
        _ ≤ ((gammaB d * R : ℕ) : ℚ) := by
            have hγ : (2 : ℚ) ^ (i + 1) * 2 ^ i ≤ 2 ^ (2 * d + 1) := by
              rw [← pow_add]
              exact pow_le_pow_right₀ (by norm_num) (by omega)
            unfold gammaB
            push_cast
            have : (K : ℚ) * (2 ^ (i + 1) * cl Λ i) ≤ 2 ^ (2 * d + 1) * 2 ^ (d * d + 1) * R := by
              have := mul_le_mul_of_nonneg_left hKl (show (0 : ℚ) ≤ 2 ^ (i + 1) by positivity)
              have h5 : (0 : ℚ) ≤ 2 ^ (d * d + 1) * R := by positivity
              nlinarith
            nlinarith
    · obtain ⟨k, hk'⟩ := exists_sub_hv_mem ho hH
      have hkk : k = kf h := by
        have hl := lam_eq_zero_of_mem (cv Λ) (hg.mono _ (Nat.le_succ i))
          (z := toQ (h - k • hv Λ i)) (by rw [Wsp_cv]; exact hk'.2)
        rw [map_sub, map_sub, toQ_zsmul, map_smul, hhv, hk h hH, smul_eq_mul] at hl
        have : ((kf h - k : ℤ) : ℚ) * ht Λ i = 0 := by push_cast; linarith
        rcases mul_eq_zero.1 this with h1 | h1
        · have : kf h - k = 0 := by exact_mod_cast h1
          omega
        · exact absurd h1 hpos.ne'
      rw [← hkk]
      exact hk'
  have hinj : Set.InjOn (fun h => (kf h, h - kf h • hv Λ i)) ↑(hbox Λ (i + 1) R) := by
    intro h _ h' _ he
    simp only [Prod.mk.injEq] at he
    obtain ⟨e1, e2⟩ := he
    rw [e1] at e2
    exact sub_left_injective e2
  have hcard := card_le_card_of_injOn _ hmap hinj
  rw [card_product, Int.card_Icc] at hcard
  have hc : ((hbox Λ (i + 1) R).card : ℚ) ≤
      ((K : ℚ) + K + 1) * (hbox Λ i (gammaB d * R)).card := by
    have : ((((K : ℤ) + 1 - -(K : ℤ)).toNat * (hbox Λ i (gammaB d * R)).card : ℕ) : ℚ) =
        ((K : ℚ) + K + 1) * (hbox Λ i (gammaB d * R)).card := by
      have e : ((K : ℤ) + 1 - -(K : ℤ)).toNat = 2 * K + 1 := by omega
      rw [e]
      push_cast
      ring
    rw [← this]
    exact_mod_cast hcard
  refine hc.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have h1 : ((K : ℚ) + K) * cl Λ i ≤ 2 ^ (i + 1) * 2 ^ (d * d + 1) * R := by
    rw [pow_succ]
    nlinarith
  have h2 : (K : ℚ) + K ≤ 2 ^ (i + 1) * 2 ^ (d * d + 1) * R / cl Λ i := by
    rw [le_div_iff₀ (by linarith)]
    exact h1
  linarith

theorem card_hbox_le : ∀ i, (∀ m < i, Out Λ (Wc Λ m)) → ∀ R : ℕ,
    ((hbox Λ i R).card : ℚ) ≤
      ∏ j ∈ range i, (((2 ^ d * 2 ^ (d * d + 1) * gammaB d ^ i : ℕ) : ℚ) * R / cl Λ j + 1)
  | 0, _, R => by rw [card_hbox_zero]; simp
  | i + 1, hout, R => by
    have ho := hout i (Nat.lt_succ_self i)
    have hid := lt_d_of_out Λ ho
    have ih := card_hbox_le i (fun m hm => hout m (by omega)) (gammaB d * R)
    have hstep := card_hbox_succ_le Λ ho R
    have e : ((2 ^ d * 2 ^ (d * d + 1) * gammaB d ^ i : ℕ) : ℚ) * ((gammaB d * R : ℕ) : ℚ) =
        ((2 ^ d * 2 ^ (d * d + 1) * gammaB d ^ (i + 1) : ℕ) : ℚ) * R := by
      push_cast
      ring
    simp only [e] at ih
    have hγ : (1 : ℚ) ≤ gammaB d := by
      unfold gammaB
      push_cast
      have : (0 : ℚ) ≤ 2 ^ (2 * d + 1) * 2 ^ (d * d + 1) := by positivity
      linarith
    have hcl : (0 : ℚ) < cl Λ i := by exact_mod_cast one_le_cl Λ ho
    have hfac : (2 : ℚ) ^ (i + 1) * 2 ^ (d * d + 1) * R / cl Λ i + 1 ≤
        ((2 ^ d * 2 ^ (d * d + 1) * gammaB d ^ (i + 1) : ℕ) : ℚ) * R / cl Λ i + 1 := by
      have h1 : (2 : ℚ) ^ (i + 1) ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hid
      have h2 : (1 : ℚ) ≤ (gammaB d : ℚ) ^ (i + 1) := one_le_pow₀ hγ
      have h3 : (2 : ℚ) ^ (i + 1) * 2 ^ (d * d + 1) * R ≤
          ((2 ^ d * 2 ^ (d * d + 1) * gammaB d ^ (i + 1) : ℕ) : ℚ) * R := by
        push_cast
        have hR : (0 : ℚ) ≤ R := Nat.cast_nonneg _
        have h4 : (0 : ℚ) ≤ 2 ^ (d * d + 1) := by positivity
        have h5 : (2 : ℚ) ^ (i + 1) * 2 ^ (d * d + 1) ≤
            2 ^ d * 2 ^ (d * d + 1) * gammaB d ^ (i + 1) := by
          calc (2 : ℚ) ^ (i + 1) * 2 ^ (d * d + 1) ≤ 2 ^ d * 2 ^ (d * d + 1) :=
                mul_le_mul_of_nonneg_right h1 h4
            _ = 2 ^ d * 2 ^ (d * d + 1) * 1 := (mul_one _).symm
            _ ≤ 2 ^ d * 2 ^ (d * d + 1) * gammaB d ^ (i + 1) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
        exact mul_le_mul_of_nonneg_right h5 hR
      have := div_le_div_of_nonneg_right h3 hcl.le
      linarith
    have hprod : (0 : ℚ) ≤ ∏ j ∈ range i,
        (((2 ^ d * 2 ^ (d * d + 1) * gammaB d ^ (i + 1) : ℕ) : ℚ) * R / cl Λ j + 1) :=
      Finset.prod_nonneg fun j _ => by positivity
    rw [prod_range_succ]
    calc ((hbox Λ (i + 1) R).card : ℚ)
        ≤ ((2 : ℚ) ^ (i + 1) * 2 ^ (d * d + 1) * R / cl Λ i + 1) *
            (hbox Λ i (gammaB d * R)).card := hstep
      _ ≤ ((2 : ℚ) ^ (i + 1) * 2 ^ (d * d + 1) * R / cl Λ i + 1) * ∏ j ∈ range i,
            (((2 ^ d * 2 ^ (d * d + 1) * gammaB d ^ (i + 1) : ℕ) : ℚ) * R / cl Λ j + 1) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ _ := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hfac hprod

theorem card_hbox_le_beta {i : ℕ} (hout : ∀ m < i, Out Λ (Wc Λ m)) (hid : i ≤ d) (R : ℕ) :
    ((hbox Λ i R).card : ℚ) ≤ ∏ j ∈ range i, ((betaB d : ℚ) * R / cl Λ j + 1) := by
  refine (card_hbox_le Λ i hout R).trans (Finset.prod_le_prod₀ (fun j _ => by positivity)
    fun j hj => ?_)
  have hγ : 1 ≤ gammaB d := by unfold gammaB; omega
  have h1 : 2 ^ d * 2 ^ (d * d + 1) * gammaB d ^ i ≤ betaB d := by
    unfold betaB
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hγ hid)
  have h2 : (((2 ^ d * 2 ^ (d * d + 1) * gammaB d ^ i : ℕ) : ℚ)) ≤ betaB d := by exact_mod_cast h1
  have hR : (0 : ℚ) ≤ R := Nat.cast_nonneg _
  have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hR)
    (Nat.cast_nonneg (cl Λ j))
  linarith

omit [NeZero d] in
open Classical in
theorem exists_rep (r R : ℕ) (hr : 1 ≤ r) : ∃ Rep : Finset (Fin d → ℤ),
    Rep ⊆ (box R).filter (· ∈ Λ) ∧ Rep.card ≤ (2 * R / r + 1) ^ d ∧
      ∀ w ∈ (box R).filter (· ∈ Λ), ∃ w0 ∈ Rep, w - w0 ∈ Hs Λ (lev Λ r) := by
  classical
  set S := (box R).filter (· ∈ Λ) with hS
  set c : (Fin d → ℤ) → Fin d → ℕ := fun v t => ((v t + R) / r).toNat with hc
  have hrz : (0 : ℤ) < r := by exact_mod_cast hr
  have hcS : ∀ v ∈ S, c v ∈ Fintype.piFinset fun _ : Fin d => range (2 * R / r + 1) := by
    intro v hv
    rw [Fintype.mem_piFinset]
    intro t
    have hn := natAbs_le_nrm v t
    have hb := mem_box.1 (mem_filter.1 hv).1
    rw [mem_range]
    have h0 : 0 ≤ v t + R := by omega
    have h1 : (v t + R) / r ≤ ((2 * R : ℕ) : ℤ) / r :=
      Int.ediv_le_ediv hrz (by push_cast; omega)
    have h2 : ((2 * R : ℕ) : ℤ) / r = ((2 * R / r : ℕ) : ℤ) := by push_cast; rfl
    have h3 : 0 ≤ (v t + R) / r := Int.ediv_nonneg h0 hrz.le
    simp only [hc]
    omega
  set I := S.image c
  have hI : I.card ≤ (2 * R / r + 1) ^ d := by
    have := card_le_card (s := I) (t := Fintype.piFinset fun _ : Fin d => range (2 * R / r + 1))
      (fun x hx => by
        obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
        exact hcS v hv)
    rwa [Fintype.card_piFinset, prod_const, card_range, card_univ, Fintype.card_fin] at this
  set sel : (Fin d → ℕ) → Fin d → ℤ := fun idx =>
    if h : ∃ v ∈ S, c v = idx then Classical.choose h else 0 with hsel
  have hsel_spec : ∀ idx ∈ I, sel idx ∈ S ∧ c (sel idx) = idx := by
    intro idx hidx
    obtain ⟨v, hv, hcv⟩ := mem_image.1 hidx
    have h : ∃ v ∈ S, c v = idx := ⟨v, hv, hcv⟩
    simp only [hsel, dite_eq_left h]
    exact Classical.choose_spec h
  refine ⟨I.image sel, fun x hx => ?_, card_image_le.trans hI, fun w hw => ?_⟩
  · obtain ⟨idx, hidx, rfl⟩ := mem_image.1 hx
    exact (hsel_spec idx hidx).1
  · have hcw : c w ∈ I := mem_image_of_mem c hw
    obtain ⟨hmem, hcc⟩ := hsel_spec (c w) hcw
    refine ⟨sel (c w), mem_image_of_mem sel hcw, ?_⟩
    set w0 := sel (c w)
    have hw0 := mem_box.1 (mem_filter.1 hmem).1
    have hwb := mem_box.1 (mem_filter.1 hw).1
    have hdiff : nrm (w - w0) ≤ r := by
      rw [nrm_le_iff]
      intro t
      have e := congrFun hcc t
      simp only [hc] at e
      have a1 := natAbs_le_nrm w t
      have a2 := natAbs_le_nrm w0 t
      have q1 := Int.emod_def (w t + R) r
      have q2 := Int.emod_def (w0 t + R) r
      have r1 := Int.emod_nonneg (w t + R) hrz.ne'
      have r2 := Int.emod_nonneg (w0 t + R) hrz.ne'
      have s1 := Int.emod_lt_of_pos (w t + R) hrz
      have s2 := Int.emod_lt_of_pos (w0 t + R) hrz
      have d1 : 0 ≤ (w t + R) / r := Int.ediv_nonneg (by omega) hrz.le
      have d2 : 0 ≤ (w0 t + R) / r := Int.ediv_nonneg (by omega) hrz.le
      have heq : (w0 t + R) / r = (w t + R) / r := by omega
      rw [heq] at q2
      rw [Pi.sub_apply]
      omega
    exact ⟨(Λ.sub_mem (mem_filter.1 hw).2 (mem_filter.1 hmem).2),
      mem_Wc_lev Λ (Λ.sub_mem (mem_filter.1 hw).2 (mem_filter.1 hmem).2) hdiff⟩

omit [NeZero d] in
open Classical in
theorem card_box_le_image_mul {Y : Type*} [DecidableEq Y] (H : AddSubgroup (Fin d → ℤ)) (ρ : ℕ)
    (f : (Fin d → ℤ) → Y) (hf : ∀ v ∈ box ρ, ∀ v' ∈ box ρ, f v = f v' → v - v' ∈ H) :
    (box ρ : Finset (Fin d → ℤ)).card ≤
      ((box (2 * ρ)).filter (· ∈ H)).card * ((box ρ).image f).card := by
  classical
  refine card_le_mul_card_image _ _ fun a ha => ?_
  obtain ⟨v0, hv0, rfl⟩ := mem_image.1 ha
  refine card_le_card_of_injOn (fun v => v - v0) (fun v hv => ?_) (fun v _ v' _ e => ?_)
  · obtain ⟨hvb, hfv⟩ := mem_filter.1 hv
    refine mem_filter.2 ⟨mem_box.2 ((nrm_sub_le v v0).trans ?_), hf v hvb v0 hv0 hfv⟩
    have := mem_box.1 hvb
    have := mem_box.1 hv0
    omega
  · exact sub_left_injective e

end B0180
