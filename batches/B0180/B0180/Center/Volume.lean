module

public import B0180.Center.Close
import Mathlib.Tactic.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

open B0041 B0041.Statements

namespace B0180

open Finset

def vBar (d : ℕ) : ℕ := (2 * tau d) ^ d * (6 * d) ^ d * (2 * betaB d + 6 * d) ^ d

variable {d : ℕ} [NeZero d]

theorem ms_le_prod (Λ : AddSubgroup (Fin d → ℤ)) {b : ℕ} (hout : ∀ m < b, Out Λ (Wc Λ m)) :
    (ms Λ b : ℚ) ≤ (2 * tau d) ^ b * ∏ j ∈ range b, (cl Λ j : ℚ) := by
  have hb := le_d_of_out Λ hout
  have h1 := ms_le Λ (secOK Λ b hout)
  have h2 : (ms Λ b : ℚ) ≤ ∏ j ∈ range b, ((tau j * cl Λ j + 1 : ℕ) : ℚ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast h1
  refine h2.trans ?_
  rw [← card_range b, ← prod_const, card_range, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun j _ => by positivity) fun j hj => ?_
  have hj' := mem_range.1 hj
  have a1 : (tau j : ℚ) ≤ tau d := by exact_mod_cast tau_mono (by omega)
  have a2 : (1 : ℚ) ≤ cl Λ j := by exact_mod_cast one_le_cl Λ (hout j hj')
  have a3 : (1 : ℚ) ≤ tau d := by exact_mod_cast one_le_tau d
  push_cast
  nlinarith

variable {X : Type*} {s : Fin d → Equiv.Perm X}

theorem ms_mul_le_ball [DecidableEq X] {x : X} {r : ℕ} (hx : DefectFree s x (aB d * r))
    (hr : 1 ≤ r) :
    ms (latC s x r) (levC s x r) * r ^ (d - levC s x r) ≤ vBar d * (ball s x (r / 3)).card := by
  classical
  set Λ := latC s x r with hΛ
  set b := levC s x r with hb
  have hout : ∀ m < b, Out Λ (Wc Λ m) := fun m hm => out_C hm
  have hcl : ∀ j < b, cl Λ j ≤ r := fun j hj => cl_le_C hj
  have hbd : b ≤ d := le_d_of_out Λ hout
  have hd1 : 1 ≤ d := NeZero.pos d
  have hxball : x ∈ ball s x (r / 3) := (mem_ball s).2 (reach_refl s x _)
  have hball1 : (1 : ℚ) ≤ (ball s x (r / 3)).card := by
    exact_mod_cast card_pos.2 ⟨x, hxball⟩
  set P : ℚ := ∏ j ∈ range b, (cl Λ j : ℚ) with hP
  have hPpos : 0 < P := prod_pos fun j hj => by
    have := one_le_cl Λ (hout j (mem_range.1 hj))
    exact_mod_cast this
  have hPr : P ≤ (r : ℚ) ^ b := by
    rw [hP, ← card_range b, ← prod_const, card_range]
    exact prod_le_prod₀ (fun j _ => by positivity) fun j hj => by
      exact_mod_cast hcl j (mem_range.1 hj)
  have hms := ms_le_prod Λ hout
  have hτ : (1 : ℚ) ≤ 2 * tau d := by
    have := one_le_tau d
    have : (1 : ℚ) ≤ tau d := by exact_mod_cast this
    linarith
  have hβ6 : (1 : ℚ) ≤ 2 * betaB d + 6 * d := by
    have : (1 : ℚ) ≤ d := by exact_mod_cast hd1
    have : (0 : ℚ) ≤ betaB d := Nat.cast_nonneg _
    linarith
  have h6d : (1 : ℚ) ≤ 6 * d := by
    have : (1 : ℚ) ≤ d := by exact_mod_cast hd1
    linarith
  have hV : ((vBar d : ℕ) : ℚ) = (2 * tau d) ^ d * (6 * d) ^ d * (2 * betaB d + 6 * d) ^ d := by
    unfold vBar
    push_cast
    ring
  suffices key : (ms Λ b : ℚ) * (r : ℚ) ^ (d - b) ≤
      (2 * tau d) ^ d * (6 * d) ^ d * (2 * betaB d + 6 * d) ^ d * (ball s x (r / 3)).card by
    rw [← hV] at key
    exact_mod_cast key
  have hrq : (1 : ℚ) ≤ r := by exact_mod_cast hr
  by_cases hρ : r / (3 * d) = 0
  · have hr3 : r < 3 * d := by
      by_contra h'
      push Not at h'
      have := Nat.div_pos h' (by omega)
      omega
    have hr3' : (r : ℚ) ≤ 3 * d := by exact_mod_cast hr3.le
    calc (ms Λ b : ℚ) * (r : ℚ) ^ (d - b) ≤ (2 * tau d) ^ b * P * (r : ℚ) ^ (d - b) :=
          mul_le_mul_of_nonneg_right hms (by positivity)
      _ ≤ (2 * tau d) ^ b * (r : ℚ) ^ b * (r : ℚ) ^ (d - b) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPr (by positivity))
            (by positivity)
      _ = (2 * tau d) ^ b * (r : ℚ) ^ d := by
          rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hbd]
      _ ≤ (2 * tau d) ^ d * (6 * d) ^ d := by
          refine mul_le_mul (pow_le_pow_right₀ hτ hbd) ?_ (by positivity) (by positivity)
          exact pow_le_pow_left₀ (by positivity) (by linarith) d
      _ = (2 * tau d) ^ d * (6 * d) ^ d * 1 * 1 := by ring
      _ ≤ (2 * tau d) ^ d * (6 * d) ^ d * (2 * betaB d + 6 * d) ^ d *
            (ball s x (r / 3)).card :=
          mul_le_mul (mul_le_mul_of_nonneg_left (one_le_pow₀ hβ6) (by positivity)) hball1
            (by norm_num) (by positivity)
  · set ρ := r / (3 * d) with hρdef
    have hρ1 : 1 ≤ ρ := Nat.pos_of_ne_zero hρ
    have hρq : (1 : ℚ) ≤ ρ := by exact_mod_cast hρ1
    have h3d : 3 * d * ρ ≤ r := Nat.mul_div_le r (3 * d)
    have hr6 : r ≤ 6 * d * ρ := by
      have := Nat.lt_mul_div_succ r (show 0 < 3 * d by omega)
      nlinarith
    have hr6q : (r : ℚ) ≤ 6 * d * ρ := by exact_mod_cast hr6
    have hdρ : d * ρ ≤ r / 3 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      nlinarith
    have hmaps : (box ρ).image (orbitMap s x) ⊆ ball s x (r / 3) := by
      intro p hp
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hp
      rw [mem_ball]
      refine (reach_orbitMap s x v).mono s ((l1_le_mul_nrm v).trans ?_)
      exact (Nat.mul_le_mul_left _ (mem_box.1 hv)).trans hdρ
    have hfib : ∀ v ∈ box ρ, ∀ v' ∈ box ρ, orbitMap s x v = orbitMap s x v' → v - v' ∈ Hs Λ b := by
      intro v hv v' hv' he
      have hvn := mem_box.1 hv
      have hvn' := mem_box.1 hv'
      have hk : 2 ≤ kRho d := by unfold kRho; have := one_le_c0B d; omega
      have hρr : ρ ≤ r := by nlinarith
      have hl : v - v' ∈ Λ := (orbitMap_eq_iff_mem_lat s (defectFree_C hx)
        (by nlinarith) (by nlinarith)).1 he
      refine ⟨hl, mem_Wc_lev Λ hl ?_⟩
      have := nrm_sub_le v v'
      nlinarith
    have hQ := card_box_le_image_mul (Hs Λ b) ρ (orbitMap s x) hfib
    have hQ' : ((2 * ρ + 1 : ℕ) : ℚ) ^ d ≤ (hbox Λ b (2 * ρ)).card * (ball s x (r / 3)).card := by
      rw [card_box] at hQ
      have := hQ.trans (Nat.mul_le_mul_left _ (card_le_card hmaps))
      exact_mod_cast this
    have hH := card_hbox_le_beta Λ hout hbd (2 * ρ)
    have hHP : ((hbox Λ b (2 * ρ)).card : ℚ) * P ≤ ((2 * betaB d + 6 * d) * ρ) ^ b := by
      have e : (∏ j ∈ range b, ((betaB d : ℚ) * ((2 * ρ : ℕ) : ℚ) / cl Λ j + 1)) * P =
          ∏ j ∈ range b, ((betaB d : ℚ) * ((2 * ρ : ℕ) : ℚ) + cl Λ j) := by
        rw [hP, ← prod_mul_distrib]
        refine prod_congr rfl fun j hj => ?_
        have : (cl Λ j : ℚ) ≠ 0 := by
          have := one_le_cl Λ (hout j (mem_range.1 hj))
          positivity
        field_simp
      calc ((hbox Λ b (2 * ρ)).card : ℚ) * P
          ≤ (∏ j ∈ range b, ((betaB d : ℚ) * ((2 * ρ : ℕ) : ℚ) / cl Λ j + 1)) * P :=
            mul_le_mul_of_nonneg_right hH hPpos.le
        _ = ∏ j ∈ range b, ((betaB d : ℚ) * ((2 * ρ : ℕ) : ℚ) + cl Λ j) := e
        _ ≤ ∏ _j ∈ range b, ((2 * betaB d + 6 * d) * (ρ : ℚ)) :=
            prod_le_prod₀ (fun j _ => by positivity) fun j hj => by
              have a1 : (cl Λ j : ℚ) ≤ 6 * d * ρ := by
                have := hcl j (mem_range.1 hj)
                have : (cl Λ j : ℚ) ≤ r := by exact_mod_cast this
                linarith
              push_cast
              linarith
        _ = ((2 * betaB d + 6 * d) * ρ) ^ b := by rw [prod_const, card_range]
    have hρd : (ρ : ℚ) ^ d * P ≤ ((2 * betaB d + 6 * d) * ρ) ^ b * (ball s x (r / 3)).card := by
      have a1 : (ρ : ℚ) ^ d ≤ ((2 * ρ + 1 : ℕ) : ℚ) ^ d := by
        refine pow_le_pow_left₀ (by positivity) ?_ d
        push_cast
        linarith
      calc (ρ : ℚ) ^ d * P ≤ ((2 * ρ + 1 : ℕ) : ℚ) ^ d * P :=
            mul_le_mul_of_nonneg_right a1 hPpos.le
        _ ≤ ((hbox Λ b (2 * ρ)).card * (ball s x (r / 3)).card) * P :=
            mul_le_mul_of_nonneg_right hQ' hPpos.le
        _ = ((hbox Λ b (2 * ρ)).card * P) * (ball s x (r / 3)).card := by ring
        _ ≤ ((2 * betaB d + 6 * d) * ρ) ^ b * (ball s x (r / 3)).card :=
            mul_le_mul_of_nonneg_right hHP (by positivity)
    have hρb : (0 : ℚ) < (ρ : ℚ) ^ b := by positivity
    have hcancel : (ρ : ℚ) ^ (d - b) * P ≤ (2 * betaB d + 6 * d) ^ b * (ball s x (r / 3)).card := by
      have e1 : (ρ : ℚ) ^ d = (ρ : ℚ) ^ b * (ρ : ℚ) ^ (d - b) := by
        rw [← pow_add, Nat.add_sub_cancel' hbd]
      have e2 : ((2 * betaB d + 6 * d) * (ρ : ℚ)) ^ b =
          (2 * betaB d + 6 * d) ^ b * (ρ : ℚ) ^ b := by
        rw [mul_pow]
      rw [e1, e2] at hρd
      have : (ρ : ℚ) ^ b * ((ρ : ℚ) ^ (d - b) * P) ≤
          (ρ : ℚ) ^ b * ((2 * betaB d + 6 * d) ^ b * (ball s x (r / 3)).card) := by
        linarith
      exact le_of_mul_le_mul_left this hρb
    calc (ms Λ b : ℚ) * (r : ℚ) ^ (d - b) ≤ (2 * tau d) ^ b * P * (6 * d * ρ) ^ (d - b) :=
          mul_le_mul hms (pow_le_pow_left₀ (by positivity) hr6q _) (by positivity)
            (mul_nonneg (by positivity) hPpos.le)
      _ = (2 * tau d) ^ b * (6 * d) ^ (d - b) * ((ρ : ℚ) ^ (d - b) * P) := by
          rw [mul_pow]
          ring
      _ ≤ (2 * tau d) ^ b * (6 * d) ^ (d - b) *
            ((2 * betaB d + 6 * d) ^ b * (ball s x (r / 3)).card) :=
          mul_le_mul_of_nonneg_left hcancel (by positivity)
      _ ≤ (2 * tau d) ^ d * (6 * d) ^ d *
            ((2 * betaB d + 6 * d) ^ d * (ball s x (r / 3)).card) :=
          mul_le_mul (mul_le_mul (pow_le_pow_right₀ hτ hbd)
            (pow_le_pow_right₀ h6d (Nat.sub_le d b)) (by positivity) (by positivity))
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hβ6 hbd) (by positivity))
            (by positivity) (by positivity)
      _ = (2 * tau d) ^ d * (6 * d) ^ d * (2 * betaB d + 6 * d) ^ d *
            (ball s x (r / 3)).card := by
          ring

end B0180
