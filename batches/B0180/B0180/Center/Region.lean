module

public import B0180.Center.Neighbor
import Mathlib.Tactic.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

open B0041 B0041.Statements

namespace B0180

open Finset

def yB (d : ℕ) : ℕ := (ystep d)^[d] (3 * c0B d + 6 * c1B d)

def kP (d : ℕ) : ℕ := kX d (yB d)

def nNb (d : ℕ) : ℕ := 2 * (6 * d * c1B d + 1) ^ d

def nTot (d : ℕ) : ℕ := 2 * d * (4 * c0B d + 1) ^ d +
  nNb d * (2 * d * (6 * c0B d + 6 * c1B d + 1) ^ d * ((2 * kP d + 1) * (qB d + 3)) ^ d)

theorem pow_two_le_c0B (d : ℕ) : 2 ^ d ≤ c0B d := by
  unfold c0B
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem twelve_c1B_add_le_aB (d : ℕ) (hd : 1 ≤ d) :
    12 * c1B d + 2 * d * kRho d ≤ orbitRadius d (kRho d) + 10 * c1B d := by
  have hk : 6 * c1B d ≤ kRho d := by unfold kRho; omega
  have h1 : 2 * c1B d ≤ d * kRho d := by
    have : kRho d ≤ d * kRho d := Nat.le_mul_of_pos_left _ hd
    omega
  have h2 : 3 * (d * kRho d) ≤ 4 * d * (2 * d + 1) * kRho d := by
    calc 3 * (d * kRho d) ≤ (4 * (2 * d + 1)) * (d * kRho d) := Nat.mul_le_mul_right _ (by omega)
      _ = 4 * d * (2 * d + 1) * kRho d := by ring
  unfold orbitRadius
  calc 12 * c1B d + 2 * d * kRho d = 10 * c1B d + (2 * c1B d + 2 * (d * kRho d)) := by ring
    _ ≤ 10 * c1B d + 3 * (d * kRho d) := by omega
    _ ≤ 10 * c1B d + 4 * d * (2 * d + 1) * kRho d := by omega
    _ = 4 * d * (2 * d + 1) * kRho d + 10 * c1B d := by ring

variable {d : ℕ} [NeZero d]

theorem nrm_le_of_mem_prism_lev (Λ : AddSubgroup (Fin d → ℤ)) (R : ℕ) {z : Fin d → ℤ}
    (hz : z ∈ prism Λ (lev Λ R) (-hiC d R) (hiC d R)) : nrm z ≤ c0B d * R := by
  have h := secOK_lev Λ R le_rfl
  obtain ⟨hc, hb⟩ := (mem_prism Λ h).1 hz
  rw [nrm_le_iff]
  intro t
  by_cases ht : t ∈ Piv Λ (lev Λ R)
  · obtain ⟨j, hj, rfl⟩ := (mem_Piv _).1 ht
    obtain ⟨h0, h1⟩ := h.piv z hc j hj
    have h2 : (tau j : ℚ) * cl Λ j ≤ ((c0B d * R : ℕ) : ℚ) := by
      have a1 : (tau j : ℚ) ≤ c0B d := by
        have := tau_mono (show j ≤ d by have := lt_d_of_out _ (out_of_lt_lev Λ hj).1; omega)
        exact_mod_cast this.trans (tau_le_c0B d)
      have a2 : (cl Λ j : ℚ) ≤ R := by exact_mod_cast (out_of_lt_lev Λ hj).2
      push_cast
      exact mul_le_mul a1 a2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h3 : (z (pv (cv Λ) j) : ℚ) ≤ ((c0B d * R : ℕ) : ℚ) := h1.trans h2
    have h4 : z (pv (cv Λ) j) ≤ ((c0B d * R : ℕ) : ℤ) := by exact_mod_cast h3
    omega
  · obtain ⟨a, b⟩ := hb t (mem_compl.2 ht)
    simp only [hiC, Pi.neg_apply] at a b
    omega

noncomputable def nbA (Λ : AddSubgroup (Fin d → ℤ)) (b' R : ℕ) (c : Fin d → ℤ)
    (Rep : Finset (Fin d → ℤ)) : Finset (Cut d) :=
  Rep.biUnion fun v => boxA Λ b' R (-c - v)

theorem card_boxA_le (Λ : AddSubgroup (Fin d → ℤ)) (b' R : ℕ) (β : Fin d → ℤ) :
    (boxA Λ b' R β).card ≤ 2 * d := by
  unfold boxA
  refine card_biUnion_le.trans ((sum_le_sum fun q _ => card_le_two).trans ?_)
  rw [sum_const, smul_eq_mul]
  have := card_le_univ (Piv Λ b')ᶜ
  rw [Fintype.card_fin] at this
  omega

variable {X : Type*} {s : Fin d → Equiv.Perm X}

section Center

variable {x : X} {r : ℕ} (hx : DefectFree s x (aB d * r)) (hr : 1 ≤ r)
include hx

omit [NeZero d] in
theorem orbitMap_eq_of_two_nrm {z z' : Fin d → ℤ} (hz : 2 * nrm z ≤ kRho d * r)
    (hz' : 2 * nrm z' ≤ kRho d * r) : orbitMap s x z = orbitMap s x z' ↔ z - z' ∈ latC s x r :=
  orbitMap_eq_iff_mem_lat s (defectFree_C hx) hz hz'

theorem agree_C {y : X} {ry : ℕ} (hry1 : r ≤ ry) (hy : DefectFree s y (aB d * ry))
    {c : Fin d → ℤ} (hyc : y = orbitMap s x c) (hc : l1 c ≤ 3 * c1B d * r) :
    ∀ u, nrm u ≤ kRho d * r → (u ∈ latC s x r ↔ u ∈ latC s y ry) := by
  subst hyc
  intro u hu
  have hd : 1 ≤ d := NeZero.pos d
  refine lat_inter_eq s (Nat.mul_le_mul_left _ hry1) hx ?_ ?_ ?_ hu
  · rw [orbitRadius_mul]
    exact Nat.mul_le_mul_right _ (by unfold aB; omega)
  · calc 2 * (2 * l1 c + d * (kRho d * r)) ≤ 2 * (2 * (3 * c1B d * r) + d * (kRho d * r)) := by
          omega
      _ = (12 * c1B d + 2 * d * kRho d) * r := by ring
      _ ≤ (orbitRadius d (kRho d) + 10 * c1B d) * r :=
          Nat.mul_le_mul_right _ (twelve_c1B_add_le_aB d hd)
  · refine DefectFree.mono s hy ?_
    rw [orbitRadius_mul]
    exact Nat.mul_le_mul_right _ (by unfold aB; omega)

include hr

theorem mem_EC_iff_nb [DecidableEq X] {y : X} {ry : ℕ} (hry1 : r ≤ ry) (hry2 : ry ≤ 2 * r)
    (hy : DefectFree s y (aB d * ry)) {c : Fin d → ℤ} (hyc : y = orbitMap s x c)
    (hc : l1 c ≤ 3 * c1B d * r) {z : Fin d → ℤ} (hz : z ∈ QC s x r) :
    orbitMap s x z ∈ EC s y ry ↔ ∃ v ∈ repOf (latC s x r) ry ((3 * c0B d + 3 * c1B d) * r),
      redS (latC s x r) (lev (latC s x r) ry) (z + (-c - v)) ∈
        prism (latC s x r) (lev (latC s x r) ry) (-hiC d ry) (hiC d ry) := by
  classical
  have hry : 1 ≤ ry := hr.trans hry1
  have hΛ := agree_C hx hry1 hy hyc hc
  have h2d := pow_two_le_c0B d
  have hrR : 2 ^ d * ry ≤ kRho d * r := by
    have h6 := six_c0B_le_kRho d
    calc 2 ^ d * ry ≤ c0B d * (2 * r) := Nat.mul_le_mul h2d hry2
      _ = 2 * c0B d * r := by ring
      _ ≤ kRho d * r := Nat.mul_le_mul_right _ (by omega)
  have hlev : levC s y ry = lev (latC s x r) ry := lev_eq_of_agree hΛ hrR
  have hQy : QC s y ry = prism (latC s x r) (lev (latC s x r) ry) (-hiC d ry) (hiC d ry) := by
    unfold QC
    rw [hlev]
    exact prism_eq_of_agree hΛ hrR le_rfl _ _
  have h' : IsSection (latC s x r) (lev (latC s x r) ry) := secOK_lev _ ry le_rfl
  have hk := six_c0B_le_kRho d
  have hc1 : c0B d ≤ c1B d := Nat.le_mul_of_pos_left _ (NeZero.pos d)
  have hkc : 6 * c1B d + 4 * c0B d ≤ kRho d := by unfold kRho; omega
  have hcn : nrm c ≤ 3 * c1B d * r := (nrm_le_l1 c).trans hc
  have hzn := nrm_le_of_mem_QC hz
  have hcc : ∀ z', z' ∈ prism (latC s x r) (lev (latC s x r) ry) (-hiC d ry) (hiC d ry) →
      orbitMap s y z' = orbitMap s x (c + z') ∧ 2 * nrm (c + z') ≤ kRho d * r := by
    intro z' hz'
    have hz'n := nrm_le_of_mem_prism_lev (latC s x r) ry hz'
    have hz'n2 : nrm z' ≤ 2 * c0B d * r := by
      calc nrm z' ≤ c0B d * ry := hz'n
        _ ≤ c0B d * (2 * r) := Nat.mul_le_mul_left _ hry2
        _ = 2 * c0B d * r := by ring
    refine ⟨?_, ?_⟩
    · rw [hyc]
      refine orbitMap_orbitMap s (defectFree_C_le hx ?_)
      have := l1_le_mul_nrm z'
      have h3 : d * nrm z' ≤ 2 * c1B d * r := by
        unfold c1B
        calc d * nrm z' ≤ d * (2 * c0B d * r) := Nat.mul_le_mul_left _ hz'n2
          _ = 2 * (d * c0B d) * r := by ring
      have h4 : 5 * c1B d * r ≤ aB d * r := Nat.mul_le_mul_right _ (by unfold aB; omega)
      linarith
    · have := nrm_add_le c z'
      calc 2 * nrm (c + z') ≤ 2 * (3 * c1B d * r + 2 * c0B d * r) := by omega
        _ = (6 * c1B d + 4 * c0B d) * r := by ring
        _ ≤ kRho d * r := Nat.mul_le_mul_right _ hkc
  have hz2 : 2 * nrm z ≤ kRho d * r := by
    calc 2 * nrm z ≤ 2 * (c0B d * r) := Nat.mul_le_mul_left _ hzn
      _ = 2 * c0B d * r := by ring
      _ ≤ kRho d * r := Nat.mul_le_mul_right _ (by omega)
  unfold EC
  rw [hQy]
  constructor
  · intro hmem
    obtain ⟨z', hz', he⟩ := mem_image.1 hmem
    obtain ⟨hcc1, hcc2⟩ := hcc z' hz'
    rw [hcc1] at he
    have hl : z - (c + z') ∈ latC s x r := (orbitMap_eq_of_two_nrm hx hz2 hcc2).1 he.symm
    have hz'n := nrm_le_of_mem_prism_lev (latC s x r) ry hz'
    have hn : nrm (z - c - z') ≤ (3 * c0B d + 3 * c1B d) * r := by
      have a1 := nrm_sub_le (z - c) z'
      have a2 := nrm_sub_le z c
      have a3 : nrm z' ≤ 2 * c0B d * r := by
        calc nrm z' ≤ c0B d * ry := hz'n
          _ ≤ c0B d * (2 * r) := Nat.mul_le_mul_left _ hry2
          _ = 2 * c0B d * r := by ring
      linarith
    have hl' : z - c - z' ∈ latC s x r := by
      have e : z - c - z' = z - (c + z') := by abel
      rw [e]
      exact hl
    obtain ⟨v, hv, hvH⟩ := (repOf_spec (latC s x r) hry ((3 * c0B d + 3 * c1B d) * r)).2.2
      (z - c - z') (mem_filter.2 ⟨mem_box.2 hn, hl'⟩)
    refine ⟨v, hv, ?_⟩
    have hz'c := ((mem_prism _ h').1 hz').1
    have e : redS (latC s x r) (lev (latC s x r) ry) (z + (-c - v)) = z' := by
      rw [← h'.red_eq_self hz'c]
      apply h'.red_congr
      have e2 : z + (-c - v) - z' = z - c - z' - v := by abel
      rw [e2]
      exact hvH
    rw [e]
    exact hz'
  · rintro ⟨v, hv, hmem⟩
    refine mem_image.2 ⟨_, hmem, ?_⟩
    obtain ⟨hcc1, hcc2⟩ := hcc _ hmem
    rw [hcc1]
    have hvΛ : v ∈ latC s x r :=
      (mem_filter.1 ((repOf_spec (latC s x r) hry ((3 * c0B d + 3 * c1B d) * r)).1 hv)).2
    have hsub := h'.red_sub (z + (-c - v))
    refine (orbitMap_eq_of_two_nrm hx hcc2 hz2).2 ?_
    have e : c + redS (latC s x r) (lev (latC s x r) ry) (z + (-c - v)) - z =
        (redS (latC s x r) (lev (latC s x r) ry) (z + (-c - v)) - (z + (-c - v))) - v := by abel
    rw [e]
    exact (latC s x r).sub_mem hsub.1 hvΛ

end Center

end B0180
