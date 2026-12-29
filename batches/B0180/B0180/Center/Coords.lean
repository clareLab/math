module

public import B0180.Commuting.Tiles
public import B0180.Section.Congr
public import B0041.Action.Local
public import B0180.Lattice.Count
public import Mathlib.Order.PiLex
public import Mathlib.Algebra.Order.Group.PiLex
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

def c0B (d : ℕ) : ℕ := 2 ^ d * (1 + tau d)

def c1B (d : ℕ) : ℕ := d * c0B d

def kRho (d : ℕ) : ℕ := 6 * c0B d + 6 * c1B d + 4 * d

def aB (d : ℕ) : ℕ := orbitRadius d (kRho d) + 10 * c1B d

theorem orbitRadius_mul (d a r : ℕ) : orbitRadius d (a * r) = orbitRadius d a * r := by
  unfold orbitRadius
  ring

theorem one_le_c0B (d : ℕ) : 1 ≤ c0B d := by
  unfold c0B
  have := one_le_tau d
  have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  nlinarith

theorem tau_le_c0B (d : ℕ) : tau d ≤ c0B d := by
  unfold c0B
  have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  nlinarith

variable {d : ℕ} [NeZero d]

def cubeIndex (r R : ℕ) (v : Fin d → ℤ) : Fin d → ℕ := fun t => ((v t + R) / r).toNat

open Classical in
noncomputable def repOf (Λ : AddSubgroup (Fin d → ℤ)) (r R : ℕ) : Finset (Fin d → ℤ) :=
  (((box R).filter (· ∈ Λ)).image (cubeIndex r R)).image fun idx =>
    minNormLex fun u => u ∈ (box R).filter (· ∈ Λ) ∧ cubeIndex r R u = idx

open Classical in
omit [NeZero d] in
theorem repOf_spec (Λ : AddSubgroup (Fin d → ℤ)) {r : ℕ} (hr : 1 ≤ r) (R : ℕ) :
    repOf Λ r R ⊆ (box R).filter (· ∈ Λ) ∧ (repOf Λ r R).card ≤ (2 * R / r + 1) ^ d ∧
      ∀ w ∈ (box R).filter (· ∈ Λ), ∃ w0 ∈ repOf Λ r R, w - w0 ∈ Hs Λ (lev Λ r) := by
  unfold repOf
  set S := (box R).filter (· ∈ Λ) with hS
  have hrz : (0 : ℤ) < r := by exact_mod_cast hr
  have hsel : ∀ v ∈ S,
      (minNormLex fun u => u ∈ S ∧ cubeIndex r R u = cubeIndex r R v) ∈ S ∧
        cubeIndex r R (minNormLex fun u => u ∈ S ∧ cubeIndex r R u = cubeIndex r R v) =
          cubeIndex r R v :=
    fun v hv =>
      (minNormLex_spec (P := fun u => u ∈ S ∧ cubeIndex r R u = cubeIndex r R v) ⟨v, hv, rfl⟩).1
  have hcS : ∀ v ∈ S,
      cubeIndex r R v ∈ Fintype.piFinset fun _ : Fin d => range (2 * R / r + 1) := by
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
    simp only [cubeIndex]
    omega
  refine ⟨fun x hx => ?_, ?_, fun w hw => ?_⟩
  · obtain ⟨idx, hidx, rfl⟩ := mem_image.1 hx
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hidx
    exact (hsel v hv).1
  · refine card_image_le.trans ?_
    have := card_le_card (s := S.image (cubeIndex r R))
      (t := Fintype.piFinset fun _ : Fin d => range (2 * R / r + 1)) (fun x hx => by
        obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
        exact hcS v hv)
    rwa [Fintype.card_piFinset, prod_const, card_range, card_univ, Fintype.card_fin] at this
  · obtain ⟨hmem, hcc⟩ := hsel w hw
    refine ⟨_, mem_image_of_mem _ (mem_image_of_mem (cubeIndex r R) hw), ?_⟩
    set w0 := minNormLex fun u => u ∈ S ∧ cubeIndex r R u = cubeIndex r R w
    have hw0 := mem_box.1 (mem_filter.1 hmem).1
    have hwb := mem_box.1 (mem_filter.1 hw).1
    have hdiff : nrm (w - w0) ≤ r := by
      rw [nrm_le_iff]
      intro t
      have e := congrFun hcc t
      simp only [cubeIndex] at e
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

theorem IsSection.abs_red_le {Λ : AddSubgroup (Fin d → ℤ)} {i : ℕ} (h : IsSection Λ i)
    (hout : ∀ m < i, Out Λ (Wc Λ m)) {L : ℕ} (hL : ∀ j < i, cl Λ j ≤ L) (w : Fin d → ℤ)
    {W V : ℚ} (hV : 0 ≤ V) (hw : ∀ t, |(w t : ℚ)| ≤ W)
    (hwp : ∀ j < i, |(w (pv (cv Λ) j) : ℚ)| ≤ V) (t : Fin d) :
    |(redS Λ i w t : ℚ)| ≤ W + (2 ^ i - 1) * (V + tau d * L) := by
  rw [h.red_apply]
  have h1 := h.abs_nuS_le_of hout hL hV (v := pp Λ i w) (fun j hj => by
    rw [pp_apply_piv Λ hj]
    exact hwp j hj) t
  push_cast
  calc |(w t : ℚ) - nuS Λ i (pp Λ i w) t| ≤ |(w t : ℚ)| + |(nuS Λ i (pp Λ i w) t : ℚ)| :=
        abs_sub_le_add _ _
    _ ≤ W + (2 ^ i - 1) * (V + tau d * L) := add_le_add (hw t) h1

variable {X : Type*} (s : Fin d → Equiv.Perm X)

noncomputable def latC (x : X) (r : ℕ) : AddSubgroup (Fin d → ℤ) := lat s x (kRho d * r)

noncomputable def levC (x : X) (r : ℕ) : ℕ := lev (latC s x r) r

def hiC (d r : ℕ) : Fin d → ℤ := fun _ => ((c0B d * r : ℕ) : ℤ)

noncomputable def QC (x : X) (r : ℕ) : Finset (Fin d → ℤ) :=
  prism (latC s x r) (levC s x r) (-hiC d r) (hiC d r)

noncomputable def EC [DecidableEq X] (x : X) (r : ℕ) : Finset X := (QC s x r).image (orbitMap s x)

noncomputable def piC (x : X) (r : ℕ) (v : Fin d → ℤ) : Lex (Fin d → ℚ) :=
  toLex (El (cv (latC s x r)) (levC s x r) (toQ v))

open Classical in
noncomputable def repP (x : X) (r : ℕ) : Finset (Fin d → ℤ) :=
  (repOf (latC s x r) r (2 * c0B d * r)).filter fun v => 0 < piC s x r v

def Dup (x : X) (r : ℕ) (z : Fin d → ℤ) : Prop :=
  ∃ v ∈ repP s x r, redS (latC s x r) (levC s x r) (z + v) ∈ QC s x r

open Classical in
noncomputable def QS (x : X) (r : ℕ) : Finset (Fin d → ℤ) :=
  (QC s x r).filter fun z => ¬ Dup s x r z

variable {s}

theorem secOK_C (x : X) (r : ℕ) : IsSection (latC s x r) (levC s x r) := secOK_lev _ r le_rfl

omit [NeZero d] in
theorem out_C {x : X} {r m : ℕ} (hm : m < levC s x r) : Out (latC s x r) (Wc (latC s x r) m) :=
  (out_of_lt_lev _ hm).1

omit [NeZero d] in
theorem cl_le_C {x : X} {r j : ℕ} (hj : j < levC s x r) : cl (latC s x r) j ≤ r :=
  (out_of_lt_lev _ hj).2

theorem piC_add (x : X) (r : ℕ) (a b : Fin d → ℤ) :
    piC s x r (a + b) = piC s x r a + piC s x r b := by
  unfold piC
  rw [map_add, map_add]
  rfl

theorem piC_sub (x : X) (r : ℕ) (a b : Fin d → ℤ) :
    piC s x r (a - b) = piC s x r a - piC s x r b := by
  unfold piC
  rw [map_sub, map_sub]
  rfl

theorem piC_eq_zero_iff {x : X} {r : ℕ} {v : Fin d → ℤ} (hv : v ∈ latC s x r) :
    piC s x r v = 0 ↔ v ∈ Hs (latC s x r) (levC s x r) := by
  have hg : HasPivots (cv (latC s x r)) (levC s x r) := hasPivots_cv_lev _ r
  unfold piC
  constructor
  · intro h0
    have h1 : El (cv (latC s x r)) (levC s x r) (toQ v) = 0 := by
      have := congrArg ofLex h0
      simpa using this
    have := (El_eq_zero_iff (cv (latC s x r)) hg).1 h1
    rw [Wsp_cv] at this
    exact ⟨hv, this⟩
  · intro hh
    have := (El_eq_zero_iff (cv (latC s x r)) hg).2 (by rw [Wsp_cv]; exact hh.2)
    rw [this]
    rfl

theorem piC_congr {x : X} {r : ℕ} {a b : Fin d → ℤ}
    (hab : a - b ∈ Hs (latC s x r) (levC s x r)) : piC s x r a = piC s x r b := by
  have hab' : a - b ∈ latC s x r := hab.1
  have := (piC_eq_zero_iff hab').2 hab
  rw [piC_sub] at this
  exact sub_eq_zero.1 this

section Center

variable {x : X} {r : ℕ} (hx : DefectFree s x (aB d * r)) (hr : 1 ≤ r)
include hx

omit [NeZero d] in
theorem defectFree_C : DefectFree s x (orbitRadius d (kRho d * r)) := by
  refine DefectFree.mono s hx ?_
  rw [orbitRadius_mul]
  exact Nat.mul_le_mul_right _ (by unfold aB; omega)

omit [NeZero d] in
theorem defectFree_C_le {l : ℕ} (hl : l ≤ aB d * r) : DefectFree s x l := DefectFree.mono s hx hl

omit hx in
theorem mem_QC_iff {z : Fin d → ℤ} : z ∈ QC s x r ↔ z ∈ canS (latC s x r) (levC s x r) ∧
    ∀ t ∉ Piv (latC s x r) (levC s x r), (z t).natAbs ≤ c0B d * r := by
  unfold QC
  rw [mem_prism _ (secOK_C x r)]
  refine and_congr_right fun _ => ⟨fun hb t ht => ?_, fun hb t ht => ?_⟩
  · obtain ⟨a, b⟩ := hb t (mem_compl.2 ht)
    simp only [hiC, Pi.neg_apply] at a b
    omega
  · have := hb t (mem_compl.1 ht)
    simp only [hiC, Pi.neg_apply]
    omega

omit hx in
theorem nrm_le_of_mem_QC {z : Fin d → ℤ} (hz : z ∈ QC s x r) : nrm z ≤ c0B d * r := by
  obtain ⟨hc, hb⟩ := mem_QC_iff.1 hz
  rw [nrm_le_iff]
  intro t
  by_cases ht : t ∈ Piv (latC s x r) (levC s x r)
  · obtain ⟨j, hj, rfl⟩ := (mem_Piv _).1 ht
    obtain ⟨h0, h1⟩ := (secOK_C x r).piv z hc j hj
    have h2 : (tau j : ℚ) * cl (latC s x r) j ≤ ((c0B d * r : ℕ) : ℚ) := by
      have a1 : (tau j : ℚ) ≤ c0B d := by
        have := tau_mono (show j ≤ d by have := lt_d_of_out _ (out_C hj); omega)
        exact_mod_cast this.trans (tau_le_c0B d)
      have a2 : (cl (latC s x r) j : ℚ) ≤ r := by exact_mod_cast cl_le_C hj
      push_cast
      exact mul_le_mul a1 a2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h3 : (z (pv (cv (latC s x r)) j) : ℚ) ≤ ((c0B d * r : ℕ) : ℚ) := h1.trans h2
    have h4 : z (pv (cv (latC s x r)) j) ≤ ((c0B d * r : ℕ) : ℤ) := by exact_mod_cast h3
    omega
  · exact hb t ht

omit hx in
theorem EC_subset_ball [DecidableEq X] : EC s x r ⊆ ball s x (c1B d * r) := by
  intro p hp
  obtain ⟨z, hz, rfl⟩ := mem_image.1 hp
  rw [mem_ball]
  refine (reach_orbitMap s x z).mono s ?_
  have := l1_le_mul_nrm z
  have h2 := nrm_le_of_mem_QC hz
  unfold c1B
  calc l1 z ≤ d * nrm z := this
    _ ≤ d * (c0B d * r) := Nat.mul_le_mul_left _ h2
    _ = d * c0B d * r := by ring

include hr in
theorem ball_subset_EC [DecidableEq X] : ball s x r ⊆ EC s x r := by
  intro p hp
  have hb := (mem_ball s).1 hp
  have hcl : DefectFree s x (r - 1) := defectFree_C_le hx (by
    have : 1 ≤ aB d := by
      unfold aB c1B
      have := one_le_c0B d
      have := NeZero.pos d
      nlinarith
    exact (Nat.sub_le r 1).trans (Nat.le_mul_of_pos_left r (by omega)))
  obtain ⟨v, hv, rfl⟩ := exists_orbitMap_of_reach s hcl (by rw [Nat.sub_add_cancel hr]; exact hb)
  rw [Nat.sub_add_cancel hr] at hv
  have hnv : nrm v ≤ r := (nrm_le_l1 v).trans hv
  set Λ := latC s x r with hΛ
  set b := levC s x r with hb'
  have h := secOK_C (s := s) x r
  have hout : ∀ m < b, Out Λ (Wc Λ m) := fun m hm => out_C hm
  have hL : ∀ j < b, cl Λ j ≤ r := fun j hj => cl_le_C hj
  have hbd : b ≤ d := le_d_of_out Λ hout
  have hz : redS Λ b v ∈ QC s x r := by
    refine mem_QC_iff.2 ⟨h.red_mem v, fun t _ => ?_⟩
    have hw : ∀ t, |(v t : ℚ)| ≤ r := fun t => (abs_le_nrm v t).trans (by exact_mod_cast hnv)
    have h1 := h.abs_red_le hout hL v (by positivity) hw (fun j _ => hw _) t
    apply natAbs_le_of_abs_le
    refine h1.trans ?_
    have h2 : (2 : ℚ) ^ b ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hbd
    have hτr : (0 : ℚ) ≤ tau d * r := by positivity
    unfold c0B
    push_cast
    have h4 : ((2 : ℚ) ^ b - 1) * (r + tau d * r) ≤ (2 ^ d - 1) * (r + tau d * r) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  refine mem_image.2 ⟨redS Λ b v, hz, ?_⟩
  have hρ := defectFree_C hx
  refine (orbitMap_eq_iff_mem_lat s hρ ?_ ?_).2 ?_
  · have := nrm_le_of_mem_QC hz
    have hk : 2 * c0B d ≤ kRho d := by unfold kRho; omega
    calc 2 * nrm (redS Λ b v) ≤ 2 * (c0B d * r) := Nat.mul_le_mul_left _ this
      _ = 2 * c0B d * r := by ring
      _ ≤ kRho d * r := Nat.mul_le_mul_right _ hk
  · have hk : 2 ≤ kRho d := by unfold kRho; have := one_le_c0B d; omega
    calc 2 * nrm v ≤ 2 * r := Nat.mul_le_mul_left _ hnv
      _ ≤ kRho d * r := Nat.mul_le_mul_right _ hk
  · exact (h.red_sub v).1

include hr in
theorem step_QC {z : Fin d → ℤ} (hz : z ∈ QC s x r) (j : Fin d) :
    s j (orbitMap s x z) = orbitMap s x (stepS (latC s x r) (levC s x r) j z) := by
  set Λ := latC s x r with hΛ
  set b := levC s x r with hb'
  have h := secOK_C (s := s) x r
  have hout : ∀ m < b, Out Λ (Wc Λ m) := fun m hm => out_C hm
  have hL : ∀ j < b, cl Λ j ≤ r := fun j hj => cl_le_C hj
  have hbd : b ≤ d := le_d_of_out Λ hout
  have hnz := nrm_le_of_mem_QC hz
  have hl1 : l1 z ≤ aB d * r := by
    have := l1_le_mul_nrm z
    have h2 : d * nrm z ≤ c1B d * r := by
      unfold c1B
      calc d * nrm z ≤ d * (c0B d * r) := Nat.mul_le_mul_left _ hnz
        _ = d * c0B d * r := by ring
    have h3 : c1B d * r ≤ aB d * r := Nat.mul_le_mul_right _ (by unfold aB; omega)
    omega
  have hst := orbitMap_step s (defectFree_C_le hx hl1) j true
  rw [letter_true, lvec_true] at hst
  rw [hst]
  have hρ := defectFree_C hx
  have hc0 : 1 ≤ c0B d := one_le_c0B d
  have hτ : (0 : ℚ) ≤ tau d := Nat.cast_nonneg _
  have hw1 : nrm (z + Pi.single j 1) ≤ c0B d * r + 1 :=
    (nrm_add_le _ _).trans (Nat.add_le_add hnz ((nrm_single_le j 1).trans (by simp)))
  have hred : nrm (stepS Λ b j z) ≤ 4 * c0B d * r := by
    have hw : ∀ t, |((z + Pi.single j 1 : Fin d → ℤ) t : ℚ)| ≤ c0B d * r + 1 := fun t =>
      (abs_le_nrm _ t).trans (by exact_mod_cast hw1)
    have hwp : ∀ i < b, |((z + Pi.single j 1 : Fin d → ℤ) (pv (cv Λ) i) : ℚ)| ≤
        tau d * r + 1 := by
      intro i hi
      obtain ⟨a1, b1⟩ := h.piv z (mem_QC_iff.1 hz).1 i hi
      have a2 : (tau i : ℚ) * cl Λ i ≤ tau d * r := mul_le_mul
        (by exact_mod_cast tau_mono (show i ≤ d by omega)) (by exact_mod_cast hL i hi)
        (Nat.cast_nonneg _) hτ
      have a3 : |((Pi.single j 1 : Fin d → ℤ) (pv (cv Λ) i) : ℚ)| ≤ 1 :=
        abs_le_of_natAbs_le ((natAbs_le_nrm _ _).trans
          ((nrm_single_le j (1 : ℤ)).trans (by simp)))
      have a1' : (0 : ℚ) ≤ z (pv (cv Λ) i) := by exact_mod_cast a1
      rw [Pi.add_apply, Int.cast_add]
      calc |(z (pv (cv Λ) i) : ℚ) + ((Pi.single j 1 : Fin d → ℤ) (pv (cv Λ) i) : ℚ)|
          ≤ |(z (pv (cv Λ) i) : ℚ)| + |((Pi.single j 1 : Fin d → ℤ) (pv (cv Λ) i) : ℚ)| :=
            abs_add_le _ _
        _ ≤ tau d * r + 1 := by rw [abs_of_nonneg a1']; linarith
    rw [nrm_le_iff]
    intro t
    apply natAbs_le_of_abs_le
    have h1 := h.abs_red_le hout hL (z + Pi.single j 1) (by positivity) hw hwp t
    refine h1.trans ?_
    have h2 : (2 : ℚ) ^ b ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hbd
    have hr' : (1 : ℚ) ≤ r := by exact_mod_cast hr
    have hc : (c0B d : ℚ) = 2 ^ d * (1 + tau d) := by unfold c0B; push_cast; ring
    have hc1 : (1 : ℚ) ≤ c0B d := by exact_mod_cast hc0
    have h4 : ((2 : ℚ) ^ b - 1) * (tau d * r + 1 + tau d * r) ≤ 2 ^ d * ((2 * tau d + 1) * r) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have h5 : (2 : ℚ) ^ d * ((2 * tau d + 1) * r) ≤ 2 * c0B d * r := by
      rw [hc]
      have : (0 : ℚ) ≤ 2 ^ d * r := by positivity
      linarith
    have h7 : (1 : ℚ) ≤ c0B d * r := one_le_mul_of_one_le_of_one_le hc1 hr'
    push_cast
    linarith
  have hd1 := NeZero.pos d
  have hcd : c0B d ≤ d * c0B d := Nat.le_mul_of_pos_left _ hd1
  refine (orbitMap_eq_iff_mem_lat s hρ ?_ ?_).2 ?_
  · have hk : 2 * (c0B d + 1) ≤ kRho d := by unfold kRho c1B; omega
    calc 2 * nrm (z + Pi.single j 1) ≤ 2 * (c0B d * r + 1) := Nat.mul_le_mul_left _ hw1
      _ ≤ 2 * (c0B d + 1) * r := by nlinarith
      _ ≤ kRho d * r := Nat.mul_le_mul_right _ hk
  · have hk : 2 * (4 * c0B d) ≤ kRho d := by unfold kRho c1B; omega
    calc 2 * nrm (stepS Λ b j z) ≤ 2 * (4 * c0B d * r) := Nat.mul_le_mul_left _ hred
      _ = 2 * (4 * c0B d) * r := by ring
      _ ≤ kRho d * r := Nat.mul_le_mul_right _ hk
  · have := (Hs Λ b).neg_mem (h.red_sub (z + Pi.single j 1))
    rw [neg_sub] at this
    exact this.1

end Center

end B0180
