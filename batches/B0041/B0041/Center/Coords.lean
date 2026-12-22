module

public import B0041.Commuting.Tiles
public import B0041.Section.Congr
public import B0041.Action.Local
public import B0041.Lattice.Count
public import Mathlib.Order.PiLex
public import Mathlib.Algebra.Order.Group.PiLex

@[expose] public section

namespace B0041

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

open Classical in
noncomputable def repOf (Λ : AddSubgroup (Fin d → ℤ)) (r R : ℕ) : Finset (Fin d → ℤ) :=
  if h : 1 ≤ r then Classical.choose (exists_rep Λ r R h) else ∅

open Classical in
omit [NeZero d] in
theorem repOf_spec (Λ : AddSubgroup (Fin d → ℤ)) {r : ℕ} (hr : 1 ≤ r) (R : ℕ) :
    repOf Λ r R ⊆ (box R).filter (· ∈ Λ) ∧ (repOf Λ r R).card ≤ (2 * R / r + 1) ^ d ∧
      ∀ w ∈ (box R).filter (· ∈ Λ), ∃ w0 ∈ repOf Λ r R, w - w0 ∈ chainGroup Λ (lev Λ r) := by
  unfold repOf
  rw [dite_eq_left hr]
  exact Classical.choose_spec (exists_rep Λ r R hr)

theorem IsSection.abs_red_le {Λ : AddSubgroup (Fin d → ℤ)} {i : ℕ} (h : IsSection Λ i)
    (hout : ∀ m < i, Out Λ (chainSpan Λ m)) {L : ℕ} (hL : ∀ j < i, cl Λ j ≤ L) (w : Fin d → ℤ)
    {W V : ℚ} (hV : 0 ≤ V) (hw : ∀ t, |(w t : ℚ)| ≤ W)
    (hwp : ∀ j < i, |(w (pv (cv Λ) j) : ℚ)| ≤ V) (t : Fin d) :
    |(redS Λ i w t : ℚ)| ≤ W + (2 ^ i - 1) * (V + tau d * L) := by
  rw [h.red_apply]
  have h1 := h.abs_nuS_le_of hout hL hV (v := pp Λ i w) (fun j hj => by
    rw [pp_apply_piv Λ hj]
    exact hwp j hj) t
  push_cast
  calc |(w t : ℚ) - nuS Λ i (pp Λ i w) t| ≤ |(w t : ℚ)| + |(nuS Λ i (pp Λ i w) t : ℚ)| :=
        abs_sub _ _
    _ ≤ W + (2 ^ i - 1) * (V + tau d * L) := add_le_add (hw t) h1

variable {X : Type*} (s : Fin d → Equiv.Perm X)

noncomputable def latC (x : X) (r : ℕ) : AddSubgroup (Fin d → ℤ) := lat s x (kRho d * r)

noncomputable def levC (x : X) (r : ℕ) : ℕ := lev (latC s x r) r

def hiC (d r : ℕ) : Fin d → ℤ := fun _ => ((c0B d * r : ℕ) : ℤ)

noncomputable def coords (x : X) (r : ℕ) : Finset (Fin d → ℤ) :=
  prism (latC s x r) (levC s x r) (-hiC d r) (hiC d r)

noncomputable def region [DecidableEq X] (x : X) (r : ℕ) : Finset X :=
  (coords s x r).image (orbitMap s x)

noncomputable def piC (x : X) (r : ℕ) (v : Fin d → ℤ) : Lex (Fin d → ℚ) :=
  toLex (elimMap (cv (latC s x r)) (levC s x r) (toQ v))

open Classical in
noncomputable def repP (x : X) (r : ℕ) : Finset (Fin d → ℤ) :=
  (repOf (latC s x r) r (2 * c0B d * r)).filter fun v => 0 < piC s x r v

def Dup (x : X) (r : ℕ) (z : Fin d → ℤ) : Prop :=
  ∃ v ∈ repP s x r, redS (latC s x r) (levC s x r) (z + v) ∈ coords s x r

open Classical in
noncomputable def uniqueCoords (x : X) (r : ℕ) : Finset (Fin d → ℤ) :=
  (coords s x r).filter fun z => ¬ Dup s x r z

variable {s}

theorem isSection_latC (x : X) (r : ℕ) : IsSection (latC s x r) (levC s x r) :=
    isSection_lev _ r le_rfl

omit [NeZero d] in
theorem out_latC {x : X} {r m : ℕ} (hm : m < levC s x r) :
    Out (latC s x r) (chainSpan (latC s x r) m) :=
  (out_of_lt_lev _ hm).1

omit [NeZero d] in
theorem cl_latC_le {x : X} {r j : ℕ} (hj : j < levC s x r) : cl (latC s x r) j ≤ r :=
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
    piC s x r v = 0 ↔ v ∈ chainGroup (latC s x r) (levC s x r) := by
  have hg : HasPivots (cv (latC s x r)) (levC s x r) := hasPivots_cv_lev _ r
  unfold piC
  constructor
  · intro h0
    have h1 : elimMap (cv (latC s x r)) (levC s x r) (toQ v) = 0 := by
      have := congrArg ofLex h0
      simpa using this
    have := (elimMap_eq_zero_iff (cv (latC s x r)) hg).1 h1
    rw [spanBelow_cv] at this
    exact ⟨hv, this⟩
  · intro hh
    have := (elimMap_eq_zero_iff (cv (latC s x r)) hg).2 (by rw [spanBelow_cv]; exact hh.2)
    rw [this]
    rfl

theorem piC_congr {x : X} {r : ℕ} {a b : Fin d → ℤ}
    (hab : a - b ∈ chainGroup (latC s x r) (levC s x r)) : piC s x r a = piC s x r b := by
  have hab' : a - b ∈ latC s x r := hab.1
  have := (piC_eq_zero_iff hab').2 hab
  rw [piC_sub] at this
  exact sub_eq_zero.1 this

section Center

variable {x : X} {r : ℕ} (hx : DefectFree s x (aB d * r)) (hr : 1 ≤ r)

theorem mem_coords_iff {z : Fin d → ℤ} : z ∈ coords s x r ↔ z ∈ canS (latC s x r) (levC s x r) ∧
    ∀ t ∉ pivots (latC s x r) (levC s x r), (z t).natAbs ≤ c0B d * r := by
  unfold coords
  rw [mem_prism _ (isSection_latC x r)]
  refine and_congr_right fun _ => ⟨fun hb t ht => ?_, fun hb t ht => ?_⟩
  · obtain ⟨a, b⟩ := hb t (mem_compl.2 ht)
    simp only [hiC, Pi.neg_apply] at a b
    omega
  · have := hb t (mem_compl.1 ht)
    simp only [hiC, Pi.neg_apply]
    omega

theorem nrm_le_of_mem_coords {z : Fin d → ℤ} (hz : z ∈ coords s x r) : nrm z ≤ c0B d * r := by
  obtain ⟨hc, hb⟩ := mem_coords_iff.1 hz
  rw [nrm_le_iff]
  intro t
  by_cases ht : t ∈ pivots (latC s x r) (levC s x r)
  · obtain ⟨j, hj, rfl⟩ := (mem_pivots _).1 ht
    obtain ⟨h0, h1⟩ := (isSection_latC x r).piv z hc j hj
    have h2 : (tau j : ℚ) * cl (latC s x r) j ≤ ((c0B d * r : ℕ) : ℚ) := by
      have a1 : (tau j : ℚ) ≤ c0B d := by
        have := tau_mono (show j ≤ d by have := lt_d_of_out _ (out_latC hj); omega)
        exact_mod_cast this.trans (tau_le_c0B d)
      have a2 : (cl (latC s x r) j : ℚ) ≤ r := by exact_mod_cast cl_latC_le hj
      push_cast
      exact mul_le_mul a1 a2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h3 : (z (pv (cv (latC s x r)) j) : ℚ) ≤ ((c0B d * r : ℕ) : ℚ) := h1.trans h2
    have h4 : z (pv (cv (latC s x r)) j) ≤ ((c0B d * r : ℕ) : ℤ) := by exact_mod_cast h3
    omega
  · exact hb t ht

theorem region_subset_ball [DecidableEq X] : region s x r ⊆ ball s x (c1B d * r) := by
  intro p hp
  obtain ⟨z, hz, rfl⟩ := mem_image.1 hp
  rw [mem_ball]
  refine (reach_orbitMap s x z).mono s ?_
  have := l1_le_mul_nrm z
  have h2 := nrm_le_of_mem_coords hz
  unfold c1B
  calc l1 z ≤ d * nrm z := this
    _ ≤ d * (c0B d * r) := Nat.mul_le_mul_left _ h2
    _ = d * c0B d * r := by ring

include hx

omit [NeZero d] in
theorem defectFree_orbitRadius : DefectFree s x (orbitRadius d (kRho d * r)) := by
  refine DefectFree.mono s hx ?_
  rw [orbitRadius_mul]
  exact Nat.mul_le_mul_right _ (by unfold aB; omega)

omit [NeZero d] in
theorem defectFree_of_le_aB {l : ℕ} (hl : l ≤ aB d * r) : DefectFree s x l :=
    DefectFree.mono s hx hl

include hr in
theorem ball_subset_region [DecidableEq X] : ball s x r ⊆ region s x r := by
  intro p hp
  have hb := (mem_ball s).1 hp
  have hcl : DefectFree s x (r - 1) := defectFree_of_le_aB hx (by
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
  set b := levC s x r
  have h := isSection_latC (s := s) x r
  have hout : ∀ m < b, Out Λ (chainSpan Λ m) := fun m hm => out_latC hm
  have hL : ∀ j < b, cl Λ j ≤ r := fun j hj => cl_latC_le hj
  have hbd : b ≤ d := le_d_of_out Λ hout
  have hz : redS Λ b v ∈ coords s x r := by
    refine mem_coords_iff.2 ⟨h.red_mem v, fun t _ => ?_⟩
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
  have hρ := defectFree_orbitRadius hx
  refine (orbitMap_eq_iff_mem_lat s hρ ?_ ?_).2 ?_
  · have := nrm_le_of_mem_coords hz
    have hk : 2 * c0B d ≤ kRho d := by unfold kRho; omega
    calc 2 * nrm (redS Λ b v) ≤ 2 * (c0B d * r) := Nat.mul_le_mul_left _ this
      _ = 2 * c0B d * r := by ring
      _ ≤ kRho d * r := Nat.mul_le_mul_right _ hk
  · have hk : 2 ≤ kRho d := by unfold kRho; have := one_le_c0B d; omega
    calc 2 * nrm v ≤ 2 * r := Nat.mul_le_mul_left _ hnv
      _ ≤ kRho d * r := Nat.mul_le_mul_right _ hk
  · exact (h.red_sub v).1

include hr in
theorem step_coords {z : Fin d → ℤ} (hz : z ∈ coords s x r) (j : Fin d) :
    s j (orbitMap s x z) = orbitMap s x (stepS (latC s x r) (levC s x r) j z) := by
  set Λ := latC s x r with hΛ
  set b := levC s x r
  have h := isSection_latC (s := s) x r
  have hout : ∀ m < b, Out Λ (chainSpan Λ m) := fun m hm => out_latC hm
  have hL : ∀ j < b, cl Λ j ≤ r := fun j hj => cl_latC_le hj
  have hbd : b ≤ d := le_d_of_out Λ hout
  have hnz := nrm_le_of_mem_coords hz
  have hl1 : l1 z ≤ aB d * r := by
    have := l1_le_mul_nrm z
    have h2 : d * nrm z ≤ c1B d * r := by
      unfold c1B
      calc d * nrm z ≤ d * (c0B d * r) := Nat.mul_le_mul_left _ hnz
        _ = d * c0B d * r := by ring
    have h3 : c1B d * r ≤ aB d * r := Nat.mul_le_mul_right _ (by unfold aB; omega)
    omega
  have hst := orbitMap_step s (defectFree_of_le_aB hx hl1) j true
  rw [letter_true, lvec_true] at hst
  rw [hst]
  have hρ := defectFree_orbitRadius hx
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
      obtain ⟨a1, b1⟩ := h.piv z (mem_coords_iff.1 hz).1 i hi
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
  · have := (chainGroup Λ b).neg_mem (h.red_sub (z + Pi.single j 1))
    rw [neg_sub] at this
    exact this.1

end Center

end B0041
