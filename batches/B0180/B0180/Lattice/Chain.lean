module

public import B0041.Basic.QVec
public import B0180.Basic.NormLex
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Tactic.Common

@[expose] public section

open B0041

namespace B0180

open Finset Module

variable {d : ℕ}

def MinOut (Λ : AddSubgroup (Fin d → ℤ)) (W : Submodule ℚ (Fin d → ℚ)) (u : Fin d → ℤ) : Prop :=
  u ∈ Λ ∧ toQ u ∉ W ∧ ∀ w ∈ Λ, toQ w ∉ W → nrm u ≤ nrm w

def Out (Λ : AddSubgroup (Fin d → ℤ)) (W : Submodule ℚ (Fin d → ℚ)) : Prop :=
  ∃ u ∈ Λ, toQ u ∉ W

theorem exists_minOut {Λ : AddSubgroup (Fin d → ℤ)} {W : Submodule ℚ (Fin d → ℚ)}
    (h : Out Λ W) : ∃ u, MinOut Λ W u := by
  classical
  have hex : ∃ N, ∃ u ∈ Λ, toQ u ∉ W ∧ nrm u = N := by
    obtain ⟨u, hu, hu'⟩ := h
    exact ⟨nrm u, u, hu, hu', rfl⟩
  obtain ⟨u, hu, hu', hN⟩ := Nat.find_spec hex
  refine ⟨u, hu, hu', fun w hw hw' => ?_⟩
  rw [hN]
  exact Nat.find_min' hex ⟨w, hw, hw', rfl⟩

noncomputable def nextv (Λ : AddSubgroup (Fin d → ℤ)) (W : Submodule ℚ (Fin d → ℚ)) :
    Fin d → ℤ :=
  minNormLex (MinOut Λ W)

theorem nextv_spec {Λ : AddSubgroup (Fin d → ℤ)} {W : Submodule ℚ (Fin d → ℚ)} (h : Out Λ W) :
    MinOut Λ W (nextv Λ W) :=
  (minNormLex_spec (exists_minOut h)).1

theorem nextv_le {Λ : AddSubgroup (Fin d → ℤ)} {W : Submodule ℚ (Fin d → ℚ)}
    {u : Fin d → ℤ} (hu : MinOut Λ W u) : toLex (nextv Λ W) ≤ toLex u := by
  have h := minNormLex_spec ⟨u, hu⟩
  exact h.2.2 u hu (hu.2.2 _ h.1.1 h.1.2.1)

noncomputable def Wc (Λ : AddSubgroup (Fin d → ℤ)) : ℕ → Submodule ℚ (Fin d → ℚ)
  | 0 => ⊥
  | i + 1 => Wc Λ i ⊔ Submodule.span ℚ {toQ (nextv Λ (Wc Λ i))}

noncomputable def cv (Λ : AddSubgroup (Fin d → ℤ)) (i : ℕ) : Fin d → ℤ := nextv Λ (Wc Λ i)

noncomputable def cl (Λ : AddSubgroup (Fin d → ℤ)) (i : ℕ) : ℕ := nrm (cv Λ i)

variable (Λ : AddSubgroup (Fin d → ℤ))

@[simp] theorem Wc_zero : Wc Λ 0 = ⊥ := rfl

theorem Wc_succ (i : ℕ) : Wc Λ (i + 1) = Wc Λ i ⊔ Submodule.span ℚ {toQ (cv Λ i)} := rfl

theorem Wc_le_succ (i : ℕ) : Wc Λ i ≤ Wc Λ (i + 1) := le_sup_left

theorem Wc_mono {i j : ℕ} (h : i ≤ j) : Wc Λ i ≤ Wc Λ j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (Wc_le_succ Λ _)

theorem cv_mem_Wc {k i : ℕ} (h : k < i) : toQ (cv Λ k) ∈ Wc Λ i :=
  Wc_mono Λ h (by
    rw [Wc_succ]
    exact Submodule.mem_sup_right (Submodule.subset_span rfl))

theorem out_of_succ {i : ℕ} (h : Out Λ (Wc Λ (i + 1))) : Out Λ (Wc Λ i) := by
  obtain ⟨u, hu, hu'⟩ := h
  exact ⟨u, hu, fun h' => hu' (Wc_le_succ Λ i h')⟩

theorem out_of_le {i j : ℕ} (hij : i ≤ j) (h : Out Λ (Wc Λ j)) : Out Λ (Wc Λ i) := by
  obtain ⟨u, hu, hu'⟩ := h
  exact ⟨u, hu, fun h' => hu' (Wc_mono Λ hij h')⟩

section Valid

variable {Λ} {i : ℕ} (h : Out Λ (Wc Λ i))
include h

theorem cv_mem : cv Λ i ∈ Λ := (nextv_spec h).1

theorem cv_notMem : toQ (cv Λ i) ∉ Wc Λ i := (nextv_spec h).2.1

theorem cl_le_of_notMem {w : Fin d → ℤ} (hw : w ∈ Λ) (hw' : toQ w ∉ Wc Λ i) : cl Λ i ≤ nrm w :=
  (nextv_spec h).2.2 w hw hw'

theorem mem_Wc_of_nrm_lt {w : Fin d → ℤ} (hw : w ∈ Λ) (hn : nrm w < cl Λ i) :
    toQ w ∈ Wc Λ i := by
  by_contra h'
  exact absurd (cl_le_of_notMem h hw h') (not_le.2 hn)

end Valid

theorem cl_le_succ {i : ℕ} (h : Out Λ (Wc Λ (i + 1))) : cl Λ i ≤ cl Λ (i + 1) :=
  cl_le_of_notMem (out_of_succ Λ h) (cv_mem h) (fun h' => cv_notMem h (Wc_le_succ Λ i h'))

theorem cl_mono {i j : ℕ} (hij : i ≤ j) (h : Out Λ (Wc Λ j)) : cl Λ i ≤ cl Λ j := by
  induction hij with
  | refl => exact le_rfl
  | step hle ih => exact (ih (out_of_succ Λ h)).trans (cl_le_succ Λ h)

theorem le_finrank_Wc {i : ℕ} (h : ∀ k < i, Out Λ (Wc Λ k)) : i ≤ finrank ℚ (Wc Λ i) := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have h1 := ih fun k hk => h k (by omega)
    have hlt : Wc Λ i < Wc Λ (i + 1) := by
      refine lt_of_le_of_ne (Wc_le_succ Λ i) fun e => ?_
      have := cv_mem_Wc Λ (Nat.lt_succ_self i)
      rw [← e] at this
      exact cv_notMem (h i (Nat.lt_succ_self i)) this
    have := Submodule.finrank_lt_finrank_of_lt hlt
    omega

theorem exists_not_out : ∃ i ≤ d, ¬ Out Λ (Wc Λ i) := by
  by_contra hno
  push Not at hno
  have h1 := le_finrank_Wc Λ (i := d + 1) fun k hk => hno k (by omega)
  have h2 := Submodule.finrank_le (Wc Λ (d + 1))
  rw [Module.finrank_fin_fun] at h2
  omega

theorem lt_d_of_out {i : ℕ} (h : Out Λ (Wc Λ i)) : i < d := by
  have h1 := le_finrank_Wc Λ (i := i + 1) fun k hk => out_of_le Λ (by omega) h
  have h2 := Submodule.finrank_le (Wc Λ (i + 1))
  rw [Module.finrank_fin_fun] at h2
  omega

theorem one_le_cl {i : ℕ} (ho : Out Λ (Wc Λ i)) : 1 ≤ cl Λ i := by
  by_contra h0
  push Not at h0
  have hz : cl Λ i = 0 := by omega
  have hv0 : cv Λ i = 0 := by
    funext t
    have := natAbs_le_nrm (cv Λ i) t
    have h' : nrm (cv Λ i) = 0 := hz
    show cv Λ i t = 0
    omega
  exact cv_notMem ho (by rw [hv0, map_zero]; exact Submodule.zero_mem _)

theorem exists_stop (r : ℕ) : ∃ i, ¬ Out Λ (Wc Λ i) ∨ r < cl Λ i := by
  obtain ⟨i, -, hi⟩ := exists_not_out Λ
  exact ⟨i, Or.inl hi⟩

open Classical in
noncomputable def lev (r : ℕ) : ℕ := Nat.find (exists_stop Λ r)

theorem lev_spec (r : ℕ) : ¬ Out Λ (Wc Λ (lev Λ r)) ∨ r < cl Λ (lev Λ r) := by
  classical
  exact Nat.find_spec (exists_stop Λ r)

theorem out_of_lt_lev {r i : ℕ} (hi : i < lev Λ r) : Out Λ (Wc Λ i) ∧ cl Λ i ≤ r := by
  classical
  have := Nat.find_min (exists_stop Λ r) hi
  push Not at this
  exact ⟨this.1, this.2⟩

theorem lev_le_d (r : ℕ) : lev Λ r ≤ d := by
  classical
  obtain ⟨i, hi, hno⟩ := exists_not_out Λ
  exact (Nat.find_min' (exists_stop Λ r) (Or.inl hno)).trans hi

theorem lev_mono {r r' : ℕ} (h : r ≤ r') : lev Λ r ≤ lev Λ r' := by
  classical
  refine Nat.find_min' (exists_stop Λ r) ?_
  rcases lev_spec Λ r' with h1 | h1
  · exact Or.inl h1
  · by_cases ho : Out Λ (Wc Λ (lev Λ r'))
    · exact Or.inr (lt_of_le_of_lt h h1)
    · exact Or.inl ho

theorem mem_Wc_lev {r : ℕ} {w : Fin d → ℤ} (hw : w ∈ Λ) (hn : nrm w ≤ r) :
    toQ w ∈ Wc Λ (lev Λ r) := by
  by_contra h'
  have ho : Out Λ (Wc Λ (lev Λ r)) := ⟨w, hw, h'⟩
  rcases lev_spec Λ r with h1 | h1
  · exact h1 ho
  · exact absurd ((cl_le_of_notMem ho hw h').trans hn) (not_le.2 h1)

theorem mem_Wc_of_lev_le {r i : ℕ} (hi : lev Λ r ≤ i) {w : Fin d → ℤ} (hw : w ∈ Λ)
    (hn : nrm w ≤ r) : toQ w ∈ Wc Λ i :=
  Wc_mono Λ hi (mem_Wc_lev Λ hw hn)

noncomputable def Hs (i : ℕ) : AddSubgroup (Fin d → ℤ) := Λ ⊓ (Wc Λ i).toAddSubgroup.comap toQ

theorem mem_Hs {i : ℕ} {h : Fin d → ℤ} : h ∈ Hs Λ i ↔ h ∈ Λ ∧ toQ h ∈ Wc Λ i := Iff.rfl

theorem Hs_mono {i j : ℕ} (hij : i ≤ j) : Hs Λ i ≤ Hs Λ j := fun _ h =>
  ⟨h.1, Wc_mono Λ hij h.2⟩

theorem cv_mem_Hs {k i : ℕ} (hk : k < i) (ho : Out Λ (Wc Λ k)) : cv Λ k ∈ Hs Λ i :=
  ⟨cv_mem ho, cv_mem_Wc Λ hk⟩

section Congr

variable {Λ} {Λ' : AddSubgroup (Fin d → ℤ)} {R : ℕ}

theorem minOut_congr (hΛ : ∀ u, nrm u ≤ R → (u ∈ Λ ↔ u ∈ Λ')) {W : Submodule ℚ (Fin d → ℚ)}
    {u0 : Fin d → ℤ} (hu0 : MinOut Λ W u0) (hR : nrm u0 ≤ R) : MinOut Λ W = MinOut Λ' W := by
  funext u
  apply propext
  constructor
  · rintro ⟨hu, hu', hmin⟩
    have hle : nrm u ≤ nrm u0 := hmin u0 hu0.1 hu0.2.1
    refine ⟨(hΛ u (hle.trans hR)).1 hu, hu', fun w hw hw' => ?_⟩
    by_contra hlt
    push Not at hlt
    have hwΛ : w ∈ Λ := (hΛ w (by omega)).2 hw
    exact absurd (hmin w hwΛ hw') (not_le.2 hlt)
  · rintro ⟨hu, hu', hmin⟩
    have hu0' : u0 ∈ Λ' := (hΛ u0 hR).1 hu0.1
    have hle : nrm u ≤ nrm u0 := hmin u0 hu0' hu0.2.1
    refine ⟨(hΛ u (hle.trans hR)).2 hu, hu', fun w hw hw' => ?_⟩
    by_contra hlt
    push Not at hlt
    have hwΛ : w ∈ Λ' := (hΛ w (by omega)).1 hw
    exact absurd (hmin w hwΛ hw') (not_le.2 hlt)

theorem nextv_congr (hΛ : ∀ u, nrm u ≤ R → (u ∈ Λ ↔ u ∈ Λ')) {W : Submodule ℚ (Fin d → ℚ)}
    (h : Out Λ W) (hR : nrm (nextv Λ W) ≤ R) : nextv Λ' W = nextv Λ W := by
  unfold nextv
  rw [minOut_congr hΛ (nextv_spec h) hR]

theorem Wc_congr (hΛ : ∀ u, nrm u ≤ R → (u ∈ Λ ↔ u ∈ Λ')) :
    ∀ i ≤ lev Λ R, Wc Λ' i = Wc Λ i := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    obtain ⟨ho, hcl⟩ := out_of_lt_lev Λ (r := R) (i := i) (by omega)
    have e := ih (by omega)
    show Wc Λ' i ⊔ Submodule.span ℚ {toQ (nextv Λ' (Wc Λ' i))} =
      Wc Λ i ⊔ Submodule.span ℚ {toQ (nextv Λ (Wc Λ i))}
    rw [e, nextv_congr hΛ ho hcl]

theorem cv_congr (hΛ : ∀ u, nrm u ≤ R → (u ∈ Λ ↔ u ∈ Λ')) {i : ℕ} (hi : i < lev Λ R) :
    cv Λ' i = cv Λ i := by
  obtain ⟨ho, hcl⟩ := out_of_lt_lev Λ hi
  unfold cv
  rw [Wc_congr hΛ i hi.le, nextv_congr hΛ ho hcl]

theorem lev_congr (hΛ : ∀ u, nrm u ≤ R → (u ∈ Λ ↔ u ∈ Λ')) : lev Λ' R = lev Λ R := by
  classical
  have hstop : ¬ Out Λ' (Wc Λ' (lev Λ R)) ∨ R < cl Λ' (lev Λ R) := by
    rw [Wc_congr hΛ _ le_rfl]
    by_cases ho' : Out Λ' (Wc Λ (lev Λ R))
    · right
      by_contra hle
      push Not at hle
      have hW : Wc Λ' (lev Λ R) = Wc Λ (lev Λ R) := Wc_congr hΛ _ le_rfl
      have hmem : cv Λ' (lev Λ R) ∈ Λ' := cv_mem (by rw [hW]; exact ho')
      have hnot : toQ (cv Λ' (lev Λ R)) ∉ Wc Λ (lev Λ R) := by
        rw [← hW]
        exact cv_notMem (by rw [hW]; exact ho')
      have hmemΛ : cv Λ' (lev Λ R) ∈ Λ := (hΛ _ hle).2 hmem
      have ho : Out Λ (Wc Λ (lev Λ R)) := ⟨_, hmemΛ, hnot⟩
      rcases lev_spec Λ R with h1 | h1
      · exact h1 ho
      · exact absurd ((cl_le_of_notMem ho hmemΛ hnot).trans hle) (not_le.2 h1)
    · exact Or.inl ho'
  apply le_antisymm
  · exact Nat.find_min' (exists_stop Λ' R) hstop
  · by_contra hlt
    push Not at hlt
    obtain ⟨ho, hcl⟩ := out_of_lt_lev Λ hlt
    have e := cv_congr hΛ hlt
    have hW := Wc_congr hΛ _ hlt.le
    rcases lev_spec Λ' R with h1 | h1
    · apply h1
      rw [hW]
      exact ⟨cv Λ (lev Λ' R), (hΛ _ hcl).1 (cv_mem ho), cv_notMem ho⟩
    · rw [cl, e] at h1
      exact absurd hcl (not_le.2 h1)

end Congr

end B0180
