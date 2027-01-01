module

public import B0184.Cost.Posterior

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

namespace Posterior

variable {A B ι : Type} [Fintype A] [Fintype B] [Fintype ι] {P : Table A B}

abbrev cells (P : Table A B) := univ.filter fun z => 0 < P z

def face (P : Table A B) :=
  {Q : Table A B | IsLaw Q ∧ ∀ z, z ∉ cells P → Q z = 0}

theorem mem_face (hP : IsLaw P) : P ∈ face P := by
  refine ⟨hP, fun z hz => ?_⟩
  exact le_antisymm (not_lt.mp (fun h => hz (mem_filter.mpr ⟨mem_univ _, h⟩))) (hP.1 z)

theorem compact_face (P : Table A B) : IsCompact (face P) := by
  have he : face P = {Q : Table A B | IsLaw Q} ∩
      ⋂ z, ⋂ (_ : z ∉ cells P), {Q : Table A B | Q z = 0} := by
    ext Q
    simp [face]
  rw [he]
  exact (isCompact_laws _).inter_right
    (isClosed_iInter fun z => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply z) continuous_const)

theorem continuous_entropy {Ω U : Type} [Fintype Ω] (f : Ω → U) :
    Continuous (fun μ : Ω → ℝ => entropy μ f) := by
  simp only [entropy, law_def]
  fun_prop

theorem continuous_objective : Continuous (objective (A := A) (B := B)) :=
  ((continuous_const.mul (continuous_entropy Prod.fst)).add
    (continuous_const.mul (continuous_entropy Prod.snd))).sub
      (continuous_const.mul (continuous_entropy id))

def point (P Q : Table A B) (z : cells P) := Q z.val + objective Q

def line (P : Table A B) (t : ℝ) (z : cells P) := P z.val + t

def hull (P : Table A B) := convexHull ℝ (point P '' face P)

theorem compact_hull (P : Table A B) : IsCompact (hull P) := by
  have hc : Continuous (point P) :=
    continuous_pi fun i => (continuous_apply i.val).add continuous_objective
  exact compact_convexHull ((compact_face P).image hc)

theorem exists_minimum (hP : IsLaw P) :
    ∃ t, line P t ∈ hull P ∧ ∀ u, line P u ∈ hull P → t ≤ u := by
  obtain ⟨z, hz⟩ := exists_pos_of_isLaw hP
  let i : cells P := ⟨z, mem_filter.mpr ⟨mem_univ _, hz⟩⟩
  let f := fun x : cells P → ℝ => x i - P z
  have hf : Continuous f := (continuous_apply i).sub continuous_const
  have hg : Continuous (fun x => line P (f x)) :=
    continuous_pi fun j => continuous_const.add hf
  let K := hull P ∩ {x | line P (f x) = x}
  have hc : IsCompact K := (compact_hull P).inter_right (isClosed_eq hg continuous_id)
  have he : ∀ t, f (line P t) = t := by intro t; simp [f, line, i]
  have hn : K.Nonempty :=
    ⟨line P (objective P), subset_convexHull ℝ _ ⟨P, mem_face hP, rfl⟩,
      congrArg (line P) (he _)⟩
  obtain ⟨x, ⟨hx, hx'⟩, h⟩ := hc.exists_isMinOn hn hf.continuousOn
  change line P (f x) = x at hx'
  refine ⟨f x, hx'.symm ▸ hx, fun u hu => ?_⟩
  have hh : line P u ∈ K := ⟨hu, congrArg (line P) (he _)⟩
  exact (h hh).trans_eq (he u)

theorem sum_face {Q : Table A B} (h : Q ∈ face P) : ∑ z : cells P, Q z.val = 1 := by
  rw [sum_coe_sort, sum_subset (subset_univ _) (fun z _ hz => h.2 z hz), h.1.2]

theorem recover_mean (hP : IsLaw P) {w : ι → ℝ} (hw : IsLaw w)
    {Q : ι → Table A B} (hq : ∀ i, Q i ∈ face P) {t : ℝ}
    (ht : ∑ i, w i • point P (Q i) = line P t) :
    (∀ z, ∑ i, w i * Q i z = P z) ∧ ∑ i, w i * objective (Q i) = t := by
  have he : ∀ z : cells P, (∑ i, w i * Q i z.val) +
      (∑ i, w i * objective (Q i)) = P z.val + t := by
    intro z
    have := congrFun ht z
    simpa [sum_apply, point, line, mul_add, sum_add_distrib] using this
  have hs := sum_congr (s₁ := univ) rfl (fun z _ => he z)
  rw [sum_add_distrib, sum_add_distrib, sum_comm] at hs
  simp only [← mul_sum, sum_face (hq _), sum_face (mem_face hP), mul_one, hw.2,
    sum_const, nsmul_eq_mul] at hs
  have hn : (Fintype.card (cells P) : ℝ) ≠ 0 := by
    obtain ⟨z, hz⟩ := exists_pos_of_isLaw hP
    have : Nonempty (cells P) := ⟨⟨z, mem_filter.mpr ⟨mem_univ _, hz⟩⟩⟩
    exact_mod_cast Fintype.card_ne_zero
  have heq : ∑ i, w i * objective (Q i) = t :=
    mul_left_cancel₀ hn (by simpa only [card_univ, add_right_inj] using hs)
  refine ⟨fun z => ?_, heq⟩
  by_cases hz : z ∈ cells P
  · exact add_right_cancel ((congrArg (fun x => (∑ i, w i * Q i z) + x) heq.symm).trans
      (he ⟨z, hz⟩))
  · simp [(mem_face hP).2 z hz, (hq _).2 z hz]

end Posterior

end B0184
