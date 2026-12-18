module

public import B0016.Info.Mutual
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Jensen

@[expose] public section

namespace B0016

open B0016.Statements Real Set

noncomputable def binQuad (p : ℝ) : ℝ := binEntropy p + 2 * (p - 1 / 2) ^ 2

noncomputable def binQuadDeriv (p : ℝ) : ℝ := log (1 - p) - log p + 4 * (p - 1 / 2)

noncomputable def binQuadDeriv2 (p : ℝ) : ℝ := -1 / (1 - p) - 1 / p + 4

theorem concaveOn_binQuad : ConcaveOn ℝ (Icc 0 1) binQuad := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1) (f' := binQuadDeriv)
    (f'' := binQuadDeriv2) (by unfold binQuad; fun_prop) ?_ ?_ ?_
  · intro p hp
    rw [interior_Icc] at hp
    have hh := Real.hasDerivAt_binEntropy hp.1.ne' hp.2.ne
    have hs := (((hasDerivAt_id' p).sub_const (1 / 2 : ℝ)).pow 2).const_mul 2
    apply HasDerivAt.hasDerivWithinAt
    unfold binQuad binQuadDeriv
    convert hh.add hs using 1
    norm_num
    ring
  · intro p hp
    rw [interior_Icc] at hp
    have h1 := ((hasDerivAt_id' p).const_sub 1).log (sub_pos.mpr hp.2).ne'
    have h2 := (hasDerivAt_id' p).log hp.1.ne'
    have h3 := ((hasDerivAt_id' p).sub_const (1 / 2 : ℝ)).const_mul 4
    apply HasDerivAt.hasDerivWithinAt
    unfold binQuadDeriv binQuadDeriv2
    convert (h1.sub h2).add h3 using 1
    norm_num
  · intro p hp
    rw [interior_Icc] at hp
    have hp' := hp.1
    have h1 := sub_pos.mpr hp.2
    unfold binQuadDeriv2
    field_simp
    nlinarith [sq_nonneg (2 * p - 1)]

theorem sq_le_log_two_sub_binEntropy (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    2 * (p - 1 / 2) ^ 2 ≤ log 2 - binEntropy p := by
  have hc := concaveOn_binQuad.2 hp (show 1 - p ∈ Icc (0 : ℝ) 1 from
    ⟨sub_nonneg.mpr hp.2, sub_le_self _ hp.1⟩)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    show (1 : ℝ) / 2 * p + 1 / 2 * (1 - p) = 2⁻¹ by ring] at hc
  unfold binQuad at hc
  rw [Real.binEntropy_one_sub, Real.binEntropy_two_inv] at hc
  norm_num at hc
  nlinarith

variable {β : Type} [Fintype β]

theorem entropy_bool {r : Bool → ℝ} (h : r true + r false = 1) (b : Bool) :
    entropy r = binEntropy (r b) / log 2 := by
  rw [entropy_eq_sum_div, Fintype.sum_bool]
  congr 1
  have hf : r false = 1 - r true := by linarith
  have ht : r true = 1 - r false := by linarith
  cases b
  · rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← ht, add_comm]
  · rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← hf]

theorem success_mem_Icc {p : Bool × β → ℝ} (h : IsDistr p) (g : β → Bool) :
    ∑ y, p (g y, y) ∈ Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun y _ => h.1 _, ?_⟩
  rw [← h.marg₂.2]
  exact Finset.sum_le_sum fun y _ =>
    Finset.single_le_sum (f := fun a => p (a, y)) (fun a _ => h.1 _) (Finset.mem_univ _)

theorem condEnt_bool_le {p : Bool × β → ℝ} (h : IsDistr p) (g : β → Bool) :
    condEnt p ≤ binEntropy (∑ y, p (g y, y)) / log 2 := by
  rw [condEnt_eq_sum h.1]
  have hm : ∀ y, marg₂ p y = p (true, y) + p (false, y) := fun y => Fintype.sum_bool _
  have hle : ∀ y, p (g y, y) ≤ marg₂ p y := fun y =>
    Finset.single_le_sum (f := fun a => p (a, y)) (fun a _ => h.1 _) (Finset.mem_univ _)
  have hterm : ∀ y, marg₂ p y * entropy (fun a => p (a, y) / marg₂ p y) =
      (marg₂ p y * binEntropy (p (g y, y) / marg₂ p y)) / log 2 := by
    intro y
    rcases (h.marg₂.1 y).eq_or_lt with h0 | h0
    · rw [← h0]
      simp
    · have hsum : p (true, y) / marg₂ p y + p (false, y) / marg₂ p y = 1 := by
        rw [← add_div, ← hm, div_self h0.ne']
      rw [entropy_bool (r := fun a => p (a, y) / marg₂ p y) hsum (g y), mul_div_assoc]
  rw [Finset.sum_congr rfl fun y _ => hterm y, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ log_two_pos'.le
  have hJ := (Real.strictConcave_binEntropy.concaveOn).le_map_sum (t := Finset.univ)
    (w := marg₂ p) (p := fun y => p (g y, y) / marg₂ p y) (fun y _ => h.marg₂.1 y) h.marg₂.2
    (fun y _ => ⟨div_nonneg (h.1 _) (h.marg₂.1 y), div_le_one_of_le₀ (hle y) (h.marg₂.1 y)⟩)
  simp only [smul_eq_mul] at hJ
  have hs : ∑ y, marg₂ p y * (p (g y, y) / marg₂ p y) = ∑ y, p (g y, y) := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rcases (h.marg₂.1 y).eq_or_lt with h0 | h0
    · have hzr : p (g y, y) = 0 := le_antisymm (by linarith [hle y]) (h.1 _)
      simp [hzr]
    · have := h0.ne'
      field_simp
  rwa [hs] at hJ

theorem entropy_marg₁_half {p : Bool × β → ℝ} (hB : ∀ b, marg₁ p b = 1 / 2) :
    entropy (marg₁ p) = 1 := by
  rw [entropy_eq_sum_div, Fintype.sum_bool, hB, hB]
  have e : negMulLog (1 / 2 : ℝ) = log 2 / 2 := by
    simp only [Real.negMulLog_def, one_div, Real.log_inv]
    ring
  rw [e, show log 2 / 2 + log 2 / 2 = log 2 by ring, div_self log_two_pos'.ne']

theorem bit_mi_ge {p : Bool × β → ℝ} (h : IsDistr p) (hB : ∀ b, marg₁ p b = 1 / 2)
    (g : β → Bool) :
    (2 / log 2) * ((∑ y, p (g y, y)) - 1 / 2) ^ 2 ≤ 1 - binEntropy (∑ y, p (g y, y)) / log 2 ∧
      1 - binEntropy (∑ y, p (g y, y)) / log 2 ≤ mi p := by
  have hl := log_two_pos'
  refine ⟨?_, ?_⟩
  · have hq := sq_le_log_two_sub_binEntropy _ (success_mem_Icc h g)
    have e1 : (2 / log 2) * ((∑ y, p (g y, y)) - 1 / 2) ^ 2 =
        (2 * ((∑ y, p (g y, y)) - 1 / 2) ^ 2) / log 2 := by ring
    have e2 : 1 - binEntropy (∑ y, p (g y, y)) / log 2 =
        (log 2 - binEntropy (∑ y, p (g y, y))) / log 2 := by
      rw [sub_div, div_self hl.ne']
    rw [e1, e2]
    exact div_le_div_of_nonneg_right hq hl.le
  · rw [mi_eq_sub_condEnt, entropy_marg₁_half hB]
    linarith [condEnt_bool_le h g]

theorem bit_mi_ge_sq {p : Bool × β → ℝ} (h : IsDistr p) (hB : ∀ b, marg₁ p b = 1 / 2)
    (g : β → Bool) : (2 / log 2) * ((∑ y, p (g y, y)) - 1 / 2) ^ 2 ≤ mi p :=
  (bit_mi_ge h hB g).1.trans (bit_mi_ge h hB g).2

end B0016
