module

public import B0189.MagicSquare.Compression
public import B0189.MagicSquare.Partition

@[expose] public section

noncomputable section

namespace B0189.MagicSquare

open Matrix Statements
open scoped ComplexOrder Kronecker

theorem copies_disjoint {x y : SquareCopy} (h : ¬ compatible x y) :
    pairing x.1 y.1 = 0 ∨ projection x * projection y = 0 := by
  by_cases he : x.1 = y.1
  · right
    obtain ⟨s, i⟩ := x
    obtain ⟨t, j⟩ := y
    change s = t at he
    subst t
    have hij : i ≠ j := by
      rintro rfl
      exact h (Or.inl rfl)
    rw [projection_mul, ite_eq_right hij]
  left
  by_contra hn
  apply h
  refine Or.inr ⟨?_, fun u => hn (pairing_disagreement u), fun u => ?_⟩
  · intro hab
    apply hn
    obtain ⟨⟨a, i⟩, k⟩ := x
    obtain ⟨⟨b, j⟩, l⟩ := y
    change a = b at hab
    subst b
    exact pairing_context a i j (fun e => he (Prod.ext rfl e))
  · exact hn ((pairing_symm _ _).trans (pairing_disagreement u))

def tensorRay (x : SquareCopy) := ray x.1 ⊗ₖ projection x

def tensorCenter := center ⊗ₖ (1 : Auxiliary)

theorem tensorCenter_positive : tensorCenter.PosDef := center_positive.kronecker PosDef.one

theorem tensorRay_positive (x : SquareCopy) : (tensorRay x).PosSemidef :=
  (ray_positive x.1).kronecker (projection_positive x)

theorem tensorRay_le (x : SquareCopy) : (tensorCenter - tensorRay x).PosSemidef := by
  have he : tensorCenter - tensorRay x =
      (center - ray x.1) ⊗ₖ (1 : Auxiliary) + ray x.1 ⊗ₖ (1 - projection x) := by
    rw [sub_eq_iff_eq_add, add_assoc, tensorRay, ← kronecker_add, sub_add_cancel,
      ← add_kronecker, sub_add_cancel]
    rfl
  rw [he]
  exact ((ray_le _).kronecker PosSemidef.one).add
    ((ray_positive _).kronecker (projection_le _))

theorem tensorRay_disjoint (x y : SquareCopy) (h : ¬ compatible x y) :
    tensorRay x * tensorRay y = 0 := by
  rw [tensorRay, tensorRay, ← mul_kronecker_mul]
  rcases copies_disjoint h with h | h
  · rw [ray_orthogonal h, zero_kronecker]
  · rw [h, kronecker_zero]

theorem tensorRay_bound (x : SquareCopy) :
    tensorCenter.trace.re ≤ 215940 / 899 * (tensorRay x).trace.re := by
  rw [tensorCenter, tensorRay, trace_kronecker, trace_kronecker, center_trace,
    trace_one, projection_trace, Fintype.card_fin]
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero,
    sub_zero, ray_trace]
  have hs : (size : ℝ) = squareMultiplicity x.1 * (blocks x.1 : ℝ) := by
    exact_mod_cast (size_eq x.1).symm
  have hm : (squareMultiplicity x.1 : ℝ) * ((62 - overlap x.1 : ℕ) : ℝ) ≤ 3660 := by
    exact_mod_cast weighted_multiplicity x.1
  have hp : (0 : ℝ) < (62 - overlap x.1 : ℕ) := by
    exact_mod_cast Nat.sub_pos_of_lt (overlap_lt x.1)
  rw [hs]
  norm_num
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) (blocks x.1))]

theorem graph_radius : petzRenyiRadius 2 graph ≤ 215940 / 899 := by
  have hr : powerTraceValues 1 graph.rel = powerTraceValues 1 compatible := by
    apply powerTraceValues_congr (Fintype.equivFin SquareCopy)
    intro a b
    let e := Fintype.equivFin SquareCopy
    change compatible (e.symm (e a)) (e.symm (e b)) ↔ compatible a b
    rw [e.symm_apply_apply, e.symm_apply_apply]
  rw [petzRenyiRadius_eq_sInf_powerTraceValues (by norm_num : (1 : ℝ) < 2),
    show ((2 : ℝ) - 1)⁻¹ = 1 by norm_num, hr]
  apply csInf_le (powerTraceValues_bddBelow _ _)
  let : Nonempty (Fin size) := ⟨⟨0, by decide⟩⟩
  refine mem_powerTraceValues_of_witness (by norm_num) tensorCenter tensorRay
    tensorCenter_positive (fun x => ⟨tensorRay_positive x, tensorRay_le x⟩)
    tensorRay_disjoint fun x => ?_
  rw [cfc_rpow_one_eq tensorCenter_positive.1,
    cfc_rpow_one_eq (tensorRay_positive x).1]
  exact tensorRay_bound x

end B0189.MagicSquare

end
