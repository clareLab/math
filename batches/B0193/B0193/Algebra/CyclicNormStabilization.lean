module

public import B0193.Algebra.CyclicNormImage
public import B0193.Algebra.ProjectionKernel
import Mathlib.NumberTheory.Padics.RingHoms

public section

namespace B0193

open Submodule

theorem cyclic_norm_stabilization : Statements.CyclicNormStabilization := by
  intro p B m hp M _ _ _ J h I P hf hg hc hm hh hs
  let R := Series p 1
  let g : Module.End R J := h.restrict hs
  have he (k : ℕ) (x : J) : ((g ^ k) x).val = (h ^ k) x.val := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ']
      exact congrArg h ih
  have hpow : g ^ (p ^ (m + 1)) = 1 := by
    ext x
    rw [he, hh]
    rfl
  have hj : (p : R) ∈ Ring.jacobson R := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, IsLocalRing.mem_maximalIdeal]
    change ¬ IsUnit (p : Series p 1)
    rw [MvPowerSeries.isUnit_iff_constantCoeff, map_natCast]
    exact PadicInt.p_nonunit
  obtain ⟨hq, hcard⟩ := card_quotient_smul J I
  have hb : Nat.card (J ⧸ multiples p R J) ≤ p ^ B :=
    Nat.le_of_mul_le_mul_right (hcard.le.trans hc) Nat.card_pos
  have : Module.Finite R J := .of_fg (IsNoetherian.noetherian _)
  let Q := ∑ j ∈ Finset.range p, g ^ (p ^ m * j)
  have hr : LinearMap.range Q = multiples p R J :=
    cyclic_norm_image p B m R J g hj hq hb hm hpow
  have heq : J.subtype.comp Q = P.comp J.subtype := by
    ext x
    simp only [LinearMap.comp_apply, Q, P, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ => he _ x
  have hu : J.map P = I • J := by
    have ha := congrArg LinearMap.range heq
    rw [LinearMap.range_comp, LinearMap.range_comp, hr, range_subtype] at ha
    unfold multiples at ha
    rw [map_smul'', Submodule.map_top, range_subtype] at ha
    exact ha.symm
  have hl : I • J ≤ LinearMap.range P := by
    rw [← hu]
    rintro _ ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  refine ⟨hu, ?_⟩
  rw [sup_eq_right.mpr hl, sup_eq_right.mpr (Submodule.smul_le_right.trans hl)]

end B0193
