module

public import SelbergOrthogonality.FixedPoint.MasterOps
public import SelbergOrthogonality.FixedPoint.RealFix

@[expose] public section

noncomputable section

open Finset Real MeasureTheory Set Filter
open scoped ComplexConjugate
open Selberg.Interpolation

namespace Selberg.FixedPoint

theorem recFunctional_conj (d L e : ℕ) (ς : ℝ) (g : ℝ → ℂ) :
    recFunctional d L e ς (fun x => conj (g x)) = recFunctional d L e ς g := by
  unfold recFunctional
  have h : ∫ x in Ioi 0, (recV d L e ς x : ℂ) * conj (g x) =
      conj (∫ x in Ioi 0, (recV d L e ς x : ℂ) * g x) := by
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [map_mul, Complex.conj_ofReal]
  rw [h, Complex.conj_re]

theorem recFunctional_congr (d L e : ℕ) (ς : ℝ) {f g : ℝ → ℂ}
    (h : f =ᵐ[volume.restrict (Ioi 0)] g) : recFunctional d L e ς f = recFunctional d L e ς g := by
  unfold recFunctional
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

theorem Kc_star (D : Data) (CK : ℝ) (I : Idx) (z : Fin 2 → ℂ) :
    Kc D CK I (star z) = star (Kc D CK I z) := by
  unfold Kc
  rw [weightedSingle_apply, weightedSingle_apply]
  ext j r
  rw [lp.star_apply]
  by_cases h : j = I
  · subst h
    simp [lp.single_apply]
  · simp [lp.single_apply, h]

section Ops

variable {D : Data} {k : Idx → (Fin 2 → ℂ) →ₗ[ℝ] (ℝ → ℂ)} {CK : ℝ}

theorem Vc_star (hd : 3 ≤ D.d) (hL : 1 ≤ D.L) (hCK : 0 ≤ CK) {ς : ℝ} (hς : ς = 1 ∨ ς = -1)
    (hk : KHyp D k CK)
    (hks : ∀ I z, k I (star z) =ᵐ[volume.restrict (Ioi 0)] fun x => conj (k I z x))
    (ζ : Ell1 Idx (Fin 2 → ℂ)) : Vc D k CK ς (star ζ) = Vc D k CK ς ζ := by
  rw [Vc_apply hd hL hCK hς hk, Vc_apply hd hL hCK hς hk]
  refine tsum_congr fun I => ?_
  rw [lp.star_apply, recFunctional_congr _ _ _ _ (hks I _), recFunctional_conj]

theorem Evc_star (hd : 4 ≤ D.d) (hL : 1 ≤ D.L) (hCK : 0 ≤ CK) {CE : ℝ} (hCE : 0 ≤ CE)
    (hEB : EBound D CE) (hE : ELin D) (hk : KHyp D k CK)
    (hks : ∀ I z, k I (star z) =ᵐ[volume.restrict (Ioi 0)] fun x => conj (k I z x))
    (hEs : ∀ g, FinNorm constructionVarpi g → ∀ n : ℕ,
      D.E (fun x => conj (g x)) n = conj (D.E g n))
    (n : ℕ) (ζ : Ell1 Idx (Fin 2 → ℂ)) : Evc D k CK n (star ζ) = conj (Evc D k CK n ζ) := by
  obtain ⟨B, hB0, hB⟩ := ebound_at hL hCE hEB n
  have hφ := ephi_bound hd hL hCK hE hk n hB0 hB
  unfold Evc
  rw [sumMapOf_apply _ hφ, sumMapOf_apply _ hφ, Complex.conj_tsum]
  refine tsum_congr fun I => ?_
  rw [linOf_apply (elin hE hk n I), linOf_apply (elin hE hk n I), lp.star_apply,
    D.E_congr (hks I _), hEs _ (hk.finv I _) n, Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]

end Ops

end Selberg.FixedPoint
