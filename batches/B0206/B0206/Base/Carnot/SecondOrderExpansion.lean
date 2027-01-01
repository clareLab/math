module

public import B0206.Base.Carnot.HaarMeasure
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

namespace B0206.Base

open Finset

theorem rightNormedBracket_map_smul {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] :
    ∀ l : List (ℝ × 𝔤), rightNormedBracket (l.map fun p => p.1 • p.2) =
      (l.map Prod.fst).prod • rightNormedBracket (l.map Prod.snd)
  | [] => by simp [rightNormedBracket]
  | [p] => by simp [rightNormedBracket]
  | p :: q :: l => by
    show ⁅p.1 • p.2, rightNormedBracket ((q :: l).map fun p => p.1 • p.2)⁆ =
      (p.1 * ((q :: l).map Prod.fst).prod) • ⁅p.2, rightNormedBracket ((q :: l).map Prod.snd)⁆
    rw [rightNormedBracket_map_smul (q :: l), smul_lie, lie_smul, smul_smul]

theorem prod_dynkinWord {n m : ℕ} (s t : ℝ) (e : Fin n → Fin (m + 1) × Fin (m + 1)) :
    (dynkinWord s t e).prod = s ^ (∑ i, ((e i).1 : ℕ)) * t ^ (∑ i, ((e i).2 : ℕ)) := by
  simp [dynkinWord, List.prod_flatten, List.map_ofFn, Function.comp_def, List.prod_ofFn,
    List.prod_append, List.prod_replicate, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

theorem rightNormedBracket_dynkinWord_smul {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (s t : ℝ)
    (a b : 𝔤) {n m : ℕ} (e : Fin n → Fin (m + 1) × Fin (m + 1)) :
    rightNormedBracket (dynkinWord (s • a) (t • b) e) =
      (s ^ (∑ i, ((e i).1 : ℕ)) * t ^ (∑ i, ((e i).2 : ℕ))) •
        rightNormedBracket (dynkinWord a b e) := by
  have h1 : dynkinWord (s • a) (t • b) e =
      (dynkinWord (s, a) (t, b) e).map fun p => p.1 • p.2 := by
    rw [← dynkinWord_map]
  have h2 : (dynkinWord (s, a) (t, b) e).map Prod.snd = dynkinWord a b e := by
    rw [← dynkinWord_map]
  have h3 : (dynkinWord (s, a) (t, b) e).map Prod.fst = dynkinWord s t e := by
    rw [← dynkinWord_map]
  rw [h1, rightNormedBracket_map_smul, h2, h3, prod_dynkinWord]

theorem monomial_derivative_eq_zero {A B : ℕ} (h : 3 ≤ A + B) :
    ((A : ℝ) * 0 ^ (A - 1)) * ((B : ℝ) * 0 ^ (B - 1)) = 0 := by
  rcases le_or_gt 2 A with hA | hA
  · rw [show (0 : ℝ) ^ (A - 1) = 0 from zero_pow (by omega), mul_zero, zero_mul]
  · rw [show (0 : ℝ) ^ (B - 1) = 0 from zero_pow (by omega), mul_zero, mul_zero]

namespace Stratification

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] (σ : Stratification 𝔤)

noncomputable def dynkinCoefficient {n m : ℕ} (e : Fin (n + 1) → Fin (m + 1) × Fin (m + 1)) : ℝ :=
  (-1 : ℝ) ^ n / (((n : ℝ) + 1) * ((∑ i, (((e i).1 : ℕ) + (e i).2) : ℕ) : ℝ) *
    ((∏ i, (((e i).1 : ℕ).factorial * ((e i).2 : ℕ).factorial) : ℕ) : ℝ))

noncomputable def higherOrderPart (V W : CoordinateSpace 𝔤) (s t : ℝ) : CoordinateSpace 𝔤 :=
  coordinateEquiv 𝔤 (bchHigherOrderTerms σ.step (s • (coordinateEquiv 𝔤).symm V)
    (t • (coordinateEquiv 𝔤).symm W))

noncomputable def higherOrderTerm (V W : CoordinateSpace 𝔤) (a b : ℝ) {n : ℕ}
    (e : Fin (n + 1) → Fin (σ.step + 1) × Fin (σ.step + 1)) : CoordinateSpace 𝔤 :=
  if (∀ i, 0 < ((e i).1 : ℕ) + (e i).2) ∧ ∑ i, (((e i).1 : ℕ) + (e i).2) ≤ σ.step ∧
      3 ≤ ∑ i, (((e i).1 : ℕ) + (e i).2) then
    (dynkinCoefficient e * (a * b)) • coordinateEquiv 𝔤 (rightNormedBracket
      (dynkinWord ((coordinateEquiv 𝔤).symm V) ((coordinateEquiv 𝔤).symm W) e))
  else 0

theorem higherOrderPart_eq (V W : CoordinateSpace 𝔤) (s t : ℝ) : σ.higherOrderPart V W s t =
    ∑ n ∈ range σ.step, ∑ e : Fin (n + 1) → Fin (σ.step + 1) × Fin (σ.step + 1),
      σ.higherOrderTerm V W (s ^ (∑ i, ((e i).1 : ℕ))) (t ^ (∑ i, ((e i).2 : ℕ))) e := by
  simp only [higherOrderPart, bchHigherOrderTerms, map_sum, higherOrderTerm]
  refine sum_congr rfl fun n _ => sum_congr rfl fun e _ => ?_
  split_ifs
  · rw [rightNormedBracket_dynkinWord_smul, smul_smul, map_smul]
    rfl
  · exact map_zero _

noncomputable def higherOrderPartDeriv (V W : CoordinateSpace 𝔤) (s : ℝ) : CoordinateSpace 𝔤 :=
  ∑ n ∈ range σ.step, ∑ e : Fin (n + 1) → Fin (σ.step + 1) × Fin (σ.step + 1),
    σ.higherOrderTerm V W (s ^ (∑ i, ((e i).1 : ℕ)))
      (((∑ i, ((e i).2 : ℕ) : ℕ) : ℝ) * 0 ^ ((∑ i, ((e i).2 : ℕ)) - 1)) e

theorem hasDerivAt_higherOrderTerm (V W : CoordinateSpace 𝔤) {n : ℕ}
    (e : Fin (n + 1) → Fin (σ.step + 1) × Fin (σ.step + 1)) {f : ℝ → ℝ} {f' : ℝ} {x : ℝ}
    (hf : HasDerivAt f f' x) (c : ℝ) :
    HasDerivAt (fun y => σ.higherOrderTerm V W c (f y) e) (σ.higherOrderTerm V W c f' e) x := by
  unfold higherOrderTerm
  split_ifs
  · exact ((hf.const_mul c).const_mul _).smul_const _
  · exact hasDerivAt_const _ _

theorem hasDerivAt_higherOrderTerm_fst (V W : CoordinateSpace 𝔤) {n : ℕ}
    (e : Fin (n + 1) → Fin (σ.step + 1) × Fin (σ.step + 1)) {f : ℝ → ℝ} {f' : ℝ} {x : ℝ}
    (hf : HasDerivAt f f' x) (c : ℝ) :
    HasDerivAt (fun y => σ.higherOrderTerm V W (f y) c e) (σ.higherOrderTerm V W f' c e) x := by
  unfold higherOrderTerm
  split_ifs
  · exact ((hf.mul_const c).const_mul _).smul_const _
  · exact hasDerivAt_const _ _

theorem hasDerivAt_higherOrderPart_snd (V W : CoordinateSpace 𝔤) (s : ℝ) :
    HasDerivAt (fun t => σ.higherOrderPart V W s t) (σ.higherOrderPartDeriv V W s) 0 := by
  simp only [σ.higherOrderPart_eq, higherOrderPartDeriv]
  exact HasDerivAt.fun_sum fun n _ => HasDerivAt.fun_sum fun e _ =>
    σ.hasDerivAt_higherOrderTerm V W e (hasDerivAt_pow _ (0 : ℝ)) _

theorem hasDerivAt_higherOrderPartDeriv (V W : CoordinateSpace 𝔤) :
    HasDerivAt (fun s => σ.higherOrderPartDeriv V W s) 0 0 := by
  have h : HasDerivAt (fun s => σ.higherOrderPartDeriv V W s)
      (∑ n ∈ range σ.step, ∑ e : Fin (n + 1) → Fin (σ.step + 1) × Fin (σ.step + 1),
        σ.higherOrderTerm V W (((∑ i, ((e i).1 : ℕ) : ℕ) : ℝ) * 0 ^ ((∑ i, ((e i).1 : ℕ)) - 1))
          (((∑ i, ((e i).2 : ℕ) : ℕ) : ℝ) * 0 ^ ((∑ i, ((e i).2 : ℕ)) - 1)) e) 0 := by
    unfold higherOrderPartDeriv
    exact HasDerivAt.fun_sum fun n _ => HasDerivAt.fun_sum fun e _ =>
      σ.hasDerivAt_higherOrderTerm_fst V W e (hasDerivAt_pow _ (0 : ℝ)) _
  convert h using 1
  symm
  refine Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun e _ => ?_
  unfold higherOrderTerm
  split_ifs with hc
  · have h3 : 3 ≤ ∑ i, ((e i).1 : ℕ) + ∑ i, ((e i).2 : ℕ) := by
      rw [← Finset.sum_add_distrib]; exact hc.2.2
    rw [monomial_derivative_eq_zero h3, mul_zero, zero_smul]
  · rfl

variable (h2 : 2 ≤ σ.step)
include h2

theorem coordinateMul_smul_smul (V W : CoordinateSpace 𝔤) (s t : ℝ) :
    σ.coordinateMul (s • V) (t • W) = s • V + t • W +
      ((1 / 2 : ℝ) * (s * t)) • coordinateBracket 𝔤 V W + σ.higherOrderPart V W s t := by
  have hb := bchProduct_eq_add_bchHigherOrderTerms h2 (s • (coordinateEquiv 𝔤).symm V)
    (t • (coordinateEquiv 𝔤).symm W)
  have hl : coordinateEquiv 𝔤 ⁅s • (coordinateEquiv 𝔤).symm V, t • (coordinateEquiv 𝔤).symm W⁆ =
      (s * t) • coordinateBracket 𝔤 V W := by
    rw [smul_lie, lie_smul, smul_smul, map_smul, coordinateEquiv_lie,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rw [higherOrderPart, coordinateMul, map_smul, map_smul, hb, map_add, map_add, map_add,
    map_smul, map_smul, map_smul, hl, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, smul_smul]

theorem hasDerivAt_coordinateMul_smul_snd (V W : CoordinateSpace 𝔤) (s : ℝ) :
    HasDerivAt (fun t : ℝ => σ.coordinateMul (s • V) (t • W))
      (W + ((1 / 2 : ℝ) * s) • coordinateBracket 𝔤 V W + σ.higherOrderPartDeriv V W s) 0 := by
  have hf : HasDerivAt (fun t : ℝ => t • W) W 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const W
  have h := (((hasDerivAt_const (0 : ℝ) (s • V)).add hf).add
    ((((hasDerivAt_id (0 : ℝ)).const_mul s).const_mul (1 / 2 : ℝ)).smul_const
      (coordinateBracket 𝔤 V W))).add (σ.hasDerivAt_higherOrderPart_snd V W s)
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t =>
    σ.coordinateMul_smul_smul h2 V W s t)).congr_deriv ?_
  simp

theorem leftTranslationDeriv_smul_apply (V W : CoordinateSpace 𝔤) (s : ℝ) :
    σ.leftTranslationDeriv (s • V, 0) W =
      W + ((1 / 2 : ℝ) * s) • coordinateBracket 𝔤 V W + σ.higherOrderPartDeriv V W s := by
  have hf : HasDerivAt (fun t : ℝ => t • W) W 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const W
  have h1 := (σ.hasFDerivAt_coordinateMul_left (s • V) 0).comp_hasDerivAt_of_eq 0 hf (by simp)
  exact h1.unique (σ.hasDerivAt_coordinateMul_smul_snd h2 V W s)

theorem hasDerivAt_leftTranslationDeriv_smul (V W : CoordinateSpace 𝔤) :
    HasDerivAt (fun s : ℝ => σ.leftTranslationDeriv (s • V, 0) W)
      ((1 / 2 : ℝ) • coordinateBracket 𝔤 V W) 0 := by
  have h := ((hasDerivAt_const (0 : ℝ) W).add
    ((((hasDerivAt_id (0 : ℝ)).const_mul (1 / 2 : ℝ))).smul_const
      (coordinateBracket 𝔤 V W))).add (σ.hasDerivAt_higherOrderPartDeriv V W)
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s =>
    σ.leftTranslationDeriv_smul_apply h2 V W s)).congr_deriv ?_
  simp

end Stratification

end B0206.Base
