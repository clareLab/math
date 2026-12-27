module

public import B0105.Gowers.Inverse
public import B0105.Multilinear.PartitionRank

@[expose] public section

namespace B0105

open B0055 B0055.Statements
open B0057 hiding toCircle toCircle_add toCircle_zero toCircleHom toCircleHom_apply
  mixedDiff_comp_add
  mixedDiff_comp_hom mixedDiff_single cubeDiff_eq_mixedDiff

open Finset Module
open scoped BigOperators

noncomputable section

theorem gowersNormRankBound_of_polynomialPartitionRankBound
    (hM : PolynomialPartitionRankBound) : Statements.GowersNormRankBound := by
  intro d
  obtain ⟨C, hC⟩ := hM d
  obtain ⟨C', hC'⟩ := nonclassicalPolynomialRank d
  refine ⟨C' * (1 + C) ^ C' + C * C', fun p hp n r P hP hnorm => ?_⟩
  classical
  have hml := isMultilinearOn_topForm (p := p) hP (Nat.succ_pos d)
  let T : (Fin (d + 1) → Fin n → ZMod p) →ₘₗ[ZMod p] ZMod p :=
    { toFun := topForm p P (d + 1)
      map_update_add' := fun h i a b => by
        convert hml.map_add h i (mem_univ i) a b
      map_update_smul' := fun h i c a => by
        rw [smul_eq_mul]
        convert hml.map_smul h i (mem_univ i) c a }
  have hT : ∀ h x, cubeDiff P h x = toCircle p (T h) := fun h x =>
    (toCircle_topForm hP (Nat.succ_pos d) h x).symm
  have hcount := gowersAvg_eq_card P T hT
  set Z := univ.filter fun h' : Fin d → Fin n → ZMod p => ∀ y, T (Fin.snoc h' y) = 0
  have hV : (Fintype.card (Fin n → ZMod p) : ℝ) ^ d = (p : ℝ) ^ (n * d) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    rw [pow_mul]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hVpos : (0 : ℝ) < (p : ℝ) ^ (n * d) := by positivity
  have hrpos : (0 : ℝ) < (p : ℝ) ^ r := by positivity
  have h1 : ((p : ℝ) ^ r)⁻¹ * (p : ℝ) ^ (n * d) ≤ Z.card := by
    rw [hcount, norm_div, Complex.norm_natCast, norm_pow, Complex.norm_natCast, hV] at hnorm
    rwa [le_div_iff₀ hVpos] at hnorm
  have h2 : (p : ℝ) ^ (n * d) ≤ (p : ℝ) ^ r * Z.card := by
    have h3 := mul_le_mul_of_nonneg_left h1 hrpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hrpos.ne', one_mul] at h3
  have hZ : Nat.card {h : Fin d → Fin n → ZMod p //
      ∀ y, T (Fin.snoc (α := fun _ => Fin n → ZMod p) h y) = 0} = Z.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hrank := hC (ZMod p) (Fin n → ZMod p) r T (by
    rw [hZ]
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [← pow_mul]
    exact_mod_cast h2)
  obtain ⟨m, Q, F, hm, hQ, hPQ⟩ := hC' p n (C * (1 + r) ^ C) P (⇑T) hp.out hP hrank hT
  exact ⟨m, Q, F, hm.trans (polyBound_comp (a := C * (1 + r) ^ C) (r := r) (C₁ := C)
    (C₂ := C') le_rfl), hQ, hPQ⟩

end

end B0105
