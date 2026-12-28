module

public import B0174.Lattice.DualBasis
public import B0174.Lattice.Scale
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

namespace B0174

open Finset Module B0041

noncomputable section

variable {r : ℕ}

def toEuclidean (z : Fin r → ℤ) : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (toReal z)

theorem toEuclidean_apply (z : Fin r → ℤ) (i : Fin r) : toEuclidean z i = z i := rfl

def toEuclideanHom : (Fin r → ℤ) →+ EuclideanSpace ℝ (Fin r) where
  toFun := toEuclidean
  map_zero' := by
    ext i
    simp [toEuclidean_apply]
  map_add' z w := by
    ext i
    simp [toEuclidean_apply]

theorem norm_le_sum_abs (x : EuclideanSpace ℝ (Fin r)) : ‖x‖ ≤ ∑ i, |x i| := by
  set b := EuclideanSpace.basisFun (Fin r) ℝ
  calc ‖x‖ = ‖∑ i, b.repr x i • b i‖ := by rw [b.sum_repr]
    _ ≤ ∑ i, ‖b.repr x i • b i‖ := norm_sum_le _ _
    _ = ∑ i, |x i| := by
      refine sum_congr rfl fun i _ => ?_
      rw [norm_smul, b.orthonormal.1 i, mul_one, EuclideanSpace.basisFun_repr, Real.norm_eq_abs]

theorem norm_toEuclidean_le (z : Fin r → ℤ) : ‖toEuclidean z‖ ≤ r * nrm z := by
  refine (norm_le_sum_abs _).trans ?_
  calc ∑ i, |toEuclidean z i| ≤ ∑ _i : Fin r, (nrm z : ℝ) := by
        refine sum_le_sum fun i _ => ?_
        rw [toEuclidean_apply, ← Int.cast_abs, Int.abs_eq_natAbs]
        exact_mod_cast natAbs_le_nrm z i
    _ = r * nrm z := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem abs_apply_le_norm (x : EuclideanSpace ℝ (Fin r)) (i : Fin r) : |x i| ≤ ‖x‖ := by
  have := PiLp.norm_apply_le x i
  rwa [Real.norm_eq_abs] at this

theorem exists_functionals (Λ : AddSubgroup (Fin r → ℤ))
    (hΛ : ∀ i, ∃ m : ℕ, 0 < m ∧ (m : ℤ) • (Pi.single i 1 : Fin r → ℤ) ∈ Λ) (q : ℕ)
    (b : Fin q → Fin r → ℤ) (V : Submodule ℝ (Fin r → ℝ))
    (hV : Submodule.span ℝ (Set.range fun k => toReal (b k)) = V) (β R' : ℕ)
    (hbΛ : ∀ k, b k ∈ Λ) (hb : ∀ k, nrm (b k) ≤ β)
    (hscale : ∀ l ∈ Λ, nrm l ≤ R' → toReal l ∈ V) (G : ℝ) (hG : 0 < G)
    (hGR : G + q * β ≤ R') :
    ∃ (p : ℕ) (φ : Fin p → (Fin r → ℤ) →+ ℝ), p ≤ r ∧ (∀ l ∈ Λ, ∀ k, ∃ n : ℤ, φ k l = n) ∧
      (∀ n : Fin p → ℤ, ∃ l ∈ Λ, ∀ k, φ k l = n k) ∧
      (∀ l ∈ Λ, (∀ k, φ k l = 0) → toReal l ∈ V) ∧ (∀ k j, φ j (b k) = 0) ∧
      ∀ k z, |φ k z| ≤ 2 ^ r * r.factorial * r * nrm z / G := by
  classical
  set E := EuclideanSpace ℝ (Fin r)
  let eqE : (Fin r → ℝ) ≃ₗ[ℝ] E := (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm
  have heqE : ∀ z, eqE (toReal z) = toEuclidean z := fun z => rfl
  set VE : Submodule ℝ E := V.map (eqE : (Fin r → ℝ) →ₗ[ℝ] E) with hVE
  set W : Submodule ℝ E := VEᗮ with hW
  set P := W.starProjection with hP
  have hPV : ∀ x ∈ VE, P x = 0 := fun x hx =>
    (Submodule.starProjection_apply_eq_zero_iff W).mpr (Submodule.le_orthogonal_orthogonal VE hx)
  have hWW : Wᗮ = VE := by
    rw [hW]
    exact Submodule.orthogonal_orthogonal VE
  have hsub : ∀ x, x - P x ∈ VE := by
    intro x
    have := Submodule.sub_starProjection_mem_orthogonal (K := W) x
    rw [hWW] at this
    exact this
  have hPW : ∀ x, P x ∈ W := fun x => Submodule.starProjection_apply_mem W x
  have hPself : ∀ x ∈ W, P x = x := fun x hx => Submodule.starProjection_eq_self_iff.mpr hx
  have hbV : ∀ k, toEuclidean (b k) ∈ VE := fun k => by
    rw [hVE, ← heqE]
    exact Submodule.mem_map_of_mem (hV ▸ Submodule.subset_span ⟨k, rfl⟩)
  let f : (Fin r → ℤ) →+ E := (P : E →ₗ[ℝ] E).toAddMonoidHom.comp toEuclideanHom
  have hf : ∀ z, f z = P (toEuclidean z) := fun z => rfl
  set L := Λ.map f with hL
  have hLW : ∀ y ∈ L, y ∈ W := by
    rintro y ⟨z, -, rfl⟩
    exact hPW _
  have hspan : Submodule.span ℝ (L : Set E) = W := by
    refine le_antisymm (Submodule.span_le.mpr hLW) fun w hw => ?_
    set bF := EuclideanSpace.basisFun (Fin r) ℝ
    have hwsum : w = ∑ i, w i • P (bF i) := by
      conv_lhs => rw [← hPself w hw, ← bF.sum_repr w]
      rw [map_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [map_smul, EuclideanSpace.basisFun_repr]
    rw [hwsum]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    obtain ⟨m, hm0, hmΛ⟩ := hΛ i
    have hte : toEuclidean (Pi.single i (1 : ℤ)) = bF i := by
      ext k
      rw [toEuclidean_apply, EuclideanSpace.basisFun_apply]
      rw [PiLp.single_apply, Pi.single_apply]
      split_ifs <;> simp
    have hfm : f ((m : ℤ) • Pi.single i 1) = (m : ℝ) • P (bF i) := by
      calc f ((m : ℤ) • Pi.single i 1) = (m : ℤ) • f (Pi.single i 1) := map_zsmul f _ _
        _ = (m : ℝ) • P (bF i) := by
          rw [hf, hte, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast]
    have hmem : f ((m : ℤ) • Pi.single i 1) ∈ Submodule.span ℝ (L : Set E) :=
      Submodule.subset_span ⟨_, hmΛ, rfl⟩
    rw [hfm] at hmem
    have hm : (m : ℝ) ≠ 0 := by exact_mod_cast hm0.ne'
    have := Submodule.smul_mem _ (m : ℝ)⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ hm, one_smul] at this
  have hgap : ∀ y ∈ L, y ≠ 0 → G ≤ ‖y‖ := by
    rintro y ⟨l, hl, rfl⟩ hy0
    by_contra hlt
    rw [not_le] at hlt
    have hx := hsub (toEuclidean l)
    rw [hVE] at hx
    obtain ⟨x, hxV, hxeq⟩ := Submodule.mem_map.mp hx
    rw [← hV] at hxV
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hxV
    set l' := l - ∑ k, ⌊c k⌋ • b k with hl'
    have hl'Λ : l' ∈ Λ := Λ.sub_mem hl (Λ.sum_mem fun k _ => Λ.zsmul_mem (hbΛ k) _)
    have hcoord : ∀ i, ((l' i : ℤ) : ℝ) =
        ∑ k, (c k - ⌊c k⌋) * (b k i : ℝ) + (P (toEuclidean l)) i := by
      intro i
      have h1 := congrArg (fun y : E => y i) hxeq
      change x i = (l i : ℝ) - (P (toEuclidean l)) i at h1
      have h1' : x i = (l i : ℝ) - (P (toEuclidean l)) i := h1
      have h2 := congrFun hc i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, toReal_apply] at h2
      have h3 : ((l' i : ℤ) : ℝ) = (l i : ℝ) - ∑ k, (⌊c k⌋ : ℝ) * (b k i : ℝ) := by
        simp [hl', Finset.sum_apply]
      rw [h3, sum_congr rfl fun k _ => sub_mul (c k) (⌊c k⌋ : ℝ) (b k i : ℝ), sum_sub_distrib,
        h2, h1']
      ring
    have hnrm : nrm l' ≤ R' := by
      rw [nrm_le_iff]
      intro i
      have hbound : |((l' i : ℤ) : ℝ)| < R' := by
        rw [hcoord i]
        have hP := abs_apply_le_norm (P (toEuclidean l)) i
        have hsum : |∑ k, (c k - ⌊c k⌋) * (b k i : ℝ)| ≤ q * β := by
          refine (abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ k, |(c k - ⌊c k⌋) * (b k i : ℝ)| ≤ ∑ _k : Fin q, (β : ℝ) := by
                refine sum_le_sum fun k _ => ?_
                rw [abs_mul]
                have hf0 : 0 ≤ c k - ⌊c k⌋ := by
                  have := Int.floor_le (c k)
                  linarith
                have hf1 : c k - ⌊c k⌋ < 1 := by
                  have := Int.lt_floor_add_one (c k)
                  linarith
                have hbi : |(b k i : ℝ)| ≤ β := by
                  rw [← Int.cast_abs, Int.abs_eq_natAbs]
                  exact_mod_cast (nrm_le_iff.mp (hb k)) i
                rw [abs_of_nonneg hf0]
                nlinarith [abs_nonneg (b k i : ℝ)]
            _ = q * β := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        calc |∑ k, (c k - ⌊c k⌋) * (b k i : ℝ) + (P (toEuclidean l)) i|
            ≤ |∑ k, (c k - ⌊c k⌋) * (b k i : ℝ)| + |(P (toEuclidean l)) i| := abs_add_le _ _
          _ < q * β + G := by
            have : ‖P (toEuclidean l)‖ = ‖f l‖ := rfl
            linarith
          _ ≤ R' := by linarith
      have : ((l' i).natAbs : ℝ) < R' := by
        rw [Nat.cast_natAbs, Int.cast_abs]
        exact hbound
      exact_mod_cast this.le
    have hEV : toEuclidean l' ∈ VE := by
      rw [hVE, ← heqE]
      exact Submodule.mem_map_of_mem (hscale l' hl'Λ hnrm)
    have h0 := hPV _ hEV
    have hPl : P (toEuclidean l') = P (toEuclidean l) := by
      have e : toEuclidean l' = toEuclidean l - ∑ k, ⌊c k⌋ • toEuclidean (b k) := by
        change toEuclideanHom l' = toEuclideanHom l - ∑ k, ⌊c k⌋ • toEuclideanHom (b k)
        rw [hl', map_sub, map_sum]
        simp only [map_zsmul]
      rw [e, map_sub, map_sum]
      simp only [map_zsmul, hPV _ (hbV _), zsmul_zero, sum_const_zero, sub_zero]
    apply hy0
    rw [hf, ← hPl, h0]
  obtain ⟨β', s, hβ'L, hδ, hrep, hint, hbd⟩ :=
    exists_dual_basis (finrank ℝ W) W rfl L G hG hLW hspan hgap
  have hp : finrank ℝ W ≤ r := by
    have := Submodule.finrank_le W
    rwa [finrank_euclideanSpace_fin] at this
  refine ⟨finrank ℝ W, fun k => (s k).toAddMonoidHom.comp f, hp, ?_, ?_, ?_, ?_, ?_⟩
  · intro l hl k
    exact hint (f l) (AddSubgroup.mem_map_of_mem _ hl) k
  · intro n
    have hy : ∑ k, n k • β' k ∈ L := L.sum_mem fun k _ => L.zsmul_mem (hβ'L k) _
    obtain ⟨l, hl, hly⟩ := AddSubgroup.mem_map.mp hy
    refine ⟨l, hl, fun j => ?_⟩
    show s j (f l) = n j
    rw [hly, map_sum]
    simp only [map_zsmul, hδ, smul_ite, smul_zero, zsmul_eq_mul, mul_one]
    rw [Finset.sum_ite_eq]
    simp
  · intro l hl hk
    have hfl : f l = 0 := by
      rw [hrep (f l) (AddSubgroup.mem_map_of_mem _ hl)]
      exact sum_eq_zero fun k _ => by
        rw [show s k (f l) = 0 from hk k, zero_smul]
    have hmem : toEuclidean l ∈ VE := by
      have := hsub (toEuclidean l)
      rwa [← hf, hfl, sub_zero] at this
    rw [hVE] at hmem
    obtain ⟨x, hxV, hxeq⟩ := Submodule.mem_map.mp hmem
    have : x = toReal l := eqE.injective (by rw [heqE]; exact hxeq)
    rwa [← this]
  · intro k j
    show s j (f (b k)) = 0
    rw [hf, hPV _ (hbV k), map_zero]
  · intro k z
    show |s k (f z)| ≤ 2 ^ r * r.factorial * r * nrm z / G
    refine (hbd k (f z)).trans ?_
    have h1 : ‖f z‖ ≤ r * nrm z := by
      rw [hf]
      exact (Submodule.norm_starProjection_apply_le W _).trans (norm_toEuclidean_le z)
    have h2 : (2 : ℝ) ^ finrank ℝ W * (finrank ℝ W).factorial ≤ 2 ^ r * r.factorial := by
      have e1 : (2 : ℝ) ^ finrank ℝ W ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) hp
      have e2 : ((finrank ℝ W).factorial : ℝ) ≤ r.factorial := by
        exact_mod_cast Nat.factorial_le hp
      exact mul_le_mul e1 e2 (by positivity) (by positivity)
    rw [div_le_div_iff_of_pos_right hG, mul_assoc (2 ^ r * (r.factorial : ℝ))]
    exact mul_le_mul h2 h1 (norm_nonneg _) (by positivity)

end

end B0174
