module

public import B0174.Block.Projection

@[expose] public section

namespace B0174

open Matrix Module Statements ComplexOrder

noncomputable section

section Identity

variable {s m : ℕ}

theorem sum_smul_blockProj (c : Fin s → ℂ) :
    ∑ i, c i • blockProj (m := m) i = diagonal fun k => c k.1 := by
  ext k l
  simp only [Matrix.sum_apply, Matrix.smul_apply, blockProj, diagonal_apply, smul_eq_mul]
  by_cases hkl : k = l
  · subst hkl
    simp
  · simp [hkl]

theorem hsSq_sub_diagonal {n : Type*} [Fintype n] [DecidableEq n] (P : Matrix n n ℂ)
    (d : n → ℂ) :
    hsSq (P - diagonal d) = hsSq P + ∑ k, (Complex.normSq (P k k - d k) -
      Complex.normSq (P k k)) := by
  unfold hsSq
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hrest : ∑ l ∈ Finset.univ.erase k, ‖(P - diagonal d) k l‖ ^ 2 =
      ∑ l ∈ Finset.univ.erase k, ‖P k l‖ ^ 2 := by
    refine Finset.sum_congr rfl fun l hl => ?_
    have hkl : k ≠ l := (Finset.ne_of_mem_erase hl).symm
    simp [diagonal_apply_ne _ hkl]
  rw [hrest]
  simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Complex.sq_norm]
  ring

theorem hsSq_sub_blockScalar (hm : 0 < m) (P : Matrix (Fin s × Fin m) (Fin s × Fin m) ℂ) :
    hsSq (P - ∑ i, ((∑ a, P (i, a) (i, a)) / m) • blockProj i) =
      hsSq P - ∑ i, Complex.normSq (∑ a, P (i, a) (i, a)) / m := by
  set x : Fin s → ℂ := fun i => ∑ a, P (i, a) (i, a) with hx
  rw [sum_smul_blockProj, hsSq_sub_diagonal]
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have key : ∀ i, ∑ a : Fin m, (Complex.normSq (P (i, a) (i, a) - x i / m) -
      Complex.normSq (P (i, a) (i, a))) = - (Complex.normSq (x i) / m) := by
    intro i
    have e1 : ∀ a : Fin m, Complex.normSq (P (i, a) (i, a) - x i / m) -
        Complex.normSq (P (i, a) (i, a)) =
        Complex.normSq (x i / m) - 2 * (P (i, a) (i, a) * (starRingEnd ℂ) (x i / m)).re := by
      intro a
      rw [Complex.normSq_sub]
      ring
    simp only [e1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    rw [← Complex.re_sum, ← Finset.sum_mul]
    have hxi : ∑ a, P (i, a) (i, a) = x i := rfl
    rw [hxi]
    set c := x i / m with hc
    have hxc : x i = (m : ℂ) * c := by rw [hc]; field_simp
    rw [hxc, Complex.normSq_mul, Complex.normSq_natCast, mul_assoc, Complex.mul_conj,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    field_simp
    ring
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_neg_distrib]
  ring

end Identity

section Commutator

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem finrank_map_of_unitary (B : Matrix n n ℂ) (hB1 : Bᴴ * B = 1)
    (U : Submodule ℂ (n → ℂ)) : finrank ℂ ↥(U.map B.mulVecLin) = finrank ℂ U := by
  refine finrank_map_of_injective _ (fun v w h => ?_) U
  have := congrArg (fun z => Bᴴ *ᵥ z) h
  simpa [Matrix.mulVec_mulVec, hB1] using this

theorem symDim_map_eq_two_mul_expansion (B : Matrix n n ℂ) (hB1 : Bᴴ * B = 1)
    (U : Submodule ℂ (n → ℂ)) :
    symDim (U.map B.mulVecLin) U = 2 * expansion B.mulVecLin U := by
  have h1 := finrank_map_of_unitary B hB1 U
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq U (U.map B.mulVecLin)
  have h3 := finrank_inf_le_left U (U.map B.mulVecLin)
  have h4 := Submodule.finrank_mono (le_sup_left : U ≤ U ⊔ U.map B.mulVecLin)
  unfold symDim expansion
  rw [inf_comm]
  omega

theorem range_mul_conjTranspose (B P : Matrix n n ℂ) (hB1 : Bᴴ * B = 1) :
    LinearMap.range (B * P * Bᴴ).mulVecLin = (LinearMap.range P.mulVecLin).map B.mulVecLin := by
  have hs : LinearMap.range Bᴴ.mulVecLin = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro v
    refine ⟨B *ᵥ v, ?_⟩
    simp [Matrix.mulVec_mulVec, hB1]
  rw [Matrix.mul_assoc, Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, LinearMap.range_comp,
    LinearMap.range_comp_of_range_eq_top _ hs]

theorem hsSq_comm_le (B P : Matrix n n ℂ) (hB1 : Bᴴ * B = 1) (hB2 : B * Bᴴ = 1) (hP : Pᴴ = P)
    (hP2 : P * P = P) :
    hsSq (B * P - P * B) ≤ 2 * expansion B.mulVecLin (LinearMap.range P.mulVecLin) := by
  set Q := B * P * Bᴴ with hQ
  have hQh : Qᴴ = Q := by
    simp [hQ, conjTranspose_mul, hP, Matrix.mul_assoc]
  have hQ2 : Q * Q = Q := by
    calc Q * Q = B * (P * (Bᴴ * B) * P) * Bᴴ := by simp only [hQ, Matrix.mul_assoc]
      _ = Q := by rw [hB1, Matrix.mul_one, hP2, hQ, Matrix.mul_assoc]
  have he : B * P - P * B = (Q - P) * B := by
    rw [Matrix.sub_mul, hQ, Matrix.mul_assoc, Matrix.mul_assoc, hB1, Matrix.mul_one]
  rw [he, hsSq_mul_unitary _ _ hB2]
  have h1 := hsSq_sub_le_rank Q P hQh hQ2 hP hP2
  have h2 := rank_sub_le_symDim Q P hQh hQ2 hP hP2
  rw [hQ, range_mul_conjTranspose B P hB1, symDim_map_eq_two_mul_expansion B hB1] at h2
  have h3 : ((Q - P).rank : ℝ) ≤ (2 * expansion B.mulVecLin (LinearMap.range P.mulVecLin) : ℕ) := by
    exact_mod_cast h2
  push_cast at h3
  linarith

theorem expansion_map_of_comm {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (B D : Module.End K V) (hD : Function.Injective D)
    (hBD : D * B = B * D) (W : Submodule K V) : expansion B (W.map D) = expansion B W := by
  unfold expansion
  have e : (W ⊔ W.map B).map D = W.map D ⊔ (W.map D).map B := by
    rw [Submodule.map_sup, ← Submodule.map_comp, ← Submodule.map_comp, ← Module.End.mul_eq_comp,
      ← Module.End.mul_eq_comp, hBD]
  rw [← e, finrank_map_of_injective D hD, finrank_map_of_injective D hD]

end Commutator

end

end B0174
