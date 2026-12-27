module

public import B0151.Game.FinDim
public import B0151.Game.Measurement
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

open scoped Kronecker Matrix ComplexOrder

namespace B0151

open B0040 B0064 Matrix

section Representation

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

noncomputable def matrixHom (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] :
    (W →L[ℂ] W) →+* Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ :=
  (LinearMap.toMatrixAlgEquiv (stdOrthonormalBasis ℂ W).toBasis).toRingEquiv.toRingHom.comp
    ContinuousLinearMap.toLinearMapRingHom

theorem matrixHom_apply (T : W →L[ℂ] W) :
    matrixHom W T = LinearMap.toMatrix (stdOrthonormalBasis ℂ W).toBasis
      (stdOrthonormalBasis ℂ W).toBasis (T : W →ₗ[ℂ] W) := rfl

theorem matrixHom_star [CompleteSpace W] (T : W →L[ℂ] W) :
    matrixHom W (star T) = (matrixHom W T)ᴴ := by
  rw [matrixHom_apply, matrixHom_apply, ContinuousLinearMap.star_eq_adjoint,
    ← ContinuousLinearMap.adjoint_toLinearMap,
    LinearMap.toMatrix_adjoint (stdOrthonormalBasis ℂ W) (stdOrthonormalBasis ℂ W)]

theorem matrixHom_smul_one (c : ℂ) : matrixHom W (c • 1) = c • 1 := by
  rw [matrixHom_apply, show ((c • (1 : W →L[ℂ] W) : W →L[ℂ] W) : W →ₗ[ℂ] W) =
    c • (1 : W →ₗ[ℂ] W) from rfl, LinearEquiv.map_smul, LinearMap.toMatrix_one]

end Representation

theorem posSemidef_of_isStarProjection {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ}
    (h : IsStarProjection P) : P.PosSemidef := by
  have e : P = Pᴴ * P := by
    rw [← star_eq_conjTranspose, h.isSelfAdjoint.star_eq, h.isIdempotentElem.eq]
  rw [e]
  exact posSemidef_conjTranspose_mul_self P

theorem isStarProjection_transpose {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ}
    (h : IsStarProjection P) : IsStarProjection Pᵀ where
  isIdempotentElem := by
    show Pᵀ * Pᵀ = Pᵀ
    rw [← transpose_mul, h.isIdempotentElem.eq]
  isSelfAdjoint := by
    ext i j
    have e := congrFun (congrFun h.isSelfAdjoint.star_eq j) i
    simp only [star_apply, transpose_apply] at e ⊢
    exact e

namespace Instance

variable {m : ℕ} (X : Instance m)

theorem holds_commute {G : Type*} [Group G] {Y : X.vars → G} {j : G} {c : Constraint m}
    (h : c ∈ X) (hh : (X.toLinCons c h).Holds Y j) (x : ℕ) (hx : x ∈ c.vars) (y : ℕ)
    (hy : y ∈ c.vars) : Commute (Y ⟨x, mem_vars h hx⟩) (Y ⟨y, mem_vars h hy⟩) := by
  cases c with
  | zero x₀ =>
    simp only [Constraint.vars, List.mem_singleton] at hx hy
    subst hx
    subst hy
    exact Commute.refl _
  | tri x₀ y₀ z₀ b =>
    obtain ⟨h1, h2, h3, -⟩ := (LinCons.holds_tri _ _ _ _ _ _).mp hh
    simp only [Constraint.vars, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first
      | exact Commute.refl _
      | exact h1
      | exact h2
      | exact h3
      | exact h1.symm
      | exact h2.symm
      | exact h3.symm

theorem holds_tri_prod {G : Type*} [Group G] {Y : X.vars → G} {j : G} {x y z : ℕ} {b : Fin m}
    (h : Constraint.tri x y z b ∈ X) (hh : (X.toLinCons _ h).Holds Y j) :
    Y ⟨x, mem_vars h (by simp [Constraint.vars])⟩ *
      Y ⟨y, mem_vars h (by simp [Constraint.vars])⟩ *
      Y ⟨z, mem_vars h (by simp [Constraint.vars])⟩ = j ^ (b : ℕ) := by
  have e := ((LinCons.holds_tri _ _ _ _ _ _).mp hh).2.2.2
  rwa [ZMod.val_natCast, Nat.mod_eq_of_lt b.isLt] at e

theorem hasPerfectMaxEntangledStrategy (hm : 0 < m) (h : X.toLin.HasFinOpSol) :
    HasPerfectMaxEntangledStrategy X := by
  obtain ⟨W, _, _, _, _, _, Y, hY1, hY2⟩ := h
  set d := Module.finrank ℂ W
  have hd : 0 < d := Module.finrank_pos
  let M : X.vars → Matrix (Fin d) (Fin d) ℂ := fun v => matrixHom W (Y v : W →L[ℂ] W)
  let u : ℕ → Matrix (Fin d) (Fin d) ℂ := fun x => if hx : x ∈ X.vars then M ⟨x, hx⟩ else 1
  have hu_mem : ∀ x (hx : x ∈ X.vars), u x = M ⟨x, hx⟩ := fun x hx => dite_eq_left hx
  have hM_pow : ∀ v, M v ^ m = 1 := fun v => by
    show matrixHom W _ ^ m = 1
    rw [← map_pow, ← SubmonoidClass.coe_pow, hY1 v, OneMemClass.coe_one, map_one]
  have hM_star : ∀ v, star (M v) * M v = 1 := fun v => by
    show star (matrixHom W _) * matrixHom W _ = 1
    rw [star_eq_conjTranspose, ← matrixHom_star, ← map_mul, Unitary.coe_star_mul_self, map_one]
  have hmem : ∀ i : Fin X.length, X.get i ∈ X := fun i => List.mem_iff_get.mpr ⟨i, rfl⟩
  have hholds : ∀ c (h : c ∈ X), (X.toLinCons c h).Holds Y (ωU m W) := fun c h =>
    hY2 _ (List.mem_map.mpr ⟨⟨c, h⟩, List.mem_attach _ _, rfl⟩)
  have hu : ∀ i, ∀ x ∈ (X.get i).vars, u x ^ m = 1 := fun i x hx => by
    rw [hu_mem x (mem_vars (hmem i) hx)]
    exact hM_pow _
  have hs : ∀ i, ∀ x ∈ (X.get i).vars, star (u x) * u x = 1 := fun i x hx => by
    rw [hu_mem x (mem_vars (hmem i) hx)]
    exact hM_star _
  have hc : ∀ i, ∀ x ∈ (X.get i).vars, ∀ y ∈ (X.get i).vars, Commute (u x) (u y) := by
    intro i x hx y hy
    rw [hu_mem x (mem_vars (hmem i) hx), hu_mem y (mem_vars (hmem i) hy)]
    exact ((X.holds_commute (hmem i) (hholds _ (hmem i)) x hx y hy).map
      (unitary (W →L[ℂ] W)).subtype).map (matrixHom W)
  have hzero : ∀ i x, X.get i = .zero x → u x = 1 := by
    intro i x hi
    have h' : Constraint.zero x ∈ X := hi ▸ hmem i
    have e : Y ⟨x, mem_vars h' (by simp [Constraint.vars])⟩ = 1 := hholds _ h'
    rw [hu_mem x (mem_vars h' (by simp [Constraint.vars]))]
    show matrixHom W _ = 1
    rw [e, OneMemClass.coe_one, map_one]
  have htri : ∀ i x y z b, X.get i = .tri x y z b → u x * u y * u z = ω m ^ (b : ℕ) • 1 := by
    intro i x y z b hi
    have h' : Constraint.tri x y z b ∈ X := hi ▸ hmem i
    have e := X.holds_tri_prod h' (hholds _ h')
    rw [hu_mem x (mem_vars h' (by simp [Constraint.vars])),
      hu_mem y (mem_vars h' (by simp [Constraint.vars])),
      hu_mem z (mem_vars h' (by simp [Constraint.vars]))]
    show matrixHom W _ * matrixHom W _ * matrixHom W _ = _
    rw [← map_mul, ← map_mul, ← MulMemClass.coe_mul, ← MulMemClass.coe_mul, e, ωU_pow_coe,
      matrixHom_smul_one]
  have hux : ∀ x : X.vars, u x.1 ^ m = 1 ∧ star (u x.1) * u x.1 = 1 := fun x => by
    rw [hu_mem x.1 x.2]
    exact ⟨hM_pow x, hM_star x⟩
  set c : ℂ := ((Real.sqrt d)⁻¹ : ℂ)
  let S : FinDimStrategy X :=
    { dA := d
      dB := d
      ψ := fun k => if (k.1 : ℕ) = k.2 then c else 0
      norm_ψ := by
        rw [Fintype.sum_prod_type]
        have h1 : ∀ k : Fin d,
            ∑ l : Fin d, Complex.normSq (if (k : ℕ) = l then c else 0) = Complex.normSq c := by
          intro k
          rw [Finset.sum_eq_single k (fun l _ hl => by
            rw [ite_eq_right (fun h => hl (Fin.ext h).symm), map_zero])
            (fun h => absurd (Finset.mem_univ k) h), ite_eq_left rfl]
        simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [map_inv₀, Complex.normSq_ofReal, Real.mul_self_sqrt (Nat.cast_nonneg d),
          mul_inv_cancel₀ (by exact_mod_cast hd.ne')]
      A := fun i y => aliceOp m u (X.get i) y
      B := fun x a => (spectralProjection m (u x.1) a)ᵀ
      A_psd := fun i y => posSemidef_of_isStarProjection
        (isStarProjection_aliceOp hm (hu i) (hs i) (hc i) y)
      A_sum := fun i => sum_aliceOp hm u (X.get i)
      B_psd := fun x a => FinDimStrategy.psd_transpose (posSemidef_of_isStarProjection
        (isStarProjection_spectralProjection hm (hux x).1 (hux x).2 a))
      B_sum := fun x => by
        rw [← transpose_sum, sum_spectralProjection hm, transpose_one] }
  have hΨ : S.stateMatrix = c • 1 := by
    ext k l
    show (if (k : ℕ) = l then c else 0) = c * (1 : Matrix (Fin d) (Fin d) ℂ) k l
    rw [Matrix.one_apply]
    simp only [Fin.val_inj]
    split_ifs <;> simp
  refine ⟨S, ⟨rfl, hd, fun k => rfl⟩,
    ⟨fun i y => isStarProjection_aliceOp hm (hu i) (hs i) (hc i) y, fun x a =>
      isStarProjection_transpose
        (isStarProjection_spectralProjection hm (hux x).1 (hux x).2 a)⟩,
    fun i y x a hl => ?_⟩
  have hA : aliceOp m u (X.get i) y * spectralProjection m (u x.1) a = 0 := by
    rcases hl with hns | ⟨p, hp, hya⟩
    · rw [aliceOp_eq_zero_of_not_sat hm (hu i) (hc i) (hzero i) (htri i) hns, zero_mul]
    · rw [← hp]
      exact aliceOp_mul_spectralProjection hm (hu i) (hc i) hya
  rw [FinDimStrategy.prob_eq_trace, hΨ]
  show (_ * (aliceOp m u (X.get i) y * (c • 1) * (spectralProjection m (u x.1) a)ᵀᵀ)).trace = 0
  rw [transpose_transpose, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hA, smul_zero,
    Matrix.mul_zero, trace_zero]

end Instance

end B0151
