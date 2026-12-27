module

public import B0151.Game.Solution
public import B0064.Analysis.Eigenvector
public import B0064.Analysis.FiniteQuotient
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

open scoped Kronecker Matrix ComplexOrder

namespace B0151

open B0040 B0064 Matrix

theorem LinList.hasOpSol_of_isSol_units {m : ℕ} (hm : 0 < m) (L : LinList m) {K : Type}
    [AddCommGroup K] [Module ℂ K] [Nontrivial K] {U : L.V → (Module.End ℂ K)ˣ}
    (h : LinList.IsSol L U (scalarUnit (Module.End ℂ K) m)) : L.HasOpSol :=
  (LinList.opSol_of_isSol hm L h (orderOf_scalarUnit hm)).1

theorem LinList.hasFinOpSol_of_isSol_units {m : ℕ} (hm : 0 < m) (L : LinList m) {K : Type}
    [AddCommGroup K] [Module ℂ K] [FiniteDimensional ℂ K] [Nontrivial K]
    {U : L.V → (Module.End ℂ K)ˣ} (h : LinList.IsSol L U (scalarUnit (Module.End ℂ K) m)) :
    L.HasFinOpSol := by
  obtain ⟨d, f, hf⟩ := exists_units_injective (Module.End ℂ K)
  have hφ : orderOf ((f.comp (LinList.lift h)) (IntSys.J m L.denseA L.denseB)) = m := by
    rw [MonoidHom.comp_apply, LinList.lift_J, orderOf_injective f hf, orderOf_scalarUnit hm]
  obtain ⟨F, _, _, χ, hχ⟩ := exists_finite_orderOf hm (IntSys.pow_J m _ _) _ hφ
  exact (LinList.opSol_of_isSol hm L ((LinList.isSol_intSys L).map χ) hχ).2 inferInstance

theorem exists_eq_mul_conjTranspose {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ} (hP : P.PosSemidef) :
    ∃ T : Matrix (Fin d) (Fin d) ℂ, P = T * Tᴴ := by
  set U : Matrix (Fin d) (Fin d) ℂ := (hP.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  set D : Matrix (Fin d) (Fin d) ℂ :=
    diagonal fun i => ((Real.sqrt (hP.1.eigenvalues i) : ℝ) : ℂ)
  have hD : diagonal (RCLike.ofReal ∘ hP.1.eigenvalues : Fin d → ℂ) = D * Dᴴ := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1
    funext i
    simp only [Function.comp_apply, Pi.star_apply, RCLike.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Matrix.PosSemidef.eigenvalues_nonneg hP i)]
    rfl
  refine ⟨U * D, ?_⟩
  conv_lhs => rw [hP.1.spectral_theorem, Unitary.conjStarAlgAut_apply, hD]
  rw [conjTranspose_mul, star_eq_conjTranspose]
  simp only [Matrix.mul_assoc]
  rfl

theorem mul_mul_eq_zero_of_trace {d e : ℕ} {P : Matrix (Fin d) (Fin d) ℂ}
    {Q : Matrix (Fin e) (Fin e) ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (Ψ : Matrix (Fin d) (Fin e) ℂ) (h : (Ψᴴ * (P * Ψ * Qᵀ)).trace = 0) : P * Ψ * Qᵀ = 0 := by
  obtain ⟨R, rfl⟩ := exists_eq_mul_conjTranspose hP
  obtain ⟨T, rfl⟩ := exists_eq_mul_conjTranspose hQ
  set W : Matrix (Fin e) (Fin e) ℂ := (Tᴴ)ᵀ
  have hW : (T * Tᴴ)ᵀ = W * Wᴴ := by
    rw [transpose_mul]
    congr 1
    ext i j
    simp [W]
  rw [hW] at h ⊢
  have hM : (Rᴴ * Ψ * W) = 0 := by
    refine trace_conjTranspose_mul_self_eq_zero_iff.mp ?_
    rw [← h]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [trace_mul_comm Wᴴ]
    simp only [Matrix.mul_assoc]
  calc R * Rᴴ * Ψ * (W * Wᴴ) = R * (Rᴴ * Ψ * W) * Wᴴ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hM, Matrix.mul_zero, Matrix.zero_mul]

namespace FinDimStrategy

variable {m : ℕ} {X : Instance m} (S : FinDimStrategy X)

def stateMatrix : Matrix (Fin S.dA) (Fin S.dB) ℂ := Matrix.of fun k l => S.ψ (k, l)

theorem kronecker_mulVec {dA dB : ℕ} (A : Matrix (Fin dA) (Fin dA) ℂ)
    (B : Matrix (Fin dB) (Fin dB) ℂ) (ψ : Fin dA × Fin dB → ℂ) (k : Fin dA × Fin dB) :
    ((A ⊗ₖ B) *ᵥ ψ) k = (A * Matrix.of (fun k l => ψ (k, l)) * Bᵀ) k.1 k.2 := by
  rcases k with ⟨k, l⟩
  simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Matrix.mul_apply,
    transpose_apply, of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l' _ => Finset.sum_congr rfl fun k' _ => ?_
  ring

theorem trace_conjTranspose_mul_eq_sum {dA dB : ℕ} (Ψ M : Matrix (Fin dA) (Fin dB) ℂ) :
    (Ψᴴ * M).trace = ∑ k, ∑ l, star (Ψ k l) * M k l := by
  simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply]
  rw [Finset.sum_comm]

theorem prob_eq_trace (i : Fin X.length) (y : Fin (X.get i).vars.length → Fin m) (x : X.vars)
    (a : Fin m) :
    S.prob i y x a = (S.stateMatrixᴴ * (S.A i y * S.stateMatrix * (S.B x a)ᵀ)).trace := by
  rw [prob, trace_conjTranspose_mul_eq_sum]
  simp only [dotProduct, Fintype.sum_prod_type, kronecker_mulVec, Pi.star_apply]
  rfl

theorem psd_transpose {d : ℕ} {B : Matrix (Fin d) (Fin d) ℂ} (hB : B.PosSemidef) :
    Bᵀ.PosSemidef := by
  obtain ⟨T, rfl⟩ := exists_eq_mul_conjTranspose hB
  rw [transpose_mul, show Tᵀ = ((Tᴴ)ᵀ)ᴴ by ext i j; simp]
  exact posSemidef_self_mul_conjTranspose _

theorem vanish (hS : S.Perfect) (i : Fin X.length) (y : Fin (X.get i).vars.length → Fin m)
    (x : X.vars) (a : Fin m) (h : (X.get i).Loses x.1 y a) :
    S.A i y * (S.stateMatrix * (S.B x a)ᵀ) = 0 := by
  rw [← Matrix.mul_assoc]
  refine mul_mul_eq_zero_of_trace (S.A_psd i y) (S.B_psd x a) _ ?_
  rw [← S.prob_eq_trace]
  exact hS i y x a h

def leftMul {dA dB : ℕ} (M : Matrix (Fin dA) (Fin dA) ℂ) :
    Module.End ℂ (Matrix (Fin dA) (Fin dB) ℂ) where
  toFun N := M * N
  map_add' := Matrix.mul_add M
  map_smul' c N := Matrix.mul_smul M c N

def rightMul {dA dB : ℕ} (M : Matrix (Fin dB) (Fin dB) ℂ) :
    Module.End ℂ (Matrix (Fin dA) (Fin dB) ℂ) where
  toFun N := N * M
  map_add' N N' := Matrix.add_mul N N' M
  map_smul' c N := Matrix.smul_mul c N M

theorem stateMatrix_ne_zero : S.stateMatrix ≠ 0 := by
  intro h
  have h1 := S.norm_ψ
  have h0 : ∀ k, S.ψ k = 0 := fun k => by
    have := congrFun (congrFun h k.1) k.2
    simpa [stateMatrix] using this
  simp [h0] at h1

def algebraicStrategy (hS : S.Perfect) : AlgebraicStrategy X (Matrix (Fin S.dA) (Fin S.dB) ℂ) where
  A i y := leftMul (S.A i y)
  B x a := rightMul (S.B x a)ᵀ
  ψ := S.stateMatrix
  sum_A i := LinearMap.ext fun N => by
    simp only [LinearMap.sum_apply, leftMul, LinearMap.coe_mk, AddHom.coe_mk, one_apply_eq_self]
    rw [← Matrix.sum_mul, S.A_sum, Matrix.one_mul]
  sum_B x := LinearMap.ext fun N => by
    simp only [LinearMap.sum_apply, rightMul, LinearMap.coe_mk, AddHom.coe_mk, one_apply_eq_self]
    rw [← Matrix.mul_sum, ← transpose_sum, S.B_sum, transpose_one, Matrix.mul_one]
  comm i y x a := LinearMap.ext fun N => by
    simp only [mul_apply_eq_comp, leftMul, rightMul, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.mul_assoc]
  vanish i y x a h := by
    simp only [leftMul, rightMul, LinearMap.coe_mk, AddHom.coe_mk]
    exact S.vanish hS i y x a h

theorem hasFinOpSol (hm : 0 < m) (hS : S.Perfect) : X.toLin.HasFinOpSol := by
  set T := S.algebraicStrategy hS
  have : Nontrivial T.span :=
    ⟨⟨⟨S.stateMatrix, T.ψ_mem_span⟩, 0, fun h => S.stateMatrix_ne_zero (congrArg Subtype.val h)⟩⟩
  exact LinList.hasFinOpSol_of_isSol_units hm X.toLin (T.isSol hm)

end FinDimStrategy

end B0151
