module

public import B0198.Criteria.ComplexMultiplication.Commutant
public import B0198.Criteria.ComplexMultiplication.Scalar
public import B0198.Ranks.ComplexMultiplication

@[expose] public section

noncomputable section

namespace B0198.Criteria

open B0198.Arithmetic B0198.Twists NumberField Matrix

theorem linearIndependent_map_of_basis {D E : Type} [DivisionRing D] [Algebra ℚ D]
    [AddCommGroup E] [Module ℚ_[2] E] (φ : D →+ E)
    (hφ : ∀ (q : ℚ) (x : D), φ (q • x) = (q : ℚ_[2]) • φ x) {ι : Type} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι ℚ D) (hb : LinearIndependent ℚ_[2] fun j => φ (b j))
    {k : ℕ} (v : Fin k → D) (hv : LinearIndependent ℚ v) :
    LinearIndependent ℚ_[2] fun i => φ (v i) := by
  classical
  let c : Fin k → ι → ℚ := fun i j => b.repr (v i) j
  have hexp : ∀ i, φ (v i) = ∑ j, (c i j : ℚ_[2]) • φ (b j) := by
    intro i
    conv_lhs => rw [← b.sum_repr (v i)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => hφ _ _
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have hcol : ∀ j, ∑ i, a i * (c i j : ℚ_[2]) = 0 := by
    have h0 : ∑ j, (∑ i, a i * (c i j : ℚ_[2])) • φ (b j) = 0 := by
      rw [← ha]
      simp only [hexp, Finset.smul_sum, Finset.sum_smul, smul_smul]
      exact Finset.sum_comm
    exact Fintype.linearIndependent_iff.1 hb _ h0
  let M : Matrix ι (Fin k) ℚ := Matrix.of fun j i => c i j
  have hMinj : LinearMap.ker M.mulVecLin = ⊥ := by
    rw [Matrix.ker_mulVecLin_eq_bot_iff]
    intro w hw
    have h1 : ∑ i, w i • v i = 0 := by
      apply b.repr.injective
      ext j
      have := congrFun hw j
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply] at this
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
        smul_eq_mul, map_zero, Finsupp.coe_zero,
        Pi.zero_apply]
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    exact funext (Fintype.linearIndependent_iff.1 hv w h1)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective M.mulVecLin hMinj
  have hNM : LinearMap.toMatrix' g * M = 1 := by
    have := congrArg LinearMap.toMatrix' hg
    rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id, ← Matrix.toLin'_apply',
      LinearMap.toMatrix'_toLin'] at this
    exact this
  have hcast : (LinearMap.toMatrix' g).map (algebraMap ℚ ℚ_[2]) *
      M.map (algebraMap ℚ ℚ_[2]) = 1 := by
    rw [← Matrix.map_mul, hNM, Matrix.map_one _ (map_zero _) (map_one _)]
  have hMa : M.map (algebraMap ℚ ℚ_[2]) *ᵥ a = 0 := by
    funext j
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, M, Matrix.of_apply,
      Pi.zero_apply, eq_ratCast]
    rw [← hcol j]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have : a = ((LinearMap.toMatrix' g).map (algebraMap ℚ ℚ_[2]) *
      M.map (algebraMap ℚ ℚ_[2])) *ᵥ a := by
    rw [hcast, Matrix.one_mulVec]
  intro i
  rw [this, ← Matrix.mulVec_mulVec, hMa, Matrix.mulVec_zero]
  rfl

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
  (A : AbelianRealization F L)

theorem rosati_ne_of_quadratic (hR : RosatiPositive A) (u : A.Endomorphisms) {t n : ℤ}
    (ht : t ^ 2 < 4 * n) (hu : u * u = (t : A.Endomorphisms) * u - n) :
    A.rosati (2 * u - (t : A.Endomorphisms)) ≠ 2 * u - t := by
  have hfd := finiteDimensional_endomorphisms A hR
  have hvv := square_of_quadratic u t n hu
  have hk : t ^ 2 - 4 * n < 0 := by linarith
  have hcast : ∀ k : ℤ, (k : A.Endomorphisms) = algebraMap ℚ A.Endomorphisms (k : ℚ) := fun k =>
    (map_intCast _ k).symm
  intro hrv
  have hv0 : 2 * u - (t : A.Endomorphisms) ≠ 0 := by
    intro h0
    rw [h0, zero_mul, hcast] at hvv
    have : ((t ^ 2 - 4 * n : ℤ) : ℚ) = 0 :=
      (algebraMap ℚ A.Endomorphisms).injective (by rw [← hvv, map_zero])
    have : t ^ 2 - 4 * n = 0 := by exact_mod_cast this
    omega
  have hpos := hR _ hv0
  rw [hrv, hvv] at hpos
  have hm : LinearMap.mulLeft ℚ ((t ^ 2 - 4 * n : ℤ) : A.Endomorphisms) =
      ((t ^ 2 - 4 * n : ℤ) : Module.End ℚ A.Endomorphisms) := LinearMap.ext fun x => by
    rw [LinearMap.mulLeft_apply, intCast_apply_eq_smul, zsmul_eq_mul]
  rw [hm, ← zsmul_one, map_zsmul, LinearMap.trace_one, zsmul_eq_mul] at hpos
  have hk' : ((t ^ 2 - 4 * n : ℤ) : ℚ) < 0 := by exact_mod_cast hk
  have := mul_nonpos_of_nonpos_of_nonneg hk'.le
    (Nat.cast_nonneg (α := ℚ) (Module.finrank ℚ A.Endomorphisms))
  linarith

theorem intCast_eq_smul_one (t : ℤ) :
    ((t : ℤ) : Module.End ℚ_[2] (Space (2 * A.dimension))) = (t : ℚ_[2]) • 1 := by
  rw [← map_intCast (algebraMap ℚ_[2] (Module.End ℚ_[2] (Space (2 * A.dimension)))),
    Algebra.algebraMap_eq_smul_one]

theorem endAction_ne_smul (hd : A.dimension = 1) (hP : Polarisation A) (hR : RosatiPositive A)
    (u : A.Endomorphisms) {t n : ℤ} (ht : t ^ 2 < 4 * n)
    (hu : u * u = (t : A.Endomorphisms) * u - n) (c : ℚ_[2]) : A.endAction u ≠ c • 1 := by
  intro hc
  apply rosati_ne_of_quadratic A hR u ht hu
  have : Nonempty (Fin (2 * A.dimension)) := ⟨⟨0, by omega⟩⟩
  have hv : A.endAction (2 * u - (t : A.Endomorphisms)) = (2 * c - t) • 1 := by
    rw [map_sub, map_mul, map_ofNat, map_intCast, hc, intCast_eq_smul_one A,
      two_mul (c • (1 : Module.End ℚ_[2] (Space (2 * A.dimension))))]
    module
  have hadj : ∀ y, A.endAction (A.rosati (2 * u - (t : A.Endomorphisms))) y =
      (2 * c - t) • y := by
    intro y
    have h0 := weil_eq_zero_right A hP (y := A.endAction (A.rosati (2 * u -
      (t : A.Endomorphisms))) y - (2 * c - t) • y) fun x => by
      rw [map_sub, ← hP.2.2.2.2 (2 * u - (t : A.Endomorphisms)) x y, hv]
      simp
    exact sub_eq_zero.1 h0
  apply A.endAction.injective
  rw [hv]
  exact LinearMap.ext fun y => by rw [hadj]; simp

theorem faltings_of_quadratic (hd : A.dimension = 1) (hEq : Equivariance A) (hW : WeilBound A)
    (hP : Polarisation A) (hR : RosatiPositive A) (hD : Module.finrank ℚ A.Endomorphisms = 2)
    (u : A.Endomorphisms) {t n : ℤ} (ht : t ^ 2 < 4 * n)
    (hu : u * u = (t : A.Endomorphisms) * u - n) : Faltings A := by
  have : Nonempty (Fin (2 * A.dimension)) := ⟨⟨0, by omega⟩⟩
  have hV : Module.finrank ℚ_[2] (Space (2 * A.dimension)) = 2 := by
    rw [Module.finrank_fin_fun, hd]
  have hU : ∀ c : ℚ_[2], A.endAction u ≠ c • 1 := endAction_ne_smul A hd hP hR u ht hu
  have hcomm : ∀ g, ∃ α β : ℚ_[2], A.rep g = α • 1 + β • A.endAction u := fun g =>
    eq_add_smul_of_commute hV hU (hEq u g).symm
  obtain ⟨g0, hg0⟩ := exists_nonscalar A hd hW
  obtain ⟨a, b, hab⟩ := hcomm g0
  have hb : b ≠ 0 := by
    rintro rfl
    exact hg0 a (by rw [hab, zero_smul, add_zero])
  have hUg : A.endAction u = b⁻¹ • (A.rep g0 - a • 1) := by
    rw [hab, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hb, one_smul]
  have hU2 : A.endAction u * A.endAction u =
      (t : ℚ_[2]) • A.endAction u - (n : ℚ_[2]) • 1 := by
    rw [← map_mul, hu, map_sub, map_mul, map_intCast, map_intCast, intCast_eq_smul_one A,
      intCast_eq_smul_one A, smul_mul_assoc, one_mul]
  have hdisc : (t : ℚ_[2]) ^ 2 - 4 * (n : ℚ_[2]) ≠ 0 := by
    have : ((t ^ 2 - 4 * n : ℤ) : ℚ_[2]) ≠ 0 := Int.cast_ne_zero.2 (by omega)
    push_cast at this
    exact this
  refine ⟨fun W hW => ?_, fun f hf => ?_, fun k v hv => ?_⟩
  · have hWU : ∀ x ∈ W, A.endAction u x ∈ W := fun x hx => by
      rw [hUg]
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, one_apply_eq_self]
      exact W.smul_mem _ (W.sub_mem (hW g0 x hx) (W.smul_mem a hx))
    obtain ⟨W', hc, hW'⟩ := exists_isCompl_of_quadratic _ _ _ hdisc hU2 W hWU
    refine ⟨W', hc, fun g x hx => ?_⟩
    obtain ⟨α, β, hαβ⟩ := hcomm g
    rw [hαβ]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self]
    exact W'.add_mem (W'.smul_mem α hx) (W'.smul_mem β (hW' x hx))
  · have hfU : f * A.endAction u = A.endAction u * f := by
      have h := hf g0
      rw [hab] at h
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul] at h
      exact smul_right_injective _ hb (add_left_cancel h)
    obtain ⟨α, β, hαβ⟩ := eq_add_smul_of_commute hV hU hfU
    rw [hαβ]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, map_one _⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩))
  · have hli := linearIndependent_quadratic u ht hu
    let bD : Module.Basis (Fin 2) ℚ A.Endomorphisms :=
      basisOfLinearIndependentOfCardEqFinrank hli (by simp [hD])
    have hbD : ⇑bD = ![1, u] := coe_basisOfLinearIndependentOfCardEqFinrank hli _
    have hliE : LinearIndependent ℚ_[2] fun j => A.endAction (bD j) := by
      have e : (fun j => A.endAction (bD j)) = ![1, A.endAction u] := by
        funext j
        fin_cases j <;> simp [hbD]
      rw [e]
      exact (LinearIndependent.pair_iff' one_ne_zero).2 fun c hc => hU c hc.symm
    exact linearIndependent_map_of_basis A.endAction.toAddMonoidHom
      (fun q x => endAction_smul A q x) bD hliE v hv

end B0198.Criteria
