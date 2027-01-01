module

public import B0202.SingleTuple
public import B0202.GapPairs
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

@[expose] public section

namespace B0202

noncomputable section

open B0191 Statements Matrix MeasureTheory SoficGroups
open scoped InnerProductSpace ComplexOrder

variable {d : ℕ}

theorem matrixVector_surjective (hd : 0 < d) :
    Function.Surjective (matrixVector : ComplexMatrix d → MatrixSpace d) := by
  intro y
  have hs : (Real.sqrt d : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast hd : (0 : ℝ) < d)).ne'
  refine ⟨(entryEquiv d).symm ((Real.sqrt d : ℂ) • y), ?_⟩
  change ((Real.sqrt d : ℂ)⁻¹) • (entryEquiv d) ((entryEquiv d).symm _) = y
  rw [LinearEquiv.apply_symm_apply, smul_smul, inv_mul_cancel₀ hs, one_smul]

theorem conjugationEquiv_one : conjugationEquiv (1 : UnitaryMatrix d) = 1 := by
  ext1 x
  change conjugationAction 1 (entries ((entryEquiv d).symm x)) = entries ((entryEquiv d).symm x)
  rw [conjugationAction_entries, inv_one]
  simp

theorem conjugationEquiv_mul (U V : UnitaryMatrix d) :
    conjugationEquiv (U * V) = conjugationEquiv U * conjugationEquiv V := by
  ext1 x
  change conjugationAction (U * V) (entries ((entryEquiv d).symm x)) =
    conjugationAction U (conjugationAction V (entries ((entryEquiv d).symm x)))
  rw [conjugationAction_entries, conjugationAction_entries, conjugationAction_entries,
    _root_.mul_inv_rev]
  change entries (U.val * V.val * _ * ((V⁻¹).val * (U⁻¹).val)) = _
  simp only [mul_assoc]

def conjugationRepresentation {G : Type} [Group G] (U : G →* UnitaryMatrix d) :
    UnitaryRepresentation G (MatrixSpace d) where
  toFun g := conjugationEquiv (U g)
  map_one' := by rw [map_one, conjugationEquiv_one]
  map_mul' g h := by rw [map_mul, conjugationEquiv_mul]

theorem commute_of_fixed (U : UnitaryMatrix d) {Z : ComplexMatrix d}
    (h : conjugationEquiv U (matrixVector Z) = matrixVector Z) : U.val * Z = Z * U.val := by
  rw [conjugationEquiv_apply] at h
  have h' := congrArg (· * U.val) (matrixVector_injective h)
  simp only [mul_assoc, unitary_inv_mul, mul_one] at h'
  exact h'

theorem fixed_of_commute (U : UnitaryMatrix d) {Z : ComplexMatrix d} (h : U.val * Z = Z * U.val) :
    conjugationEquiv U (matrixVector Z) = matrixVector Z := by
  rw [conjugationEquiv_apply, h, mul_assoc, unitary_mul_inv, mul_one]

theorem diag_projection_conj {p : ComplexMatrix d} (hp : star p = p) (hp' : p * p = p)
    (V : ComplexMatrix d) (hV : Vᴴ * V = 1) (l : Fin d) :
    0 ≤ ((Vᴴ * p * V) l l).re ∧ ((Vᴴ * p * V) l l).re ≤ 1 := by
  have h0 := ((posSemidef_of_projection hp hp').conjTranspose_mul_mul_same V).diag_nonneg (i := l)
  have hq : (1 - p).PosSemidef := posSemidef_of_projection (by rw [star_sub, star_one, hp])
    (by rw [sub_mul, one_mul, mul_sub, mul_one, hp', sub_self, sub_zero])
  have h1 := (hq.conjTranspose_mul_mul_same V).diag_nonneg (i := l)
  rw [mul_sub, sub_mul, mul_one, hV, Matrix.sub_apply, Matrix.one_apply_eq] at h1
  exact ⟨(Complex.le_def.mp h0).1, by
    have := (Complex.le_def.mp h1).1
    simp only [Complex.zero_re, Complex.sub_re, Complex.one_re] at this
    linarith⟩

theorem eigenvalues_mem_of_orthogonal {z p : ComplexMatrix d} (hz : z.IsHermitian)
    (hp : star p = p) (hp' : p * p = p) (h : ∀ g : ℝ → ℝ, (cfc g z * (p - z)).trace = 0)
    (k : Fin d) : 0 ≤ hz.eigenvalues k ∧ hz.eigenvalues k ≤ 1 := by
  set V := (hz.eigenvectorUnitary : ComplexMatrix d) with hVdef
  have hV : Vᴴ * V = 1 := by
    rw [← star_eq_conjTranspose]
    exact mem_unitaryGroup_iff'.mp hz.eigenvectorUnitary.2
  let g : ℝ → ℝ := ({hz.eigenvalues k} : Set ℝ).indicator 1
  have ht := h g
  rw [mul_sub, trace_sub, sub_eq_zero] at ht
  have hr := congrArg Complex.re ht
  rw [re_trace_cfc_mul hz g p, re_trace_cfc_mul hz g z, ← hVdef] at hr
  have hdiag (l : Fin d) : ((star V * z * V) l l).re = hz.eigenvalues l := by
    rw [star_eq_conjTranspose, Spectral.eigenvectorUnitary_conj_eq_diagonal hz,
      diagonal_apply_eq, Complex.ofReal_re]
  simp only [hdiag] at hr
  have hq (l : Fin d) := diag_projection_conj hp hp' V hV l
  simp only [← star_eq_conjTranspose] at hq
  have hgk (l : Fin d) : g (hz.eigenvalues l) * hz.eigenvalues l =
      g (hz.eigenvalues l) * hz.eigenvalues k := by
    by_cases hl : hz.eigenvalues l = hz.eigenvalues k
    · rw [hl]
    · simp [g, hl]
  have hg0 (t : ℝ) : 0 ≤ g t := by
    simp only [g, Set.indicator_apply]
    split_ifs <;> norm_num
  have hg1 (t : ℝ) : g t ≤ 1 := by
    simp only [g, Set.indicator_apply]
    split_ifs <;> norm_num
  simp only [hgk] at hr
  rw [← Finset.sum_mul] at hr
  have hN : 1 ≤ ∑ l, g (hz.eigenvalues l) := by
    have h1 := Finset.single_le_sum (f := fun l => g (hz.eigenvalues l)) (fun l _ => hg0 _)
      (Finset.mem_univ k)
    simpa [g] using h1
  have hlo : 0 ≤ ∑ l, g (hz.eigenvalues l) * ((star V * p * V) l l).re :=
    Finset.sum_nonneg fun l _ => mul_nonneg (hg0 _) (hq l).1
  have hhi : ∑ l, g (hz.eigenvalues l) * ((star V * p * V) l l).re ≤
      ∑ l, g (hz.eigenvalues l) :=
    Finset.sum_le_sum fun l _ => mul_le_of_le_one_right (hg0 _) (hq l).2
  constructor <;> nlinarith

theorem commute_star (U : UnitaryMatrix d) {C : ComplexMatrix d} (h : U.val * C = C * U.val) :
    U.val * star C = star C * U.val := by
  have h1 := congrArg star h
  rw [star_mul, star_mul] at h1
  have hUU : star U.val * U.val = 1 := U.property.1
  have hUU' : U.val * star U.val = 1 := U.property.2
  calc U.val * star C = U.val * star C * (star U.val * U.val) := by rw [hUU, mul_one]
    _ = U.val * (star C * star U.val) * U.val := by simp only [mul_assoc]
    _ = U.val * (star U.val * star C) * U.val := by rw [h1]
    _ = (U.val * star U.val) * star C * U.val := by simp only [mul_assoc]
    _ = star C * U.val := by rw [hUU', one_mul]

def RepresentationImprovement : Prop :=
  ∀ (G : Type) [Group G] (S : Finset G) (κ : ℝ), IsGapPair S κ →
    ∀ (d : ℕ), 0 < d → ∀ (U : G →* UnitaryMatrix d) (p : ComplexMatrix d),
      star p = p → p * p = p →
      ∃ f : ComplexMatrix d, star f = f ∧ f * f = f ∧ (∀ g, (U g).val * f = f * (U g).val) ∧
        |‖matrixVector f‖ ^ 2 - ‖matrixVector p‖ ^ 2| ≤ ‖matrixVector (f - p)‖ ^ 2 ∧
        κ * ‖matrixVector (f - p)‖ ^ 2 ≤
          2 * Spectral.commutatorEnergy (fun s : S => (U s).val) p

theorem representationImprovement : RepresentationImprovement := by
  intro G _ S κ hgap d hd U p hp hp'
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hκ := hgap.2.1
  let π := conjugationRepresentation U
  obtain ⟨y, hy, hz⟩ := fixed_orthogonal π (matrixVector p)
  obtain ⟨Z, rfl⟩ := matrixVector_surjective hd y
  have hcomm (g : G) : (U g).val * Z = Z * (U g).val := commute_of_fixed (U g) (hy g)
  have horth (C : ComplexMatrix d) (hC : ∀ g, (U g).val * C = C * (U g).val) :
      (star C * (p - Z)).trace = 0 := by
    have h := hz (matrixVector C) fun g => fixed_of_commute (U g) (hC g)
    rw [← matrixVector_sub, matrixVector_inner, div_eq_zero_iff] at h
    exact h.resolve_right hd'
  have hZ : star Z = Z := by
    have horth' (C : ComplexMatrix d) (hC : ∀ g, (U g).val * C = C * (U g).val) :
        (star C * (p - star Z)).trace = 0 := by
      have h := horth (star C) fun g => commute_star (U g) (hC g)
      rw [star_star, Matrix.trace_mul_comm] at h
      have h2 : (star C * (p - star Z)).trace = star ((p - Z) * C).trace := by
        rw [← Matrix.trace_conjTranspose, conjTranspose_mul, ← star_eq_conjTranspose,
          ← star_eq_conjTranspose, star_sub, hp]
      rw [h2, h, star_zero]
    set W := Z - star Z
    have hW (g : G) : (U g).val * W = W * (U g).val := by
      simp only [W, mul_sub, sub_mul, hcomm g, commute_star (U g) (hcomm g)]
    have hWW : (star W * W).trace = 0 := by
      have e : star W * W = star W * (p - star Z) - star W * (p - Z) := by
        rw [← mul_sub]
        congr 1
        simp only [W]
        abel
      rw [e, trace_sub, horth' W hW, horth W hW, sub_zero]
    have hn : ‖matrixVector W‖ ^ 2 = 0 := by
      have h := matrixVector_inner W W
      rw [hWW, zero_div, inner_self_eq_zero] at h
      rw [h, norm_zero, zero_pow two_ne_zero]
    have h0 := eq_zero_of_matrixVector_sq hn
    exact (sub_eq_zero.mp h0).symm
  have hZh : Z.IsHermitian := hZ
  have hcfc (f : ℝ → ℝ) (g : G) : (U g).val * cfc f Z = cfc f Z * (U g).val :=
    (Commute.cfc_real (hcomm g).symm f).eq.symm
  have hev := eigenvalues_mem_of_orthogonal hZh hp hp' fun f => by
    have h := horth (cfc f Z) (hcfc f)
    rwa [show star (cfc f Z) = cfc f Z from cfc_predicate f Z] at h
  have htr : Z.trace = p.trace := by
    have h := horth 1 fun g => by rw [mul_one, one_mul]
    rw [star_one, one_mul, trace_sub, sub_eq_zero] at h
    exact h.symm
  have hτp : ‖matrixVector p‖ ^ 2 = p.trace.re / d := matrixVector_projection_sq hp hp'
  have hyz : ⟪matrixVector Z, matrixVector p - matrixVector Z⟫_ℂ = 0 := hz _ hy
  have hinner : ‖matrixVector p - matrixVector Z‖ ^ 2 =
      ‖matrixVector p‖ ^ 2 - (Z * p).trace.re / d := by
    have h1 : (⟪matrixVector p, matrixVector p - matrixVector Z⟫_ℂ).re =
        ‖matrixVector p - matrixVector Z‖ ^ 2 := by
      have e : ⟪matrixVector p, matrixVector p - matrixVector Z⟫_ℂ =
          ⟪matrixVector p - matrixVector Z, matrixVector p - matrixVector Z⟫_ℂ +
            ⟪matrixVector Z, matrixVector p - matrixVector Z⟫_ℂ := by
        rw [← inner_add_left, sub_add_cancel]
      rw [e, hyz, add_zero, re_inner_self]
    rw [← h1, inner_sub_right, Complex.sub_re, re_inner_self, matrixVector_inner, hp,
      Complex.div_natCast_re, Matrix.trace_mul_comm]
  have hgap' := hgap.2.2 (MatrixSpace d) π (matrixVector p - matrixVector Z) fun w hw => hz w hw
  have hshift (s : G) : π s (matrixVector p - matrixVector Z) - (matrixVector p - matrixVector Z) =
      conjugationEquiv (U s) (matrixVector p) - matrixVector p := by
    rw [map_sub, hy s, sub_sub_sub_cancel_right]
    rfl
  simp only [hshift] at hgap'
  have hE : κ * ‖matrixVector p - matrixVector Z‖ ^ 2 ≤
      Spectral.commutatorEnergy (fun s : S => (U s).val) p := by
    rw [commutatorEnergy_eq_lazyEnergy (fun s : S => U s), lazyEnergy, Fintype.card_coe,
      Finset.sum_coe_sort S (fun s => ‖conjugationEquiv (U s) (matrixVector p) -
        matrixVector p‖ ^ 2), le_div_iff₀ (mul_pos (by norm_num)
          (by exact_mod_cast hgap.1.card_pos))]
    nlinarith
  obtain ⟨hint, hval⟩ := threshold_integral hZh (fun k => (hev k).1) (fun k => (hev k).2)
  have hle : ∫ t in Set.Ioc 0 1, ‖matrixVector (spectralProjection Z t - p)‖ ^ 2 ≤
      2 * Spectral.commutatorEnergy (fun s : S => (U s).val) p / κ := by
    rw [hval, le_div_iff₀ hκ]
    have e : ‖matrixVector p‖ ^ 2 + (Z.trace.re - 2 * (Z * p).trace.re) / d =
        2 * ‖matrixVector p - matrixVector Z‖ ^ 2 := by
      rw [hinner, htr, hτp]
      ring
    rw [e]
    nlinarith
  obtain ⟨t, _, ht⟩ := Spectral.exists_le_of_integral_le zero_lt_one hint hle
  obtain ⟨hf, hf'⟩ := spectralProjection_projection Z t
  refine ⟨spectralProjection Z t, hf, hf', fun g => hcfc _ g, trace_sub_abs_le hf hf' hp hp', ?_⟩
  rw [sub_zero, div_one, le_div_iff₀ hκ] at ht
  linarith

end

end B0202
