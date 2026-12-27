module

public import B0098.Parties.Basic

@[expose] public section

namespace B0098

open Matrix Statements
open scoped ComplexOrder MatrixOrder Kronecker

section Duality

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem star_dotProduct_mulVec_eq_trace (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    star v ⬝ᵥ (A *ᵥ v) = (vecMulVec v (star v) * A).trace := by
  simp only [dotProduct, mulVec, Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply,
    Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

omit [DecidableEq ι] in
theorem posSemidef_of_re_trace_mul_nonneg {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (h : ∀ E : Matrix ι ι ℂ, E.PosSemidef → 0 ≤ (E * A).trace.re) : A.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg hA fun v => ?_
  rw [star_dotProduct_mulVec_eq_trace]
  have hz : star ((vecMulVec v (star v) * A).trace) = (vecMulVec v (star v) * A).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hA.eq, (posSemidef_vecMulVec_self_star v).1.eq,
      trace_mul_comm]
  have h2 := congrArg Complex.im hz
  rw [Complex.star_def, Complex.conj_im] at h2
  have him : ((vecMulVec v (star v) * A).trace).im = 0 := by linarith
  rw [Complex.le_def]
  exact ⟨by simpa using h _ (posSemidef_vecMulVec_self_star v), by simp [him]⟩

theorem posSemidef_one_sub_mul_conjTranspose {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (hA1 : (1 - A).PosSemidef) : (1 - A * Aᴴ).PosSemidef := by
  have e1 : (1 : Matrix ι ι ℂ) - A = hA.1.cfc (fun x => 1 - x) := by
    rw [cfc_sub, cfc_const_one, cfc_id_eq]
  rw [e1] at hA1
  have hle : ∀ k, hA.1.eigenvalues k ≤ 1 := fun k =>
    sub_nonneg.mp (nonneg_of_posSemidef_cfc hA.1 hA1 k)
  have e2 : (1 : Matrix ι ι ℂ) - A * Aᴴ = hA.1.cfc (fun x => 1 - x * x) := by
    rw [cfc_sub, cfc_const_one, ← cfc_mul_cfc, cfc_id_eq, hA.1.eq]
  rw [e2]
  exact posSemidef_cfc hA.1 fun k => by nlinarith [hA.eigenvalues_nonneg k, hle k]

end Duality

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] (X : Λ → Type) [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)]

omit [∀ i, Fintype (X i)] in
theorem ampliation_apply (S : Finset Λ) (C : Matrix (CfgIn X S) (CfgIn X S) ℂ) (x y : Cfg X) :
    ampliation X S C x y = C (restrictIn X S x) (restrictIn X S y) *
      if restrictOut X S x = restrictOut X S y then 1 else 0 := by
  simp only [ampliation, submatrix_apply, kroneckerMap_apply]
  rfl

def restrictSubset {S T : Finset Λ} (h : T ⊆ S) (u : CfgIn X S) : CfgIn X T :=
  fun i => u ⟨i.1, h i.2⟩

def restrictDiff (S T : Finset Λ) (u : CfgIn X S) : (i : {j : {i // i ∈ S} // j.1 ∉ T}) → X i.1.1 :=
  fun i => u i.1

def ampliationIn {S T : Finset Λ} (h : T ⊆ S) (E : Matrix (CfgIn X T) (CfgIn X T) ℂ) :
    Matrix (CfgIn X S) (CfgIn X S) ℂ :=
  fun u u' => E (restrictSubset X h u) (restrictSubset X h u') *
    if restrictDiff X S T u = restrictDiff X S T u' then 1 else 0

omit [Fintype Λ] [∀ i, Fintype (X i)] in
theorem ampliationIn_eq_submatrix {S T : Finset Λ} (h : T ⊆ S)
    (E : Matrix (CfgIn X T) (CfgIn X T) ℂ) :
    ampliationIn X h E =
      (E ⊗ₖ (1 : Matrix ((i : {j : {i // i ∈ S} // j.1 ∉ T}) → X i.1.1)
        ((i : {j : {i // i ∈ S} // j.1 ∉ T}) → X i.1.1) ℂ)).submatrix
        (fun u => (restrictSubset X h u, restrictDiff X S T u))
        (fun u => (restrictSubset X h u, restrictDiff X S T u)) := by
  ext u u'
  simp only [submatrix_apply, kroneckerMap_apply]
  rfl

omit [Fintype Λ] [∀ i, Fintype (X i)] in
theorem posSemidef_ampliationIn {S T : Finset Λ} (h : T ⊆ S)
    {E : Matrix (CfgIn X T) (CfgIn X T) ℂ} (hE : E.PosSemidef) :
    (ampliationIn X h E).PosSemidef := by
  rw [ampliationIn_eq_submatrix]
  exact (hE.kronecker PosSemidef.one).submatrix _

omit [Fintype Λ] [∀ i, Fintype (X i)] in
theorem ampliationIn_one {S T : Finset Λ} (h : T ⊆ S) :
    ampliationIn X h (1 : Matrix (CfgIn X T) (CfgIn X T) ℂ) = 1 := by
  rw [ampliationIn_eq_submatrix, one_kronecker_one]
  refine submatrix_one _ fun u u' huu => ?_
  funext i
  by_cases hi : i.1 ∈ T
  · exact congrFun (congrArg Prod.fst huu) ⟨i.1, hi⟩
  · exact congrFun (congrArg Prod.snd huu) ⟨i, hi⟩

omit [Fintype Λ] [∀ i, Fintype (X i)] in
theorem ampliationIn_sub {S T : Finset Λ} (h : T ⊆ S) (E E' : Matrix (CfgIn X T) (CfgIn X T) ℂ) :
    ampliationIn X h (E - E') = ampliationIn X h E - ampliationIn X h E' := by
  ext u u'
  simp only [ampliationIn, Matrix.sub_apply, sub_mul]

omit [∀ i, Fintype (X i)] in
theorem ampliation_ampliationIn {S T : Finset Λ} (h : T ⊆ S)
    (E : Matrix (CfgIn X T) (CfgIn X T) ℂ) :
    ampliation X S (ampliationIn X h E) = ampliation X T E := by
  ext x y
  rw [ampliation_apply, ampliation_apply]
  have key : (restrictDiff X S T (restrictIn X S x) = restrictDiff X S T (restrictIn X S y) ∧
      restrictOut X S x = restrictOut X S y) ↔ restrictOut X T x = restrictOut X T y := by
    simp only [funext_iff, restrictDiff, restrictIn, restrictOut, Subtype.forall]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      by_cases hiS : i ∈ S
      · exact h1 i hiS hi
      · exact h2 i hiS
    · intro h3
      exact ⟨fun i _ hi => h3 i hi, fun i hiS => h3 i fun hT => hiS (h hT)⟩
  change (E (restrictIn X T x) (restrictIn X T y) *
      if restrictDiff X S T (restrictIn X S x) = restrictDiff X S T (restrictIn X S y)
        then 1 else 0) * (if restrictOut X S x = restrictOut X S y then 1 else 0) =
    E (restrictIn X T x) (restrictIn X T y) *
      if restrictOut X T x = restrictOut X T y then 1 else 0
  by_cases hC : restrictOut X T x = restrictOut X T y
  · rw [ite_eq_left (key.mpr hC).1, ite_eq_left (key.mpr hC).2, ite_eq_left hC]
    ring
  · rw [ite_eq_right hC]
    by_cases hA : restrictDiff X S T (restrictIn X S x) = restrictDiff X S T (restrictIn X S y)
    · rw [ite_eq_left hA, ite_eq_right fun hB => hC (key.mp ⟨hA, hB⟩)]
      ring
    · rw [ite_eq_right hA]
      ring

omit [∀ i, DecidableEq (X i)] in
theorem isHermitian_marginal (S : Finset Λ) {M : Matrix (Cfg X) (Cfg X) ℂ} (hM : M.IsHermitian) :
    (marginal X S M).IsHermitian := by
  refine IsHermitian.ext fun u u' => ?_
  simp only [marginal, star_sum]
  exact Finset.sum_congr rfl fun v _ => hM.apply _ _

theorem posSemidef_marginal_of_subset {S T : Finset Λ} (h : T ⊆ S)
    {M : Matrix (Cfg X) (Cfg X) ℂ} (hM : M.IsHermitian) (hS : (marginal X S M).PosSemidef) :
    (marginal X T M).PosSemidef := by
  refine posSemidef_of_re_trace_mul_nonneg (isHermitian_marginal X T hM) fun E hE => ?_
  rw [← trace_ampliation_mul, ← ampliation_ampliationIn X h, trace_ampliation_mul]
  exact re_trace_mul_nonneg (posSemidef_ampliationIn X h hE) hS

theorem marginal_le_of_subset {S T : Finset Λ} (h : T ⊆ S) {M N : Matrix (Cfg X) (Cfg X) ℂ}
    (hM : M.IsHermitian) (hN : N.IsHermitian)
    (hS : (marginal X S N - marginal X S M).PosSemidef) :
    (marginal X T N - marginal X T M).PosSemidef := by
  rw [← marginal_sub] at hS ⊢
  exact posSemidef_marginal_of_subset X h (hN.sub hM) hS

theorem ampliation_mul_ampliation_apply {S T : Finset Λ} (hST : Disjoint S T)
    (C : Matrix (CfgIn X S) (CfgIn X S) ℂ) (E : Matrix (CfgIn X T) (CfgIn X T) ℂ)
    (x y : Cfg X) :
    (ampliation X S C * ampliation X T E) x y =
      C (restrictIn X S x) (restrictIn X S y) * E (restrictIn X T x) (restrictIn X T y) *
        if ∀ i, i ∉ S → i ∉ T → x i = y i then 1 else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (fun i => if i ∈ S then y i else x i)]
  · rw [ampliation_apply, ampliation_apply]
    have e1 : restrictIn X S (fun i => if i ∈ S then y i else x i) = restrictIn X S y :=
      funext fun i => by simp only [restrictIn, ite_eq_left i.2]
    have e2 : restrictOut X S x = restrictOut X S (fun i => if i ∈ S then y i else x i) :=
      funext fun i => by simp only [restrictOut, ite_eq_right i.2]
    have e3 : restrictIn X T (fun i => if i ∈ S then y i else x i) = restrictIn X T x :=
      funext fun i => by
        simp only [restrictIn, ite_eq_right (Finset.disjoint_right.mp hST i.2)]
    have e4 : restrictOut X T (fun i => if i ∈ S then y i else x i) = restrictOut X T y ↔
        ∀ i, i ∉ S → i ∉ T → x i = y i := by
      simp only [funext_iff, restrictOut, Subtype.forall]
      constructor
      · intro h i hS hT
        have h' := h i hT
        rwa [ite_eq_right hS] at h'
      · intro h i hT
        split_ifs with hS
        · rfl
        · exact h i hS hT
    rw [e1, e2, e3, ite_eq_left rfl, mul_one, ← mul_assoc]
    by_cases hc : ∀ i, i ∉ S → i ∉ T → x i = y i
    · rw [ite_eq_left (e4.mpr hc), ite_eq_left hc]
    · rw [ite_eq_right (mt e4.mp hc), ite_eq_right hc]
  · intro z _ hz
    rw [ampliation_apply, ampliation_apply]
    by_cases h1 : restrictOut X S x = restrictOut X S z
    · by_cases h2 : restrictOut X T z = restrictOut X T y
      · exfalso
        apply hz
        funext i
        show z i = if i ∈ S then y i else x i
        split_ifs with hi
        · exact congrFun h2 ⟨i, Finset.disjoint_left.mp hST hi⟩
        · exact (congrFun h1 ⟨i, hi⟩).symm
      · rw [ite_eq_right h2, mul_zero, mul_zero]
    · rw [ite_eq_right h1, mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem ampliation_mul_comm {S T : Finset Λ} (hST : Disjoint S T)
    (C : Matrix (CfgIn X S) (CfgIn X S) ℂ) (E : Matrix (CfgIn X T) (CfgIn X T) ℂ) :
    ampliation X S C * ampliation X T E = ampliation X T E * ampliation X S C := by
  ext x y
  rw [ampliation_mul_ampliation_apply X hST, ampliation_mul_ampliation_apply X hST.symm]
  by_cases hc : ∀ i, i ∉ S → i ∉ T → x i = y i
  · rw [ite_eq_left hc, ite_eq_left fun i hT hS => hc i hS hT]
    ring
  · rw [ite_eq_right hc, ite_eq_right fun h => hc fun i hS hT => h i hT hS]
    ring

theorem marginal_sub_conj_of_disjoint {S T : Finset Λ} (hST : Disjoint S T)
    {C : Matrix (CfgIn X S) (CfgIn X S) ℂ} (hC : (1 - Cᴴ * C).PosSemidef)
    {M : Matrix (Cfg X) (Cfg X) ℂ} (hM : M.PosSemidef) :
    (marginal X T M -
      marginal X T (ampliation X S C * M * (ampliation X S C)ᴴ)).PosSemidef := by
  obtain ⟨N, hN⟩ : ∃ N, N = ampliation X S C := ⟨_, rfl⟩
  rw [← hN, ← marginal_sub]
  refine posSemidef_of_re_trace_mul_nonneg
    (isHermitian_marginal X T (hM.1.sub (isHermitian_mul_mul_conjTranspose N hM.1)))
    fun E hE => ?_
  rw [← trace_ampliation_mul]
  obtain ⟨a, ha⟩ : ∃ a, a = ampliation X S (hC.1.cfc Real.sqrt) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ampliation X T (hE.1.cfc Real.sqrt) := ⟨_, rfl⟩
  have hbb : ampliation X T E = b * b := by rw [hb, ← ampliation_mul, cfc_sqrt_mul_self hE]
  have hNb : N * b = b * N := by
    rw [hN, hb]
    exact ampliation_mul_comm X hST _ _
  have hNb' : Nᴴ * b = b * Nᴴ := by
    rw [hN, hb, ← ampliation_conjTranspose]
    exact ampliation_mul_comm X hST _ _
  have hah : aᴴ = a := by rw [ha, ← ampliation_conjTranspose, conjTranspose_cfc]
  have hbh : bᴴ = b := by rw [hb, ← ampliation_conjTranspose, conjTranspose_cfc]
  have haa : a * a = 1 - Nᴴ * N := by
    rw [ha, hN, ← ampliation_mul, cfc_sqrt_mul_self hC, ampliation_sub, ampliation_one,
      ampliation_mul, ampliation_conjTranspose]
  have key : (a * b)ᴴ * (a * b) = b * b - Nᴴ * (b * b) * N := by
    calc (a * b)ᴴ * (a * b) = b * (a * a) * b := by
          rw [conjTranspose_mul, hah, hbh]
          simp only [Matrix.mul_assoc]
      _ = b * b - b * (Nᴴ * N) * b := by
          rw [haa, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      _ = b * b - Nᴴ * (b * b) * N := by
          congr 1
          calc b * (Nᴴ * N) * b = (b * Nᴴ) * (N * b) := by simp only [Matrix.mul_assoc]
            _ = (Nᴴ * b) * (b * N) := by rw [← hNb', hNb]
            _ = Nᴴ * (b * b) * N := by simp only [Matrix.mul_assoc]
  have t1 : (b * b * (N * M * Nᴴ)).trace = (Nᴴ * (b * b) * N * M).trace := by
    rw [show b * b * (N * M * Nᴴ) = (b * b * N * M) * Nᴴ by simp only [Matrix.mul_assoc],
      trace_mul_comm (b * b * N * M) Nᴴ]
    simp only [Matrix.mul_assoc]
  have t2 : (b * b * (M - N * M * Nᴴ)).trace = ((a * b) * M * (a * b)ᴴ).trace := by
    rw [trace_mul_cycle (a * b) M (a * b)ᴴ, key, Matrix.mul_sub, trace_sub, t1, Matrix.sub_mul,
      trace_sub]
  rw [hbb, t2]
  exact re_trace_nonneg (hM.mul_mul_conjTranspose_same (a * b))

theorem smul_one_sub_marginal_conj_of_subset {S T : Finset Λ} (h : S ⊆ T)
    {C : Matrix (CfgIn X S) (CfgIn X S) ℂ} (hC : C.PosSemidef) (hC1 : (1 - C).PosSemidef)
    {M : Matrix (Cfg X) (Cfg X) ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hMc : (c • (1 : Matrix (CfgIn X T) (CfgIn X T) ℂ) - marginal X T M).PosSemidef) :
    (c • (1 : Matrix (CfgIn X T) (CfgIn X T) ℂ) -
      marginal X T (ampliation X S C * M * (ampliation X S C)ᴴ)).PosSemidef := by
  rw [← ampliation_ampliationIn X h C, marginal_ampliation_mul_mul]
  have hD := posSemidef_ampliationIn X h hC
  have hD1 : (1 - ampliationIn X h C).PosSemidef := by
    rw [← ampliationIn_one X h, ← ampliationIn_sub]
    exact posSemidef_ampliationIn X h hC1
  have h2 := posSemidef_one_sub_mul_conjTranspose hD hD1
  generalize ampliationIn X h C = D at h2 ⊢
  have e : c • (1 : Matrix (CfgIn X T) (CfgIn X T) ℂ) - D * marginal X T M * Dᴴ =
      D * (c • 1 - marginal X T M) * Dᴴ + c • (1 - D * Dᴴ) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, smul_sub, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one]
    abel
  rw [e]
  exact (hMc.mul_mul_conjTranspose_same D).add (h2.smul hc)

end B0098
