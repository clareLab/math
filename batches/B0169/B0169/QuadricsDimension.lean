module

public import B0169.RankStrata
public import B0169.GenericPoint
public import B0169.SlopeComplement
public import B0169.QuadraticPolynomial
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

namespace B0169

open MvPolynomial Module Matrix

def QuadricsDimensionOfPolarSlope : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (σ : Type) [Fintype σ] (m : ℕ)
    (A : Fin m → Matrix σ σ K),
    (∀ D : Submodule K (Fin m → K), D ≠ ⊥ →
      ∃ v ∈ D, 16 * finrank K D < (∑ l, v l • (A l + (A l).transpose)).rank) →
    ringKrullDim (MvPolynomial σ K ⧸ Ideal.span (Set.range fun l => quadraticPolynomial (A l))) +
      m ≤ Fintype.card σ

section Quadrics

variable {F Ω τ : Type*} [Field F] [CommRing Ω] [Algebra F Ω] [Fintype τ]

theorem aeval_quadraticPolynomial (B : Matrix τ τ F) (η : τ → Ω) :
    aeval η (quadraticPolynomial B) = η ⬝ᵥ (B.map (algebraMap F Ω) *ᵥ η) := by
  simp only [quadraticPolynomial, map_sum, map_mul, aeval_C, aeval_X, dotProduct,
    Matrix.mulVec, Matrix.map_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem aeval_pderiv_quadraticPolynomial (B : Matrix τ τ F) (η : τ → Ω) (i : τ) :
    aeval η (pderiv i (quadraticPolynomial B)) = ((B + Bᵀ).map (algebraMap F Ω) *ᵥ η) i := by
  classical
  have h : ∀ k l, aeval η (pderiv i (C (B k l) * X k * X l)) =
      (if l = i then algebraMap F Ω (B k l) * η k else 0) +
        (if k = i then algebraMap F Ω (B k l) * η l else 0) := by
    intro k l
    simp only [Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul, map_add, map_mul, aeval_C,
      aeval_X, Pi.single_apply, add_zero, mul_zero]
    split_ifs <;> simp only [map_one, map_zero] <;> ring
  simp only [quadraticPolynomial, map_sum, h, Finset.sum_add_distrib]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.add_apply, Matrix.transpose_apply,
    map_add, add_mul, Finset.sum_add_distrib]
  rw [add_comm]

end Quadrics

variable {F : Type*} [Field F] {σ τ : Type*} [Fintype σ] [Fintype τ]

theorem dotProduct_transpose_mul_mul_mulVec {R : Type*} [CommRing R] (P : Matrix σ τ R)
    (X : Matrix σ σ R) (η : τ → R) :
    η ⬝ᵥ ((Pᵀ * X * P) *ᵥ η) = (P *ᵥ η) ⬝ᵥ (X *ᵥ (P *ᵥ η)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

omit [Fintype τ] in
theorem transpose_mul_mul_add_transpose (P : Matrix σ τ F) (X : Matrix σ σ F) :
    Pᵀ * X * P + (Pᵀ * X * P)ᵀ = Pᵀ * (X + Xᵀ) * P := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_assoc Pᵀ Xᵀ]

noncomputable def compressedPencil (P : Matrix σ τ F) {m : ℕ} (A : Fin m → Matrix σ σ F) :
    (Fin m → F) →ₗ[F] Matrix τ τ F where
  toFun v := Pᵀ * (∑ l, v l • (A l + (A l)ᵀ)) * P
  map_add' v w := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Matrix.mul_add, Matrix.add_mul]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, Matrix.mul_smul,
      Matrix.smul_mul, RingHom.id_apply]

omit [Fintype τ] in
theorem compressedPencil_apply (P : Matrix σ τ F) {m : ℕ} (A : Fin m → Matrix σ σ F)
    (v : Fin m → F) :
    compressedPencil P A v = Pᵀ * (∑ l, v l • (A l + (A l)ᵀ)) * P := rfl

theorem exists_mulVec_eq_of_mulVec_eq_zero {L Ω : Type*} [Field L] [Field Ω] [Algebra L Ω]
    {n : ℕ} (N : Matrix (Fin n) (Fin n) L) {η : Fin n → Ω}
    (hη : N.map (algebraMap L Ω) *ᵥ η = 0) :
    ∃ (R : Matrix (Fin n) (Fin (n - N.rank)) L) (η' : Fin (n - N.rank) → Ω),
      R.rank = n - N.rank ∧ R.map (algebraMap L Ω) *ᵥ η' = η := by
  have hW : finrank L (LinearMap.ker N.mulVecLin) = n - N.rank := by
    have h := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
    rw [Module.finrank_fin_fun] at h
    have h' : finrank L (LinearMap.range N.mulVecLin) = N.rank := rfl
    omega
  let bW := Module.finBasisOfFinrankEq L (LinearMap.ker N.mulVecLin) hW
  let R : Matrix (Fin n) (Fin (n - N.rank)) L := Matrix.of fun i k => (bW k : Fin n → L) i
  have hRrank : R.rank = n - N.rank := by
    rw [rank_eq_finrank_span_cols]
    have hli : LinearIndependent L fun k => (bW k : Fin n → L) :=
      bW.linearIndependent.map' (LinearMap.ker N.mulVecLin).subtype (Submodule.ker_subtype _)
    exact (finrank_span_eq_card hli).trans (Fintype.card_fin _)
  have hNR : N * R = 0 := by
    ext i k
    have h := congrFun (LinearMap.mem_ker.1 (bW k).2) i
    rw [Matrix.mulVecLin_apply] at h
    rw [Matrix.mul_apply, Matrix.zero_apply]
    exact h
  have h1 : LinearMap.range (R.map (algebraMap L Ω)).mulVecLin ≤
      LinearMap.ker (N.map (algebraMap L Ω)).mulVecLin := by
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      ← Matrix.map_mul, hNR, Matrix.map_zero _ (map_zero _), Matrix.zero_mulVec]
  have h2 : finrank Ω (LinearMap.range (R.map (algebraMap L Ω)).mulVecLin) = n - N.rank := by
    change (R.map (algebraMap L Ω)).rank = n - N.rank
    rw [rank_map_ringHom, hRrank]
  have h3 : finrank Ω (LinearMap.ker (N.map (algebraMap L Ω)).mulVecLin) = n - N.rank := by
    have h := LinearMap.finrank_range_add_finrank_ker (N.map (algebraMap L Ω)).mulVecLin
    rw [Module.finrank_fin_fun] at h
    have h' : finrank Ω (LinearMap.range (N.map (algebraMap L Ω)).mulVecLin) = N.rank :=
      rank_map_ringHom _ N
    omega
  have heq := Submodule.eq_of_le_of_finrank_eq h1 (h2.trans h3.symm)
  have hmem : η ∈ LinearMap.ker (N.map (algebraMap L Ω)).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hη
  rw [← heq] at hmem
  obtain ⟨η', hη'⟩ := hmem
  exact ⟨R, η', hRrank, hη'⟩

theorem trdeg_bound_of_quadrics (n : ℕ) : ∀ (F : Type) [Field F] [IsAlgClosed F] (Ω : Type)
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] (σ : Type) [Fintype σ] (m : ℕ)
    (A : Fin m → Matrix σ σ F), HasPencilSlopeGT (fun l => A l + (A l)ᵀ) 16 →
    ∀ (P : Matrix σ (Fin n) F), P.rank = n → ∀ η : Fin n → Ω,
    (∀ l, (P.map (algebraMap F Ω) *ᵥ η) ⬝ᵥ
      ((A l).map (algebraMap F Ω) *ᵥ (P.map (algebraMap F Ω) *ᵥ η)) = 0) →
    ∃ s : ℕ, Algebra.trdeg F (Algebra.adjoin F (Set.range η)) = s ∧
      4 * s + 4 * m ≤ 3 * Fintype.card σ + n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro F _ _ Ω _ _ _ σ _ m A hA P hP η hη
  classical
  have hPn : P.rank = Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact hP
  have hnσ : n ≤ Fintype.card σ := hP ▸ rank_le_card_height P
  let L := compressedPencil P A
  let ρ : (Fin m → F) → ℕ := fun v => (L v).rank
  have hρ0 : ρ 0 = 0 := by simp [ρ]
  have hρadd : ∀ v w, ρ (v + w) ≤ ρ v + ρ w := fun v w => by
    simp only [ρ, map_add]
    exact rank_add_le_add _ _
  obtain ⟨D₀, E', hcompl, hD₀, hE'⟩ := exists_isCompl_slope (K := F) ρ hρ0 hρadd 8
  have ht₀ : 4 * finrank F D₀ + n ≤ Fintype.card σ := by
    by_cases h0 : D₀ = ⊥
    · rw [h0, finrank_bot]
      omega
    obtain ⟨v, hv, hlt⟩ := hA D₀ h0
    beta_reduce at hlt
    have h1 := rank_le_rank_transpose_mul_mul_add hPn (∑ l, v l • (A l + (A l)ᵀ))
    have h2 := hD₀ v hv
    simp only [ρ, L, compressedPencil_apply] at h2
    rw [Fintype.card_fin] at h1
    omega
  have hm : finrank F D₀ + finrank F E' = m := by
    rw [Submodule.finrank_add_eq_of_isCompl hcompl, Module.finrank_fin_fun]
  set m' := finrank F E' with hm'
  let c := Module.finBasis F E'
  let Xs : Fin m' → Matrix σ σ F := fun k => ∑ l, (c k : Fin m → F) l • A l
  let B : Fin m' → Matrix (Fin n) (Fin n) F := fun k => Pᵀ * Xs k * P
  have hB : ∀ k, B k + (B k)ᵀ = L (c k) := by
    intro k
    rw [transpose_mul_mul_add_transpose, compressedPencil_apply]
    congr 2
    simp only [Xs, Matrix.transpose_sum, Matrix.transpose_smul, ← Finset.sum_add_distrib,
      smul_add]
  have hBsum : ∀ u : Fin m' → F, ∑ k, u k • (B k + (B k)ᵀ) = L (∑ k, u k • (c k : Fin m → F)) := by
    intro u
    simp only [hB, map_sum, map_smul]
  have hBslope : HasPencilSlopeGT (fun k => B k + (B k)ᵀ) 8 := by
    intro D hD
    let Φ : (Fin m' → F) →ₗ[F] (Fin m → F) :=
      Fintype.linearCombination F fun k => (c k : Fin m → F)
    have hΦ : Function.Injective Φ := by
      have hli : LinearIndependent F fun k => (c k : Fin m → F) :=
        c.linearIndependent.map' E'.subtype (Submodule.ker_subtype E')
      exact linearIndependent_iff_injective_fintypeLinearCombination.1 hli
    have hle : D.map Φ ≤ E' := by
      rintro _ ⟨u, -, rfl⟩
      simp only [Φ, Fintype.linearCombination_apply]
      exact E'.sum_mem fun k _ => E'.smul_mem _ (c k).2
    have hfin : finrank F (D.map Φ) = finrank F D :=
      (Submodule.equivMapOfInjective Φ hΦ D).finrank_eq.symm
    have hne : D.map Φ ≠ ⊥ := by
      intro h0
      apply hD
      have := hfin
      rw [h0, finrank_bot] at this
      exact Submodule.finrank_eq_zero.1 this.symm
    obtain ⟨v, hv, hlt⟩ := hE' _ hle hne
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.1 hv
    refine ⟨u, hu, ?_⟩
    rw [hfin] at hlt
    beta_reduce
    rw [hBsum]
    simpa [ρ, Φ, Fintype.linearCombination_apply] using hlt
  have hBslopeΩ : HasPencilSlopeGT (fun k => (B k + (B k)ᵀ).map (algebraMap F Ω)) 8 :=
    hBslope.map
  have hquad : ∀ k, η ⬝ᵥ ((B k).map (algebraMap F Ω) *ᵥ η) = 0 := by
    intro k
    have e1 : (B k).map (algebraMap F Ω) =
        (P.map (algebraMap F Ω))ᵀ * (Xs k).map (algebraMap F Ω) * P.map (algebraMap F Ω) := by
      simp only [B, Matrix.map_mul, Matrix.transpose_map]
    have e2 : (Xs k).map (algebraMap F Ω) =
        ∑ l, algebraMap F Ω ((c k : Fin m → F) l) • (A l).map (algebraMap F Ω) := by
      ext i j
      simp only [Xs, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
        map_mul]
    rw [e1, dotProduct_transpose_mul_mul_mulVec, e2, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, hη l, smul_zero]
  let J : Matrix (Fin n) (Fin m') Ω := Matrix.of fun i k =>
    ((B k + (B k)ᵀ).map (algebraMap F Ω) *ᵥ η) i
  by_cases hinj : Function.Injective J.mulVecLin
  · let g : Fin m' → MvPolynomial (Fin n) F := fun k => quadraticPolynomial (B k)
    have hg : ∀ k, aeval η (g k) = 0 := fun k => by
      rw [aeval_quadraticPolynomial]
      exact hquad k
    have hind : LinearIndependent Ω fun k i => aeval η (pderiv i (g k)) := by
      have h := (Pi.basisFun Ω (Fin m')).linearIndependent.map' J.mulVecLin
        (LinearMap.ker_eq_bot.2 hinj)
      convert h using 1
      funext k i
      simp [g, J, aeval_pderiv_quadraticPolynomial, Matrix.mulVec_single]
    obtain ⟨s, hs, hsr⟩ := trdeg_add_card_le η g hg hind
    refine ⟨s, hs, ?_⟩
    rw [Fintype.card_fin] at hsr
    omega
  obtain ⟨u, hu0, hu⟩ : ∃ u, J.mulVecLin u = 0 ∧ u ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hinj ((injective_iff_map_eq_zero _).2 hall)
  set Nu := ∑ k, u k • (B k + (B k)ᵀ).map (algebraMap F Ω) with hNu
  have hJ : J *ᵥ u = Nu *ᵥ η := by
    ext i
    simp only [J, Nu, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  have hNuη : Nu *ᵥ η = 0 := by
    rw [← hJ]
    exact hu0
  obtain ⟨su, hsu, hlt⟩ := exists_trdeg_eq_four_mul_lt_rank (fun k => B k + (B k)ᵀ) hBslopeΩ hu
  change 4 * su < Nu.rank at hlt
  set j := Nu.rank with hj
  have hjn : j ≤ n := (rank_le_card_height Nu).trans_eq (Fintype.card_fin n)
  obtain ⟨K₁, hK₁c, hu₁, hK₁⟩ := exists_isAlgClosed_intermediateField (F := F) u
  have : IsAlgClosed K₁ := hK₁c
  let u₁ : Fin m' → K₁ := fun k => ⟨u k, hu₁ k⟩
  let N₁ : Matrix (Fin n) (Fin n) K₁ := ∑ k, u₁ k • (B k + (B k)ᵀ).map (algebraMap F K₁)
  have hN₁ : N₁.map (algebraMap K₁ Ω) = Nu := by
    ext i i'
    simp [N₁, Nu, u₁, Matrix.sum_apply]
  have hrank₁ : N₁.rank = j := by
    rw [hj, ← hN₁, rank_map_ringHom]
  have hN₁η : N₁.map (algebraMap K₁ Ω) *ᵥ η = 0 := by
    rw [hN₁]
    exact hNuη
  obtain ⟨R, η', hRrank, hη'⟩ := exists_mulVec_eq_of_mulVec_eq_zero N₁ hN₁η
  let P₁ : Matrix σ (Fin (n - N₁.rank)) K₁ := P.map (algebraMap F K₁) * R
  have hP₁ : P₁.rank = n - N₁.rank := by
    show (P.map (algebraMap F K₁) * R).rank = n - N₁.rank
    rw [rank_mul_eq_of_rank_eq _ R, hRrank]
    rw [rank_map_ringHom, hP, Fintype.card_fin]
  let A₁ : Fin m → Matrix σ σ K₁ := fun l => (A l).map (algebraMap F K₁)
  have hA₁ : HasPencilSlopeGT (fun l => A₁ l + (A₁ l)ᵀ) 16 := by
    have h := hA.map (Ω := K₁)
    have e : (fun l => (A l + (A l)ᵀ).map (algebraMap F K₁)) = fun l => A₁ l + (A₁ l)ᵀ := by
      funext l
      ext a b
      simp [A₁]
    rw [← e]
    exact h
  have hmap : ∀ Y : Matrix σ σ F,
      (Y.map (algebraMap F K₁)).map (algebraMap K₁ Ω) = Y.map (algebraMap F Ω) := by
    intro Y
    ext i i'
    rfl
  have hA₁Ω : ∀ l, (A₁ l).map (algebraMap K₁ Ω) = (A l).map (algebraMap F Ω) :=
    fun l => hmap (A l)
  have hpt : P₁.map (algebraMap K₁ Ω) *ᵥ η' = P.map (algebraMap F Ω) *ᵥ η := by
    have e : P₁.map (algebraMap K₁ Ω) = P.map (algebraMap F Ω) * R.map (algebraMap K₁ Ω) := by
      show (P.map (algebraMap F K₁) * R).map (algebraMap K₁ Ω) = _
      rw [Matrix.map_mul]
      congr 1
    rw [e, ← Matrix.mulVec_mulVec, hη']
  have hη₁ : ∀ l, (P₁.map (algebraMap K₁ Ω) *ᵥ η') ⬝ᵥ
      ((A₁ l).map (algebraMap K₁ Ω) *ᵥ (P₁.map (algebraMap K₁ Ω) *ᵥ η')) = 0 := by
    intro l
    rw [hpt, hA₁Ω]
    exact hη l
  obtain ⟨s₁, hs₁, hbound⟩ := ih (n - N₁.rank) (by omega) K₁ Ω σ m A₁ hA₁ P₁ hP₁ η' hη₁
  have hmemη : ∀ i, η i ∈ Algebra.adjoin K₁ (Set.range η') := by
    intro i
    rw [← hη']
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    exact Subalgebra.sum_mem _ fun k _ => Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (Algebra.subset_adjoin ⟨k, rfl⟩)
  have htower := trdeg_adjoin_le_add (F := F) (L := K₁) η η' hmemη
  obtain ⟨s, -, hs⟩ := exists_ringKrullDim_quotient_ker_eq (F := F) η
  rw [hs, hK₁, hsu, hs₁] at htower
  have hle : s ≤ su + s₁ := by exact_mod_cast htower
  refine ⟨s, hs, ?_⟩
  omega

theorem ringKrullDim_quotient_eq_coheight {R : Type*} [CommRing R] (p : PrimeSpectrum R) :
    ringKrullDim (R ⧸ p.asIdeal) = Order.coheight p := by
  have hs : PrimeSpectrum.zeroLocus (p.asIdeal : Set R) = Set.Ici p := by
    ext q
    rw [PrimeSpectrum.mem_zeroLocus, Set.mem_Ici]
    exact Iff.rfl
  rw [ringKrullDim_quotient, Order.coheight_eq_krullDim_Ici, hs]

theorem quadricsDimensionOfPolarSlope : QuadricsDimensionOfPolarSlope := by
  intro K _ _ σ _ m A hA
  classical
  set I := Ideal.span (Set.range fun l => quadraticPolynomial (A l)) with hI
  have key : ∀ P : Ideal (MvPolynomial σ K), P.IsPrime → I ≤ P →
      ∃ s : ℕ, ringKrullDim (MvPolynomial σ K ⧸ P) = s ∧ s + m ≤ Fintype.card σ := by
    intro P hP hIP
    let Ω := AlgebraicClosure (FractionRing (MvPolynomial σ K ⧸ P))
    have hι : Function.Injective (algebraMap (MvPolynomial σ K ⧸ P) Ω) := by
      rw [IsScalarTower.algebraMap_eq (MvPolynomial σ K ⧸ P) (FractionRing (MvPolynomial σ K ⧸ P))
        Ω]
      exact (algebraMap (FractionRing (MvPolynomial σ K ⧸ P)) Ω).injective.comp
        (IsFractionRing.injective _ _)
    let ξ : σ → Ω := fun i => algebraMap (MvPolynomial σ K ⧸ P) Ω (Ideal.Quotient.mk P (X i))
    have he : aeval (R := K) ξ = (IsScalarTower.toAlgHom K (MvPolynomial σ K ⧸ P) Ω).comp
        (Ideal.Quotient.mkₐ K P) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [ξ]
    have hker : RingHom.ker (aeval (R := K) ξ) = P := by
      ext g
      rw [RingHom.mem_ker, he, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
        Ideal.Quotient.mkₐ_eq_mk, map_eq_zero_iff _ hι, Ideal.Quotient.eq_zero_iff_mem]
    obtain ⟨s, hdim, htr⟩ := exists_ringKrullDim_quotient_ker_eq (F := K) ξ
    rw [hker] at hdim
    let e := Fintype.equivFin σ
    let P₀ : Matrix σ (Fin (Fintype.card σ)) K := (1 : Matrix σ σ K).submatrix id e.symm
    have hP₀ : P₀.rank = Fintype.card σ := by
      have h := Matrix.rank_submatrix (1 : Matrix σ σ K) (Equiv.refl σ) e.symm
      rw [Matrix.rank_one] at h
      exact h
    let η : Fin (Fintype.card σ) → Ω := ξ ∘ e.symm
    have hPη : P₀.map (algebraMap K Ω) *ᵥ η = ξ := by
      ext i
      simp [P₀, η, Matrix.mulVec, dotProduct, Matrix.one_apply, Equiv.eq_symm_apply]
    have hq : ∀ l, ξ ⬝ᵥ ((A l).map (algebraMap K Ω) *ᵥ ξ) = 0 := by
      intro l
      rw [← aeval_quadraticPolynomial]
      have hmem : quadraticPolynomial (A l) ∈ RingHom.ker (aeval (R := K) ξ) := by
        rw [hker]
        exact hIP (Ideal.subset_span ⟨l, rfl⟩)
      exact RingHom.mem_ker.1 hmem
    obtain ⟨s', hs', hb⟩ := trdeg_bound_of_quadrics (Fintype.card σ) K Ω σ m A hA P₀ hP₀ η
      (fun l => by rw [hPη]; exact hq l)
    have hrange : Set.range η = Set.range ξ := e.symm.surjective.range_comp ξ
    rw [hrange, htr] at hs'
    have hss : s = s' := by exact_mod_cast hs'
    exact ⟨s, hdim, by omega⟩
  rw [ringKrullDim_quotient]
  by_cases hne : Nonempty (PrimeSpectrum.zeroLocus (I : Set (MvPolynomial σ K)))
  · obtain ⟨⟨p, hp⟩⟩ := hne
    obtain ⟨s, -, hs⟩ := key p.asIdeal p.isPrime fun x hx =>
      (PrimeSpectrum.mem_zeroLocus _ _).1 hp hx
    have hle : Order.krullDim (PrimeSpectrum.zeroLocus (I : Set (MvPolynomial σ K))) ≤
        ((Fintype.card σ - m : ℕ) : WithBot ℕ∞) := by
      unfold Order.krullDim
      refine iSup_le fun l => ?_
      obtain ⟨s₁, hdim₁, hs₁⟩ := key l.head.1.asIdeal l.head.1.isPrime fun x hx =>
        (PrimeSpectrum.mem_zeroLocus _ _).1 l.head.2 hx
      let l' := l.map Subtype.val fun _ _ h => h
      have h1 : (l'.length : ℕ∞) ≤ Order.coheight l'.head := Order.length_le_coheight_head
      have h2 : (l.length : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial σ K ⧸ l.head.1.asIdeal) := by
        rw [ringKrullDim_quotient_eq_coheight]
        exact_mod_cast h1
      rw [hdim₁] at h2
      exact h2.trans (by exact_mod_cast (show s₁ ≤ Fintype.card σ - m by omega))
    calc Order.krullDim (PrimeSpectrum.zeroLocus (I : Set (MvPolynomial σ K))) + m
        ≤ ((Fintype.card σ - m : ℕ) : WithBot ℕ∞) + m := add_le_add hle le_rfl
      _ = Fintype.card σ := by
        rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
  · have hempty : IsEmpty (PrimeSpectrum.zeroLocus (I : Set (MvPolynomial σ K))) :=
      not_nonempty_iff.1 hne
    rw [Order.krullDim_eq_bot_iff.2 hempty, WithBot.bot_add]
    exact bot_le

end B0169
