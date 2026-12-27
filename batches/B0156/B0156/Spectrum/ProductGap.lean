module

public import B0156.Sampling.HermitianForm
public import B0156.Spectrum.ProductCoordinates

@[expose] public section

namespace B0156

open Matrix Finset
open scoped MatrixOrder ComplexOrder

section Columns

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian)

lemma mulVec_eigenvectorUnitary_column (p : ι) :
    A *ᵥ (fun i => (hA.eigenvectorUnitary : Matrix ι ι ℂ) i p) =
      (hA.eigenvalues p : ℂ) • fun i => (hA.eigenvectorUnitary : Matrix ι ι ℂ) i p := by
  set U := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU : star U * U = 1 := (star_mul_unitary hA)
  have hcol : (fun i => U i p) = U *ᵥ Pi.single p 1 := by
    ext i
    simp [mulVec, dotProduct, Pi.single_apply]
  have hAe := (eq_conj_diagonal hA)
  calc A *ᵥ (fun i => U i p) =
        (U * diagonal (fun i => (hA.eigenvalues i : ℂ)) * star U) *ᵥ (U *ᵥ Pi.single p 1) := by
        rw [← hAe, ← hcol]
    _ = (U * diagonal (fun i => (hA.eigenvalues i : ℂ))) *ᵥ Pi.single p 1 := by
        rw [mulVec_mulVec, Matrix.mul_assoc (U * _), hU, Matrix.mul_one]
    _ = _ := by
        ext i
        simp [mulVec, dotProduct, mul_diagonal, Pi.single_apply, mul_comm]

lemma sum_normSq_eigenvectorUnitary_column (p : ι) :
    ∑ i, Complex.normSq ((hA.eigenvectorUnitary : Matrix ι ι ℂ) i p) = 1 := by
  set U := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hcol : (fun i => U i p) = U *ᵥ Pi.single p 1 := by
    ext i
    simp [mulVec, dotProduct, Pi.single_apply]
  have h := star_dotProduct_unitary (star_mul_unitary hA) (Pi.single p (1 : ℂ)) (Pi.single p 1)
  rw [← hcol] at h
  have h2 := congrArg Complex.re h
  rw [re_star_dotProduct_self, re_star_dotProduct_self] at h2
  rw [h2]
  simp [Pi.single_apply, apply_ite]

lemma re_star_dotProduct_mulVec_column (p : ι) :
    (star (fun i => (hA.eigenvectorUnitary : Matrix ι ι ℂ) i p) ⬝ᵥ
      (A *ᵥ fun i => (hA.eigenvectorUnitary : Matrix ι ι ℂ) i p)).re = hA.eigenvalues p := by
  rw [mulVec_eigenvectorUnitary_column, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul,
    re_star_dotProduct_self, sum_normSq_eigenvectorUnitary_column, mul_one]

end Columns

section Interchange

variable {m : ℕ}

def DependsOnlyOnCard (f : Config m → ℂ) : Prop := ∀ X Y : Config m, X.card = Y.card → f X = f Y

theorem dependsOnlyOnCard_of_insert (f : Config m → ℂ)
    (h : ∀ (U : Config m) (t t' : Fin m), t ∉ U → t' ∉ U → f (insert t U) = f (insert t' U)) :
    DependsOnlyOnCard f := by
  suffices key : ∀ (k : ℕ) (X Y : Config m), (X \ Y).card = k → X.card = Y.card → f X = f Y from
    fun X Y hXY => key _ X Y rfl hXY
  intro k
  induction k with
  | zero =>
    intro X Y hk hc
    have hsub : X ⊆ Y := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hk)
    rw [eq_of_subset_of_card_le hsub hc.ge]
  | succ k ih =>
    intro X Y hk hc
    obtain ⟨t, ht⟩ : (X \ Y).Nonempty := card_pos.mp (by omega)
    have hYX : (Y \ X).card = (X \ Y).card := by
      have h1 := card_sdiff_add_card_inter X Y
      have h2 := card_sdiff_add_card_inter Y X
      rw [inter_comm] at h2
      omega
    obtain ⟨t', ht'⟩ : (Y \ X).Nonempty := card_pos.mp (by omega)
    obtain ⟨htX, htY⟩ := mem_sdiff.mp ht
    obtain ⟨ht'Y, ht'X⟩ := mem_sdiff.mp ht'
    have hU1 : t ∉ X.erase t := notMem_erase t X
    have hU2 : t' ∉ X.erase t := fun h => ht'X (mem_of_mem_erase h)
    have e1 : f X = f (insert t' (X.erase t)) := by
      rw [← h (X.erase t) t t' hU1 hU2, insert_erase htX]
    rw [e1]
    refine ih _ Y ?_ ?_
    · have e2 : insert t' (X.erase t) \ Y = (X \ Y).erase t := by
        ext x
        simp only [mem_sdiff, mem_insert, mem_erase]
        constructor
        · rintro ⟨hx | ⟨hxt, hxX⟩, hxY⟩
          · exact absurd (show x ∈ Y by rw [hx]; exact ht'Y) hxY
          · exact ⟨hxt, hxX, hxY⟩
        · rintro ⟨hxt, hxX, hxY⟩
          exact ⟨Or.inr ⟨hxt, hxX⟩, hxY⟩
      rw [e2, card_erase_of_mem ht, hk]
      omega
    · rw [card_insert_of_notMem hU2, card_erase_of_mem htX]
      have := card_pos.mpr ⟨t, htX⟩
      omega

lemma exchangeEnergy_eq_zero_of_dependsOnlyOnCard {f : Config m → ℂ} (hf : DependsOnlyOnCard f)
    (t t' : Fin m) : exchangeEnergy (fun _ => 1) f t t' = 0 := by
  unfold exchangeEnergy
  refine sum_eq_zero fun U _ => ?_
  split_ifs with h
  · rw [hf (insert t U) (insert t' U) (by rw [card_insert_of_notMem h.1,
      card_insert_of_notMem h.2]), sub_self, Complex.normSq_zero]
  · rfl

lemma two_mul_re_star_dotProduct_interchangeLaplacian (f : Config m → ℂ) :
    2 * (star f ⬝ᵥ (interchangeLaplacian m *ᵥ f)).re =
      ∑ t, ∑ t', exchangeEnergy (fun _ => 1) f t t' := by
  rw [sum_exchangeEnergy_one, re_star_dotProduct_interchangeLaplacian]
  ring

lemma posSemidef_interchangeLaplacian (m : ℕ) : (interchangeLaplacian m).PosSemidef := by
  refine posSemidef_of_hermitianForm_nonneg (isHermitian_interchangeLaplacian m) fun f => ?_
  have h := two_mul_re_star_dotProduct_interchangeLaplacian f
  have h0 : 0 ≤ ∑ t, ∑ t', exchangeEnergy (fun _ => 1) f t t' :=
    sum_nonneg fun t _ => sum_nonneg fun t' _ => exchangeEnergy_nonneg _ _ _ _
  unfold hermitianForm
  linarith

lemma interchangeLaplacian_mulVec_eq_zero {f : Config m → ℂ} (hf : DependsOnlyOnCard f) :
    interchangeLaplacian m *ᵥ f = 0 := by
  refine (posSemidef_interchangeLaplacian m).dotProduct_mulVec_zero_iff.mp ?_
  have h := two_mul_re_star_dotProduct_interchangeLaplacian f
  simp only [exchangeEnergy_eq_zero_of_dependsOnlyOnCard hf, sum_const_zero] at h
  refine Complex.ext ?_ ?_
  · rw [Complex.zero_re]
    linarith
  · rw [Complex.zero_im]
    exact im_star_dotProduct_mulVec_self (isHermitian_interchangeLaplacian m) f

lemma dependsOnlyOnCard_raisingOperator {f : Config m → ℂ} (hf : DependsOnlyOnCard f) :
    DependsOnlyOnCard (raisingOperator f) := by
  intro X Y hXY
  rw [raisingOperator_apply, raisingOperator_apply]
  rcases X.eq_empty_or_nonempty with hX | ⟨i, hi⟩
  · have hY : Y = ∅ := card_eq_zero.mp (by rw [← hXY, hX, card_empty])
    rw [hX, hY]
  · obtain ⟨j, hj⟩ : Y.Nonempty := card_pos.mp (by rw [← hXY]; exact card_pos.mpr ⟨i, hi⟩)
    have h1 : ∀ k ∈ X, f (X.erase k) = f (X.erase i) := fun k hk =>
      hf _ _ (by rw [card_erase_of_mem hk, card_erase_of_mem hi])
    have h2 : ∀ k ∈ Y, f (Y.erase k) = f (X.erase i) := fun k hk =>
      hf _ _ (by rw [card_erase_of_mem hk, card_erase_of_mem hi, hXY])
    rw [sum_congr rfl h1, sum_congr rfl h2, sum_const, sum_const, hXY]

lemma dependsOnlyOnCard_of_isHomogeneous_zero {φ : Config m → ℂ} (hφ : IsHomogeneous 0 φ) :
    DependsOnlyOnCard φ := by
  intro X Y hXY
  by_cases hX : X.card = 0
  · have hY : Y.card = 0 := by rw [← hXY]; exact hX
    rw [card_eq_zero.mp hX, card_eq_zero.mp hY]
  · rw [hφ X hX, hφ Y fun h => hX (hXY.trans h)]

lemma dependsOnlyOnCard_pow_raisingOperator {φ : Config m → ℂ} (hφ : DependsOnlyOnCard φ)
    (r : ℕ) : DependsOnlyOnCard ((raisingOperator ^ r) φ) := by
  induction r with
  | zero => simpa using hφ
  | succ r ih =>
    rw [pow_succ']
    exact dependsOnlyOnCard_raisingOperator ih

noncomputable def interchangeEigenvectors (m : ℕ) : Matrix (Config m) (Config m) ℂ :=
  ((isHermitian_interchangeLaplacian m).eigenvectorUnitary : Matrix (Config m) (Config m) ℂ)

noncomputable def interchangeEigenvalues (m : ℕ) : Config m → ℝ :=
  (isHermitian_interchangeLaplacian m).eigenvalues

lemma interchangeEigenvectors_mul_star (m : ℕ) :
    interchangeEigenvectors m * star (interchangeEigenvectors m) = 1 :=
  (unitary_mul_star (isHermitian_interchangeLaplacian m))

lemma re_star_dotProduct_interchangeEigenvectors (p : Config m) :
    (star (fun X => interchangeEigenvectors m X p) ⬝ᵥ
      (interchangeLaplacian m *ᵥ fun X => interchangeEigenvectors m X p)).re =
        interchangeEigenvalues m p :=
  re_star_dotProduct_mulVec_column (isHermitian_interchangeLaplacian m) p

theorem dependsOnlyOnCard_interchangeEigenvectors {p : Config m}
    (hp : interchangeEigenvalues m p = 0) :
    DependsOnlyOnCard (fun X => interchangeEigenvectors m X p) := by
  set c := fun X => interchangeEigenvectors m X p
  have h := two_mul_re_star_dotProduct_interchangeLaplacian c
  rw [re_star_dotProduct_interchangeEigenvectors, hp, mul_zero] at h
  have h0 := (sum_eq_zero_iff_of_nonneg fun t _ => sum_nonneg fun t' _ =>
    exchangeEnergy_nonneg _ _ _ _).mp h.symm
  refine dependsOnlyOnCard_of_insert c fun U t t' ht ht' => ?_
  have h1 := (sum_eq_zero_iff_of_nonneg fun t' _ => exchangeEnergy_nonneg _ _ _ _).mp
    (h0 t (mem_univ t)) t' (mem_univ t')
  unfold exchangeEnergy at h1
  have h2 := (sum_eq_zero_iff_of_nonneg fun U _ => by
    split_ifs
    · exact Complex.normSq_nonneg _
    · exact le_refl 0).mp h1 U (mem_univ U)
  rw [ite_eq_left ⟨ht, ht'⟩, Complex.ofReal_one, one_mul, one_mul, Complex.normSq_eq_zero,
    sub_eq_zero] at h2
  exact h2

theorem interchangeEigenvalues_eq_zero_or (p : Config m) :
    interchangeEigenvalues m p = 0 ∨ (0 < m ∧ (m : ℝ) ≤ interchangeEigenvalues m p) := by
  by_cases hp : interchangeEigenvalues m p = 0
  · exact Or.inl hp
  right
  set c := fun X => interchangeEigenvectors m X p
  have hN := isHermitian_interchangeLaplacian m
  have hform : (star c ⬝ᵥ (interchangeLaplacian m *ᵥ c)).re = interchangeEigenvalues m p :=
    re_star_dotProduct_interchangeEigenvectors p
  have hNc : interchangeLaplacian m *ᵥ c = (interchangeEigenvalues m p : ℂ) • c :=
    mulVec_eigenvectorUnitary_column hN p
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      have h := two_mul_re_star_dotProduct_interchangeLaplacian c
      rw [hform] at h
      simp only [univ_eq_empty, sum_empty] at h
      exact absurd (by linarith) hp
    · exact h0
  · let S : Submodule ℂ (Config m → ℂ) :=
      { carrier := {g | star c ⬝ᵥ g = 0}
        add_mem' := fun {x y} hx hy => by
          have hx' : star c ⬝ᵥ x = 0 := hx
          have hy' : star c ⬝ᵥ y = 0 := hy
          show star c ⬝ᵥ (x + y) = 0
          rw [dotProduct_add, hx', hy', add_zero]
        zero_mem' := dotProduct_zero _
        smul_mem' := fun r x hx => by
          have hx' : star c ⬝ᵥ x = 0 := hx
          show star c ⬝ᵥ (r • x) = 0
          rw [dotProduct_smul, hx', smul_zero] }
    have hle : raisingSpan (n := m) 1 ≤ S := by
      unfold raisingSpan
      rw [Submodule.span_le]
      rintro _ ⟨i, hi, r, φ, hφ, rfl⟩
      have hi0 : i = 0 := by omega
      subst hi0
      have hd :=
        dependsOnlyOnCard_pow_raisingOperator (dependsOnlyOnCard_of_isHomogeneous_zero hφ) r
      show star c ⬝ᵥ (raisingOperator ^ r) φ = 0
      have h0 := interchangeLaplacian_mulVec_eq_zero hd
      have hswap : star c ⬝ᵥ (interchangeLaplacian m *ᵥ (raisingOperator ^ r) φ) =
          star (interchangeLaplacian m *ᵥ c) ⬝ᵥ (raisingOperator ^ r) φ := by
        rw [star_mulVec, hN.eq, dotProduct_mulVec]
      rw [h0, dotProduct_zero, hNc, star_smul, smul_dotProduct, Complex.star_def,
        Complex.conj_ofReal, smul_eq_mul] at hswap
      rcases mul_eq_zero.mp hswap.symm with h | h
      · exact absurd (Complex.ofReal_eq_zero.mp h) hp
      · exact h
    have hperp : c ∈ perpSpace (raisingSpan (n := m) 1) := fun g hg => by
      have h1 : star c ⬝ᵥ g = 0 := hle hg
      rw [← star_dotProduct_swap c g, h1, star_zero]
    have hgap := gap_of_mem_perpSpace 1 hperp
    rw [← re_star_dotProduct_interchangeLaplacian, hform] at hgap
    have hc1 : sqNorm c = 1 := sum_normSq_eigenvectorUnitary_column hN p
    rw [hc1] at hgap
    push_cast at hgap
    linarith

lemma interchangeEigenvalues_nonneg (p : Config m) : 0 ≤ interchangeEigenvalues m p := by
  rcases interchangeEigenvalues_eq_zero_or p with h | ⟨_, h⟩
  · exact h.ge
  · exact le_trans (Nat.cast_nonneg m) h

end Interchange

section Product

variable {v a b : ℕ} (L : Finset (Fin v)) (ha : L.card = a) (hb : Lᶜ.card = b)

noncomputable def interchangeCoefficients : (Config v → ℂ) →ₗ[ℂ] (Config a × Config b → ℂ) :=
  productCoefficients L ha hb (interchangeEigenvectors a) (interchangeEigenvectors b)

theorem sum_normSq_interchangeCoefficients (f : Config v → ℂ) :
    ∑ k, Complex.normSq (interchangeCoefficients L ha hb f k) = ∑ U, Complex.normSq (f U) :=
  sum_normSq_productCoefficients L ha hb (interchangeEigenvectors_mul_star a)
    (interchangeEigenvectors_mul_star b) f

lemma sum_sum_mul_sum_eq {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (c : ℝ)
    (E : γ → α → β → ℝ) :
    ∑ t, ∑ t', c * ∑ V, E V t t' = c * ∑ V, ∑ t, ∑ t', E V t t' := by
  calc ∑ t, ∑ t', c * ∑ V, E V t t' = ∑ t, ∑ t', ∑ V, c * E V t t' := by simp only [mul_sum]
    _ = ∑ t, ∑ V, ∑ t', c * E V t t' := sum_congr rfl fun t _ => sum_comm
    _ = ∑ V, ∑ t, ∑ t', c * E V t t' := sum_comm
    _ = c * ∑ V, ∑ t, ∑ t', E V t t' := by simp only [mul_sum]

lemma mul_sum_two_mul_sum_eq {β γ : Type*} [Fintype β] [Fintype γ] (c : ℝ) (d : β → ℝ)
    (N : γ → β → ℝ) :
    c * ∑ V, 2 * ∑ p, d p * N V p = 2 * c * ∑ p, d p * ∑ V, N V p := by
  calc c * ∑ V, 2 * ∑ p, d p * N V p = ∑ V, ∑ p, c * (2 * (d p * N V p)) := by
        simp only [mul_sum]
    _ = ∑ p, ∑ V, c * (2 * (d p * N V p)) := sum_comm
    _ = 2 * c * ∑ p, d p * ∑ V, N V p := by
        simp only [mul_sum]
        exact sum_congr rfl fun p _ => sum_congr rfl fun V _ => by ring

lemma sum_exchangeEnergy_one_eq_interchangeEigenvalues {m : ℕ} (φ : Config m → ℂ) :
    ∑ t, ∑ t', exchangeEnergy (fun _ => 1) φ t t' =
      2 * ∑ p, interchangeEigenvalues m p *
        Complex.normSq ((star (interchangeEigenvectors m) *ᵥ φ) p) :=
  sum_exchangeEnergy_one_eq_eigenvalues m φ

theorem sum_left_exchangeEnergy_eq (s : Fin v → ℝ) {α : ℝ} (hsL : ∀ i ∈ L, s i = α)
    (f : Config v → ℂ) :
    ∑ i ∈ L, ∑ i' ∈ L, exchangeEnergy s f i i' = 2 * α ^ 2 * ∑ p, ∑ q,
      interchangeEigenvalues a p * Complex.normSq (interchangeCoefficients L ha hb f (p, q)) := by
  simp only [sum_mem_eq_sum_leftEmbedding L ha, exchangeEnergy_leftEmbedding L ha hb s hsL]
  rw [sum_sum_mul_sum_eq]
  simp only [sum_exchangeEnergy_one_eq_interchangeEigenvalues]
  rw [mul_sum_two_mul_sum_eq]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_sum]
  congr 1
  exact (sum_normSq_productCoefficients_left L ha hb (interchangeEigenvectors_mul_star b) f
    p).symm

theorem sum_right_exchangeEnergy_eq (s : Fin v → ℝ) {β : ℝ} (hsR : ∀ i ∉ L, s i = β)
    (f : Config v → ℂ) :
    ∑ i ∈ Lᶜ, ∑ i' ∈ Lᶜ, exchangeEnergy s f i i' = 2 * β ^ 2 * ∑ p, ∑ q,
      interchangeEigenvalues b q * Complex.normSq (interchangeCoefficients L ha hb f (p, q)) := by
  simp only [sum_compl_eq_sum_rightEmbedding L hb, exchangeEnergy_rightEmbedding L ha hb s hsR]
  rw [sum_sum_mul_sum_eq]
  simp only [sum_exchangeEnergy_one_eq_interchangeEigenvalues]
  rw [mul_sum_two_mul_sum_eq]
  congr 1
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [← mul_sum]
  congr 1
  exact (sum_normSq_productCoefficients_right L ha hb (interchangeEigenvectors_mul_star a) f
    q).symm

end Product

end B0156
