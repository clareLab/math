module

public import B0169.QuadricSequence
public import B0169.BilinearSlope
public import B0169.QuadraticPolynomial
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

namespace B0169

open Module MvPolynomial Matrix

def QuadricsRegularOverAlgebraicallyClosedField : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (V : Type) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (ι : Type) [Fintype ι] (e : Basis ι K V)
    (B : Submodule K (V →ₗ[K] V →ₗ[K] K)) (b : ℕ) (β : Fin b → V →ₗ[K] V →ₗ[K] K),
    HasSlopeGT B 160 → (∀ i, β i ∈ B) → LinearIndependent K β →
      RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin 5 × ι) K)
        (List.ofFn (quadricSequence e β))

theorem pair_injective : ∀ j j' : Fin 10, pairFirst j = pairFirst j' →
    pairSecond j = pairSecond j' → j = j' := by
  decide

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]

theorem rank_of_apply_basis [DecidableEq ι] (e : Basis ι K V) (γ : V →ₗ[K] V →ₗ[K] K) :
    (Matrix.of fun k l => γ (e k) (e l)).rank = finrank K (LinearMap.range γ) := by
  have h : LinearMap.toMatrix e e.dualBasis γ = (Matrix.of fun k l => γ (e k) (e l))ᵀ := by
    ext i j
    rw [LinearMap.toMatrix_apply, Basis.dualBasis_repr]
    rfl
  rw [← Matrix.rank_transpose, ← h, Matrix.rank_eq_finrank_range_toLin _ e.dualBasis e,
    Matrix.toLin_toMatrix]

noncomputable def pairMatrix (e : Basis ι K V) (β : V →ₗ[K] V →ₗ[K] K) (a c : Fin 5) :
    Matrix (Fin 5 × ι) (Fin 5 × ι) K :=
  Matrix.of fun x y => if x.1 = a then if y.1 = c then β (e x.2) (e y.2) else 0 else 0

theorem quadraticPolynomial_pairMatrix (e : Basis ι K V) (β : V →ₗ[K] V →ₗ[K] K)
    (a c : Fin 5) : quadraticPolynomial (pairMatrix e β a c) = bilinearPolynomial e β a c := by
  unfold quadraticPolynomial bilinearPolynomial
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single c]
    · refine Finset.sum_congr rfl fun l _ => ?_
      simp [pairMatrix]
    · intro c' _ hc'
      refine Finset.sum_eq_zero fun l _ => ?_
      simp [pairMatrix, hc']
    · intro h
      exact absurd (Finset.mem_univ c) h
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun y _ => ?_
    simp [pairMatrix, ha']
  · intro h
    exact absurd (Finset.mem_univ a) h

noncomputable def quadricMatrix (e : Basis ι K V) {b : ℕ} (β : Fin b → V →ₗ[K] V →ₗ[K] K)
    (t : Fin (10 * b)) : Matrix (Fin 5 × ι) (Fin 5 × ι) K :=
  pairMatrix e (β (finProdFinEquiv.symm t).2) (pairFirst (finProdFinEquiv.symm t).1)
    (pairSecond (finProdFinEquiv.symm t).1)

theorem quadraticPolynomial_quadricMatrix (e : Basis ι K V) {b : ℕ}
    (β : Fin b → V →ₗ[K] V →ₗ[K] K) (t : Fin (10 * b)) :
    quadraticPolynomial (quadricMatrix e β t) = quadricSequence e β t :=
  quadraticPolynomial_pairMatrix e _ _ _

omit [Fintype ι] in
theorem pairMatrix_apply_eq_zero (e : Basis ι K V) (β : V →ₗ[K] V →ₗ[K] K) {j j' : Fin 10}
    (h : j' ≠ j) (k l : ι) :
    pairMatrix e β (pairFirst j') (pairSecond j') (pairFirst j, k) (pairSecond j, l) = 0 := by
  simp only [pairMatrix, Matrix.of_apply]
  split_ifs with h1 h2
  · exact absurd (pair_injective j' j h1.symm h2.symm) h
  · rfl
  · rfl

omit [Fintype ι] in
theorem pairMatrix_transpose_apply_eq_zero (e : Basis ι K V) (β : V →ₗ[K] V →ₗ[K] K)
    (j j' : Fin 10) (k l : ι) :
    pairMatrix e β (pairFirst j') (pairSecond j') (pairSecond j, l) (pairFirst j, k) = 0 := by
  simp only [pairMatrix, Matrix.of_apply]
  split_ifs with h1 h2
  · have a1 := pairFirst_lt_pairSecond j
    have a2 := pairFirst_lt_pairSecond j'
    rw [h1] at a1
    rw [← h2] at a2
    exact absurd (a1.trans a2) (lt_irrefl _)
  · rfl
  · rfl

omit [Fintype ι] in
theorem quadricMatrix_add_transpose_apply (e : Basis ι K V) {b : ℕ}
    (β : Fin b → V →ₗ[K] V →ₗ[K] K) (t : Fin (10 * b)) (j : Fin 10) (k l : ι) :
    (quadricMatrix e β t + (quadricMatrix e β t)ᵀ) (pairFirst j, k) (pairSecond j, l) =
      if (finProdFinEquiv.symm t).1 = j then β (finProdFinEquiv.symm t).2 (e k) (e l) else 0 := by
  rw [Matrix.add_apply, Matrix.transpose_apply]
  unfold quadricMatrix
  rw [pairMatrix_transpose_apply_eq_zero, add_zero]
  split_ifs with h
  · rw [h]
    simp only [pairMatrix, Matrix.of_apply, ↓reduceIte]
  · exact pairMatrix_apply_eq_zero e _ h k l

theorem sum_finProdFinEquiv_ite {b : ℕ} (g : Fin (10 * b) → K) (j : Fin 10) :
    ∑ t, (if (finProdFinEquiv.symm t).1 = j then g t else 0) =
      ∑ i, g (finProdFinEquiv (j, i)) := by
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · exact Finset.sum_congr rfl fun i _ => by simp
  · intro j' _ hj'
    exact Finset.sum_eq_zero fun i _ => by simp [hj']
  · intro h
    exact absurd (Finset.mem_univ j) h

omit [Fintype ι] in
theorem polar_apply (e : Basis ι K V) {b : ℕ} (β : Fin b → V →ₗ[K] V →ₗ[K] K)
    (v : Fin (10 * b) → K) (j : Fin 10) (k l : ι) :
    (∑ t, v t • (quadricMatrix e β t + (quadricMatrix e β t)ᵀ)) (pairFirst j, k)
        (pairSecond j, l) =
      ∑ i, v (finProdFinEquiv (j, i)) * β i (e k) (e l) := by
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, quadricMatrix_add_transpose_apply, mul_ite,
    mul_zero]
  rw [sum_finProdFinEquiv_ite]
  simp

theorem polarSlope (e : Basis ι K V) (B : Submodule K (V →ₗ[K] V →ₗ[K] K)) {b : ℕ}
    (β : Fin b → V →ₗ[K] V →ₗ[K] K) (hB : HasSlopeGT B 160) (hβB : ∀ i, β i ∈ B)
    (hβ : LinearIndependent K β) (D : Submodule K (Fin (10 * b) → K)) (hD : D ≠ ⊥) :
    ∃ v ∈ D, 16 * finrank K D <
      (∑ t, v t • (quadricMatrix e β t + (quadricMatrix e β t).transpose)).rank := by
  classical
  let ρ : Fin 10 → (Fin (10 * b) → K) →ₗ[K] (Fin b → K) :=
    fun j => LinearMap.funLeft K K fun i => finProdFinEquiv (j, i)
  let f : D →ₗ[K] ((j : Fin 10) → D.map (ρ j)) :=
    LinearMap.pi fun j => (ρ j).restrict (q := D.map (ρ j)) fun x hx => Submodule.mem_map_of_mem hx
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    apply Subtype.ext
    funext t
    obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective t
    have h1 := congrArg (fun g => ((g j : D.map (ρ j)) : Fin b → K) i) hx
    simpa [f, ρ, LinearMap.funLeft_apply] using h1
  have hle := LinearMap.finrank_le_finrank_of_injective hf
  rw [Module.finrank_pi_fintype] at hle
  obtain ⟨j, hj⟩ : ∃ j, finrank K D ≤ 10 * finrank K (D.map (ρ j)) := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ j : Fin 10, 10 * finrank K (D.map (ρ j)) < ∑ _j : Fin 10, finrank K D :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => hcon j
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at h1
    omega
  have hd : 1 ≤ finrank K D := Nat.one_le_iff_ne_zero.2 fun h => hD (Submodule.finrank_eq_zero.1 h)
  have hΓ := linearIndependent_iff_injective_fintypeLinearCombination.1 hβ
  set Dj := (D.map (ρ j)).map (Fintype.linearCombination K β)
  have hDjB : Dj ≤ B := by
    rintro _ ⟨c, _, rfl⟩
    rw [Fintype.linearCombination_apply]
    exact B.sum_mem fun l _ => B.smul_mem _ (hβB l)
  have hfin : finrank K Dj = finrank K (D.map (ρ j)) :=
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hΓ _)).symm
  have hDj0 : Dj ≠ ⊥ := by
    intro h
    have h1 : finrank K Dj = 0 := by
      rw [h]
      exact finrank_bot K _
    omega
  obtain ⟨γ, hγ, hrk⟩ := hB Dj hDjB hDj0
  obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.1 hγ
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 hc
  refine ⟨v, hv, ?_⟩
  have hsub : (∑ t, v t • (quadricMatrix e β t + (quadricMatrix e β t).transpose)).submatrix
      (fun k => (pairFirst j, k)) (fun l => (pairSecond j, l)) =
      Matrix.of fun k l => (Fintype.linearCombination K β (ρ j v)) (e k) (e l) := by
    ext k l
    rw [Matrix.submatrix_apply, polar_apply, Matrix.of_apply, Fintype.linearCombination_apply]
    simp [ρ, LinearMap.funLeft_apply, LinearMap.sum_apply]
  have h1 := Matrix.rank_submatrix_le
    (∑ t, v t • (quadricMatrix e β t + (quadricMatrix e β t).transpose))
    (fun k => (pairFirst j, k)) (fun l => (pairSecond j, l))
  rw [hsub, rank_of_apply_basis] at h1
  rw [hfin] at hrk
  omega

theorem quadricsRegularOverAlgebraicallyClosedField_of_polarSlope
    (h : QuadricsRegularOfPolarSlope) : QuadricsRegularOverAlgebraicallyClosedField := by
  intro K _ _ V _ _ _ ι _ e B b β hB hβB hβ
  classical
  have h1 := h K (Fin 5 × ι) (10 * b) (quadricMatrix e β) (polarSlope e B β hB hβB hβ)
  have e1 : (fun l => quadraticPolynomial (quadricMatrix e β l)) = quadricSequence e β :=
    funext fun t => quadraticPolynomial_quadricMatrix e β t
  rw [e1] at h1
  exact h1

end B0169
