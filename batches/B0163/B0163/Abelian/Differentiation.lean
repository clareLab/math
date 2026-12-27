module

public import B0163.Subspace.MatrixAction
public import B0163.RationalFunction.Derivation
public import B0163.RationalFunction.Specialization
public import B0163.Rank.Extension
public import Mathlib.Algebra.MvPolynomial.PDeriv

@[expose] public section

namespace B0163

open Matrix MvPolynomial

variable {k : Type*} [Field k] {σ : Type*}

variable (k σ) in
noncomputable def constantEmbedding : k →+* FractionRing (MvPolynomial σ k) :=
  (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k))).comp C

variable (k) in
noncomputable def indeterminate (u : σ) : FractionRing (MvPolynomial σ k) :=
  algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) (X u)

section Derivative

variable [DecidableEq σ]

omit [DecidableEq σ] in
theorem pderiv_add_apply' (u : σ) (a b : MvPolynomial σ k) :
    pderiv u (a + b) = pderiv u a + pderiv u b :=
  map_add _ _ _

omit [DecidableEq σ] in
theorem pderiv_mul_apply' (u : σ) (a b : MvPolynomial σ k) :
    pderiv u (a * b) = a * pderiv u b + b * pderiv u a := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

noncomputable def partialDerivation (u : σ) (x : FractionRing (MvPolynomial σ k)) :
    FractionRing (MvPolynomial σ k) :=
  fractionDerivation (A := MvPolynomial σ k) (fun a => pderiv u a) x

omit [DecidableEq σ] in
theorem partialDerivation_mul (u : σ) (x y : FractionRing (MvPolynomial σ k)) :
    partialDerivation u (x * y) = x * partialDerivation u y + y * partialDerivation u x :=
  fractionDerivation_mul (pderiv_mul_apply' u) x y

omit [DecidableEq σ] in
theorem partialDerivation_algebraMap (u : σ) (a : MvPolynomial σ k) :
    partialDerivation u (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) a) =
      algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) (pderiv u a) :=
  fractionDerivation_algebraMap (pderiv_mul_apply' u) a

omit [DecidableEq σ] in
theorem partialDerivation_constantEmbedding (u : σ) (x : k) :
    partialDerivation u (constantEmbedding k σ x) = 0 := by
  rw [constantEmbedding, RingHom.comp_apply, partialDerivation_algebraMap, pderiv_C, map_zero]

theorem partialDerivation_indeterminate (u v : σ) :
    partialDerivation u (indeterminate k v) = if v = u then 1 else 0 := by
  rw [indeterminate, partialDerivation_algebraMap, pderiv_X, Pi.single_apply]
  split_ifs <;> simp

omit [DecidableEq σ] in
theorem partialDerivation_matrix_mul (u : σ) {m n o : Type*} [Fintype n]
    (M : Matrix m n (FractionRing (MvPolynomial σ k)))
    (N : Matrix n o (FractionRing (MvPolynomial σ k))) :
    (M * N).map (partialDerivation u) =
      M.map (partialDerivation u) * N + M * N.map (partialDerivation u) :=
  fractionDerivation_matrix_mul (pderiv_add_apply' u) (pderiv_mul_apply' u) M N

omit [DecidableEq σ] in
theorem partialDerivation_matrix_sub (u : σ) {m n : Type*}
    (M N : Matrix m n (FractionRing (MvPolynomial σ k))) :
    (M - N).map (partialDerivation u) =
      M.map (partialDerivation u) - N.map (partialDerivation u) :=
  fractionDerivation_matrix_sub (pderiv_add_apply' u) (pderiv_mul_apply' u) M N

omit [DecidableEq σ] in
theorem partialDerivation_matrix_sum (u : σ) {m n α : Type*} (s : Finset α)
    (M : α → Matrix m n (FractionRing (MvPolynomial σ k))) :
    (∑ i ∈ s, M i).map (partialDerivation u) = ∑ i ∈ s, (M i).map (partialDerivation u) := by
  ext a b
  simp only [Matrix.map_apply, Matrix.sum_apply]
  exact map_sum (fractionDerivationHom (A := MvPolynomial σ k)
    (K := FractionRing (MvPolynomial σ k)) (pderiv_add_apply' u) (pderiv_mul_apply' u))
    (fun i => M i a b) s

omit [DecidableEq σ] in
theorem partialDerivation_matrix_constantEmbedding (u : σ) {m n : Type*} (M : Matrix m n k) :
    (M.map (constantEmbedding k σ)).map (partialDerivation u) = 0 := by
  ext a b
  simp [partialDerivation_constantEmbedding]

theorem partialDerivation_smul_constantEmbedding (u v : σ) {m n : Type*} (M : Matrix m n k) :
    (indeterminate k v • M.map (constantEmbedding k σ)).map (partialDerivation u) =
      (if v = u then (1 : FractionRing (MvPolynomial σ k)) else 0) •
        M.map (constantEmbedding k σ) := by
  ext a b
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, partialDerivation_mul,
    partialDerivation_constantEmbedding, partialDerivation_indeterminate, mul_zero, zero_add]
  rw [mul_comm]

theorem partialDerivation_generic_sum (P : Finset σ) {m n : Type*} (B : σ → Matrix m n k)
    {u : σ} (hu : u ∈ P) :
    (∑ v ∈ P, indeterminate k v • (B v).map (constantEmbedding k σ)).map (partialDerivation u) =
      (B u).map (constantEmbedding k σ) := by
  rw [partialDerivation_matrix_sum]
  simp only [partialDerivation_smul_constantEmbedding, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq' P u, ite_eq_left hu]

end Derivative

section Specialization

variable {K : Type*} [Field K] [Algebra (MvPolynomial σ k) K] [IsFractionRing (MvPolynomial σ k) K]

theorem exists_forall_mem_regularAt [Infinite k] {α : Type*} [Fintype α] (f : α → K) :
    ∃ c : σ → k, ∀ a, f a ∈ regularAt K c := by
  classical
  choose p q hq hpq using fun a => IsFractionRing.div_surjective (A := MvPolynomial σ k) (f a)
  obtain ⟨c, hc⟩ := exists_eval_ne_zero (Finset.univ.image q) (by
    intro x hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    exact nonZeroDivisors.ne_zero (hq a))
  exact ⟨c, fun a => ⟨p a, q a, hc _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)),
    (hpq a).symm⟩⟩

theorem matrix_mul_mem_regularAt {c : σ → k} {m n o : Type*} [Fintype n] (M : Matrix m n K)
    (N : Matrix n o K) (hM : ∀ i j, M i j ∈ regularAt K c) (hN : ∀ i j, N i j ∈ regularAt K c)
    (i : m) (j : o) : (M * N) i j ∈ regularAt K c := by
  rw [Matrix.mul_apply]
  exact Subring.sum_mem _ fun l _ => Subring.mul_mem _ (hM i l) (hN l j)

theorem map_evalAt_mul {c : σ → k} {m n o : Type*} [Fintype n] (M : Matrix m n K)
    (N : Matrix n o K) (hM : ∀ i j, M i j ∈ regularAt K c) (hN : ∀ i j, N i j ∈ regularAt K c) :
    (M * N).map (evalAt K c) = M.map (evalAt K c) * N.map (evalAt K c) := by
  set MR : Matrix m n (regularAt K c) := Matrix.of fun i j => ⟨M i j, hM i j⟩
  set NR : Matrix n o (regularAt K c) := Matrix.of fun i j => ⟨N i j, hN i j⟩
  have hMR : M = MR.map (regularAt K c).subtype := by
    ext i j
    rfl
  have hNR : N = NR.map (regularAt K c).subtype := by
    ext i j
    rfl
  rw [hMR, hNR, ← Matrix.map_mul, Matrix.map_map, Matrix.map_map, Matrix.map_map]
  exact Matrix.map_mul (f := evalAtHom K c) (L := MR) (M := NR)

theorem map_evalAt_sub {c : σ → k} {m n : Type*} (M N : Matrix m n K)
    (hM : ∀ i j, M i j ∈ regularAt K c) (hN : ∀ i j, N i j ∈ regularAt K c) :
    (M - N).map (evalAt K c) = M.map (evalAt K c) - N.map (evalAt K c) := by
  ext i j
  exact (evalAtHom K c).map_sub ⟨M i j, hM i j⟩ ⟨N i j, hN i j⟩

theorem map_evalAt_add {c : σ → k} {m n : Type*} (M N : Matrix m n K)
    (hM : ∀ i j, M i j ∈ regularAt K c) (hN : ∀ i j, N i j ∈ regularAt K c) :
    (M + N).map (evalAt K c) = M.map (evalAt K c) + N.map (evalAt K c) := by
  ext i j
  exact (evalAtHom K c).map_add ⟨M i j, hM i j⟩ ⟨N i j, hN i j⟩

end Specialization

theorem constantEmbedding_mem_regularAt (c : σ → k) (x : k) :
    constantEmbedding k σ x ∈ regularAt (FractionRing (MvPolynomial σ k)) c :=
  algebraMap_mem_regularAt c (C x)

theorem evalAt_constantEmbedding (c : σ → k) (x : k) :
    evalAt (FractionRing (MvPolynomial σ k)) c (constantEmbedding k σ x) = x := by
  rw [constantEmbedding, RingHom.comp_apply, evalAt_algebraMap, eval_C]

theorem map_evalAt_constantEmbedding (c : σ → k) {m n : Type*} (M : Matrix m n k) :
    (M.map (constantEmbedding k σ)).map (evalAt (FractionRing (MvPolynomial σ k)) c) = M := by
  ext i j
  exact evalAt_constantEmbedding c (M i j)

theorem exists_derivative_factorisation [Infinite k] [DecidableEq σ] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {G : Type*} [Group G] [Fintype G] (τ : G →* GL ι k)
    (hG : (Fintype.card G : k) ≠ 0) (P : Finset σ) (B : σ → Matrix ι ι k) (c : ℕ)
    (hc : ∀ g, (((τ g : Matrix ι ι k).map (constantEmbedding k σ)) *
        (∑ v ∈ P, indeterminate k v • (B v).map (constantEmbedding k σ)) -
      (∑ v ∈ P, indeterminate k v • (B v).map (constantEmbedding k σ)) *
        (τ g : Matrix ι ι k).map (constantEmbedding k σ)).rank ≤ c) :
    ∃ (s : ℕ) (J : Matrix ι (Fin s) k) (T : Matrix (Fin s) ι k) (X : σ → Matrix ι ι k)
      (E : σ → Matrix ι (Fin s) k) (F : σ → Matrix (Fin s) ι k), s ≤ 2 * c ∧
      ∀ u ∈ P, (∀ g, (τ g : Matrix ι ι k) * X u = X u * τ g) ∧
        X u - B u = E u * T + J * F u := by
  classical
  let τ' : G →* GL ι (FractionRing (MvPolynomial σ k)) :=
    (Units.map (constantEmbedding k σ).mapMatrix.toMonoidHom).comp τ
  have hτ' : ∀ g, ((τ' g : GL ι _) : Matrix ι ι (FractionRing (MvPolynomial σ k))) =
      (τ g : Matrix ι ι k).map (constantEmbedding k σ) := fun g => rfl
  have hG' : (Fintype.card G : FractionRing (MvPolynomial σ k)) ≠ 0 := by
    rw [← map_natCast (constantEmbedding k σ)]
    exact (map_ne_zero _).2 hG
  obtain ⟨X', hX'c, hX'r⟩ := exists_commuting_rank_le τ' hG'
    (∑ v ∈ P, indeterminate k v • (B v).map (constantEmbedding k σ)) c fun g => by
      rw [hτ']
      exact hc g
  obtain ⟨s, J', T', hs, hJT⟩ : ∃ (s : ℕ)
      (J' : Matrix ι (Fin s) (FractionRing (MvPolynomial σ k)))
      (T' : Matrix (Fin s) ι (FractionRing (MvPolynomial σ k))),
      s = (X' - ∑ v ∈ P, indeterminate k v • (B v).map (constantEmbedding k σ)).rank ∧
      X' - ∑ v ∈ P, indeterminate k v • (B v).map (constantEmbedding k σ) = J' * T' := by
    obtain ⟨J', T', h⟩ := exists_rank_factor
      (X' - ∑ v ∈ P, indeterminate k v • (B v).map (constantEmbedding k σ))
    exact ⟨_, J', T', rfl, h⟩
  have hXu : ∀ u ∈ P, X'.map (partialDerivation u) - (B u).map (constantEmbedding k σ) =
      J'.map (partialDerivation u) * T' + J' * T'.map (partialDerivation u) := by
    intro u hu
    have h := congrArg (fun M => M.map (partialDerivation u)) hJT
    simp only [partialDerivation_matrix_sub, partialDerivation_matrix_mul] at h
    rw [partialDerivation_generic_sum P B hu] at h
    exact h
  have hXc : ∀ u g, (τ g : Matrix ι ι k).map (constantEmbedding k σ) *
      X'.map (partialDerivation u) =
      X'.map (partialDerivation u) * (τ g : Matrix ι ι k).map (constantEmbedding k σ) := by
    intro u g
    have h := congrArg (fun M => M.map (partialDerivation u)) (hX'c g)
    simp only [partialDerivation_matrix_mul, hτ', partialDerivation_matrix_constantEmbedding,
      Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero] at h
    exact h
  let f : (↥P × ι × ι) ⊕ (↥P × ι × Fin s) ⊕ (↥P × Fin s × ι) ⊕ (ι × Fin s) ⊕ (Fin s × ι) →
      FractionRing (MvPolynomial σ k) := fun a => match a with
    | Sum.inl (u, i, j) => X'.map (partialDerivation (u : σ)) i j
    | Sum.inr (Sum.inl (u, i, j)) => J'.map (partialDerivation (u : σ)) i j
    | Sum.inr (Sum.inr (Sum.inl (u, i, j))) => T'.map (partialDerivation (u : σ)) i j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j)))) => J' i j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, j)))) => T' i j
  obtain ⟨c₀, hc₀⟩ := exists_forall_mem_regularAt (k := k) (σ := σ) f
  have rX : ∀ u ∈ P, ∀ i j, X'.map (partialDerivation u) i j ∈
      regularAt (FractionRing (MvPolynomial σ k)) c₀ := fun u hu i j =>
    hc₀ (Sum.inl (⟨u, hu⟩, i, j))
  have rE : ∀ u ∈ P, ∀ i j, J'.map (partialDerivation u) i j ∈
      regularAt (FractionRing (MvPolynomial σ k)) c₀ := fun u hu i j =>
    hc₀ (Sum.inr (Sum.inl (⟨u, hu⟩, i, j)))
  have rF : ∀ u ∈ P, ∀ i j, T'.map (partialDerivation u) i j ∈
      regularAt (FractionRing (MvPolynomial σ k)) c₀ := fun u hu i j =>
    hc₀ (Sum.inr (Sum.inr (Sum.inl (⟨u, hu⟩, i, j))))
  have rJ : ∀ i j, J' i j ∈ regularAt (FractionRing (MvPolynomial σ k)) c₀ := fun i j =>
    hc₀ (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j)))))
  have rT : ∀ i j, T' i j ∈ regularAt (FractionRing (MvPolynomial σ k)) c₀ := fun i j =>
    hc₀ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, j)))))
  have rC : ∀ (M : Matrix ι ι k) i j, M.map (constantEmbedding k σ) i j ∈
      regularAt (FractionRing (MvPolynomial σ k)) c₀ := fun M i j =>
    constantEmbedding_mem_regularAt c₀ (M i j)
  refine ⟨s, J'.map (evalAt (FractionRing (MvPolynomial σ k)) c₀),
    T'.map (evalAt (FractionRing (MvPolynomial σ k)) c₀),
    fun u => (X'.map (partialDerivation u)).map (evalAt (FractionRing (MvPolynomial σ k)) c₀),
    fun u => (J'.map (partialDerivation u)).map (evalAt (FractionRing (MvPolynomial σ k)) c₀),
    fun u => (T'.map (partialDerivation u)).map (evalAt (FractionRing (MvPolynomial σ k)) c₀),
    by rw [hs]; exact hX'r, fun u hu => ⟨fun g => ?_, ?_⟩⟩
  · have h := congrArg (fun M => M.map (evalAt (FractionRing (MvPolynomial σ k)) c₀))
      (hXc u g)
    rw [map_evalAt_mul _ _ (rC _) (rX u hu), map_evalAt_mul _ _ (rX u hu) (rC _),
      map_evalAt_constantEmbedding] at h
    exact h
  · have h := congrArg (fun M => M.map (evalAt (FractionRing (MvPolynomial σ k)) c₀))
      (hXu u hu)
    rw [map_evalAt_sub _ _ (rX u hu) (rC _), map_evalAt_constantEmbedding,
      map_evalAt_add _ _ (matrix_mul_mem_regularAt _ _ (rE u hu) rT)
        (matrix_mul_mem_regularAt _ _ rJ (rF u hu)),
      map_evalAt_mul _ _ (rE u hu) rT, map_evalAt_mul _ _ rJ (rF u hu)] at h
    exact h

end B0163
