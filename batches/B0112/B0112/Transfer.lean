module

public import B0112.Linear.FreeEval
public import B0112.Presentation
public import B0112.Uniform

@[expose] public section

namespace B0112

open Matrix MvPolynomial

universe u

theorem lift_lift_apply {R : Type*} [CommSemiring R] {X Y A : Type*} [Semiring A] [Algebra R A]
    (G : X → FreeAlgebra R Y) (B : Y → A) (x : FreeAlgebra R X) :
    FreeAlgebra.lift R B (FreeAlgebra.lift R G x) =
      FreeAlgebra.lift R (fun k => FreeAlgebra.lift R B (G k)) x := by
  have h : (FreeAlgebra.lift R B).comp (FreeAlgebra.lift R G) =
      FreeAlgebra.lift R (fun k => FreeAlgebra.lift R B (G k)) :=
    FreeAlgebra.hom_ext (funext fun k => by simp)
  exact DFunLike.congr_fun h x

theorem lift_eq_zero_of_mem_span_canonicalRelations {F : Type*} [Field F] {s m : ℕ}
    (f : Fin s → MvPolynomial (Fin 2) F) (C D : Matrix (Fin m) (Fin m) F) (hCD : C * D = D * C)
    (hf : ∀ j, orderedEval (f j) C D = 0) {a : FreeAlgebra F (Fin 2)}
    (ha : a ∈ TwoSidedIdeal.span (Set.range (canonicalRelations f))) :
    FreeAlgebra.lift F ![C, D] a = 0 := by
  have hle : TwoSidedIdeal.span (Set.range (canonicalRelations f)) ≤
      TwoSidedIdeal.ker (FreeAlgebra.lift F ![C, D]) := by
    rw [TwoSidedIdeal.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [canonicalRelations, Matrix.cons_val_zero, lift_commutatorOfGenerators]
      simp [hCD]
    · simp only [canonicalRelations, Matrix.cons_val_succ, lift_orderedLift_matrix]
      exact hf j
  exact (TwoSidedIdeal.mem_ker _).1 (hle ha)

theorem exists_close_exact_solution {F : Type u} [Field F] (I : Ideal (MvPolynomial (Fin 2) F))
    {d r : ℕ} (P : Fin r → FreeAlgebra F (Fin d))
    (φ : FreeAlgebra F (Fin d) →ₐ[F] MvPolynomial (Fin 2) F ⧸ I) (hφ : Function.Surjective φ)
    (hker : ∀ a, φ a = 0 ↔ a ∈ TwoSidedIdeal.span (Set.range P)) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, 1 ≤ n → ∀ A : Fin d → Matrix (Fin n) (Fin n) F,
      (∀ i, ((FreeAlgebra.lift F A (P i)).rank : ℝ) < δ * n) →
      ∃ m ≤ n, 1 ≤ m ∧ ((n - m : ℕ) : ℝ) < ε * n ∧
        ∃ C : Fin d → Matrix (Fin m) (Fin m) F, (∀ i, FreeAlgebra.lift F C (P i) = 0) ∧
          ∀ k, ((A k - inclusion m n * C k * projection m n).rank : ℝ) < ε * n := by
  obtain ⟨s, f, hf⟩ := exists_fin_generators I
  choose G hG using fun k : Fin 2 => hφ (Ideal.Quotient.mk I (X k))
  choose E hE using fun i : Fin d => Ideal.Quotient.mk_surjective (φ (FreeAlgebra.ι F i))
  set Θ := FreeAlgebra.lift F G with hΘ
  set Λ := FreeAlgebra.lift F fun i => orderedLift (E i) with hΛ
  have hφΘ : φ.comp Θ = canonicalMap I := by
    refine FreeAlgebra.hom_ext (funext fun k => ?_)
    simp [Θ, hG, canonicalMap]
  have hcΛ : (canonicalMap I).comp Λ = φ := by
    refine FreeAlgebra.hom_ext (funext fun i => ?_)
    simp only [Λ, Function.comp_apply, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply]
    rw [canonicalMap, AlgHom.comp_apply, lift_X_orderedLift, Ideal.Quotient.mkₐ_eq_mk, hE]
  have hmem : ∀ x, x ∈ TwoSidedIdeal.span (Set.range (canonicalRelations f)) →
      Θ x ∈ TwoSidedIdeal.span (Set.range P) := by
    intro x hx
    rw [← hker, ← AlgHom.comp_apply, hφΘ]
    exact (canonicalMap_eq_zero_iff f I hf x).2 hx
  have h₁ : Θ (commutatorOfGenerators F) ∈ TwoSidedIdeal.span (Set.range P) :=
    hmem _ (TwoSidedIdeal.subset_span ⟨0, rfl⟩)
  have h₂ : ∀ j, Θ (orderedLift (f j)) ∈ TwoSidedIdeal.span (Set.range P) :=
    fun j => hmem _ (TwoSidedIdeal.subset_span ⟨j.succ, rfl⟩)
  have h₃ : ∀ i, FreeAlgebra.ι F i - Θ (orderedLift (E i)) ∈ TwoSidedIdeal.span (Set.range P) := by
    intro i
    rw [← hker, map_sub, ← AlgHom.comp_apply, hφΘ, canonicalMap, AlgHom.comp_apply,
      lift_X_orderedLift, Ideal.Quotient.mkₐ_eq_mk, hE, sub_self]
  have h₄ : ∀ i, Λ (P i) ∈ TwoSidedIdeal.span (Set.range (canonicalRelations f)) := by
    intro i
    rw [← canonicalMap_eq_zero_iff f I hf, ← AlgHom.comp_apply, hcΛ, hker]
    exact TwoSidedIdeal.subset_span ⟨i, rfl⟩
  obtain ⟨K₁, hK₁⟩ := exists_rank_lift_le_of_mem_span P h₁
  choose K₂ hK₂ using fun j => exists_rank_lift_le_of_mem_span P (h₂ j)
  choose K₃ hK₃ using fun i => exists_rank_lift_le_of_mem_span P (h₃ i)
  choose K' hK' using fun i => exists_rank_lift_sub_padding_le (orderedLift (E i))
  set K := K₁ + ∑ j, K₂ j + ∑ i, K₃ i with hK
  set L := ∑ i, K' i with hL
  have hK₂K : ∀ j, K₂ j ≤ K := fun j => by
    have := Finset.single_le_sum (f := K₂) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  have hK₃K : ∀ i, K₃ i ≤ K := fun i => by
    have := Finset.single_le_sum (f := K₃) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hK'L : ∀ i, K' i ≤ L := fun i =>
    Finset.single_le_sum (f := K') (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  set ε₁ := min ε 1 with hε₁
  have hε₁0 : 0 < ε₁ := lt_min hε one_pos
  have hε₁ε : ε₁ ≤ ε := min_le_left _ _
  set ε' := ε₁ / (4 * (L + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  have hε'ε : ε' ≤ ε₁ := by
    rw [hε', div_le_iff₀ (by positivity)]
    nlinarith
  have hLε' : (L : ℝ) * (2 * ε') ≤ ε₁ / 2 := by
    have h : ((L : ℝ) + 1) * ε' = ε₁ / 4 := by
      rw [hε']
      field_simp
    nlinarith
  obtain ⟨δP, hδP, HA⟩ := exists_close_solution_pair ε' hε'0 s (∑ j, degreeSum (f j))
  set μ := min δP (ε₁ / 2) with hμ
  have hμ0 : 0 < μ := lt_min hδP (by positivity)
  set η := μ / ((K + 1) * (r + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hημ : ((K : ℝ) + 1) * ((r : ℝ) + 1) * η = μ := by
    rw [hη]
    field_simp
  refine ⟨η, hη0, ?_⟩
  intro n hn A hA
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set S := ∑ i, (FreeAlgebra.lift F A (P i)).rank with hS
  have hSr : (S : ℝ) ≤ r * (η * n) := by
    calc (S : ℝ) = ∑ i, ((FreeAlgebra.lift F A (P i)).rank : ℝ) := by rw [hS]; push_cast; rfl
      _ ≤ ∑ _i : Fin r, η * n := Finset.sum_le_sum fun i _ => (hA i).le
      _ = r * (η * n) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
  have hKS : (K : ℝ) * S < μ * n := by
    have h₁ : (K : ℝ) * S ≤ K * (r * (η * n)) := mul_le_mul_of_nonneg_left hSr (by positivity)
    have h₂ : (K : ℝ) * (r * (η * n)) < ((K : ℝ) + 1) * ((r : ℝ) + 1) * η * n := by
      have h₃ : 0 < η * n := by positivity
      have h₄ : (0 : ℝ) ≤ K := Nat.cast_nonneg _
      have h₅ : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      nlinarith
    rw [hημ] at h₂
    linarith
  have hbound : ∀ (Q : FreeAlgebra F (Fin d)) (KQ : ℕ), KQ ≤ K →
      (FreeAlgebra.lift F A Q).rank ≤ KQ * S → ((FreeAlgebra.lift F A Q).rank : ℝ) < μ * n := by
    intro Q KQ hKQ hQ
    have h₁ : ((FreeAlgebra.lift F A Q).rank : ℝ) ≤ (KQ : ℝ) * S := by exact_mod_cast hQ
    have h₂ : (KQ : ℝ) * S ≤ (K : ℝ) * S :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hKQ) (Nat.cast_nonneg _)
    linarith
  set Y : Fin 2 → Matrix (Fin n) (Fin n) F := fun k => FreeAlgebra.lift F A (G k) with hY
  have hY₂ : ![Y 0, Y 1] = Y := by
    funext k
    fin_cases k <;> rfl
  have hc : ((Y 0 * Y 1 - Y 1 * Y 0).rank : ℝ) < δP * n := by
    have e : Y 0 * Y 1 - Y 1 * Y 0 = FreeAlgebra.lift F A (Θ (commutatorOfGenerators F)) := by
      rw [hΘ, lift_lift_apply, lift_commutatorOfGenerators]
    rw [e]
    exact lt_of_lt_of_le (hbound _ K₁ (by omega) (hK₁ n A))
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
  have hfj : ∀ j, ((orderedEval (f j) (Y 0) (Y 1)).rank : ℝ) < δP * n := by
    intro j
    have e : orderedEval (f j) (Y 0) (Y 1) = FreeAlgebra.lift F A (Θ (orderedLift (f j))) := by
      rw [← lift_orderedLift_matrix, hY₂, hΘ, lift_lift_apply]
    rw [e]
    exact lt_of_lt_of_le (hbound _ (K₂ j) (hK₂K j) (hK₂ j n A))
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
  obtain ⟨m, hmn, hm, hnm, C, D, hCD, hfCD, hYC, hYD⟩ :=
    HA F f le_rfl n (Y 0) (Y 1) hc hfj
  refine ⟨m, hmn, hm, lt_of_lt_of_le hnm (mul_le_mul_of_nonneg_right (hε'ε.trans hε₁ε)
    (Nat.cast_nonneg _)), fun i => FreeAlgebra.lift F ![C, D] (orderedLift (E i)), ?_, ?_⟩
  · intro i
    have e : FreeAlgebra.lift F (fun i => FreeAlgebra.lift F ![C, D] (orderedLift (E i))) (P i) =
        FreeAlgebra.lift F ![C, D] (Λ (P i)) := by
      rw [hΛ, lift_lift_apply]
    rw [e]
    exact lift_eq_zero_of_mem_span_canonicalRelations f C D hCD hfCD (h₄ i)
  · intro k
    set l := max (Y 0 - inclusion m n * C * projection m n).rank
      (Y 1 - inclusion m n * D * projection m n).rank with hl
    have hlε : (l : ℝ) < ε' * n := by
      rw [hl, Nat.cast_max]
      exact max_lt hYC hYD
    have hl₂ : ∀ k : Fin 2, (Y k - inclusion m n * ![C, D] k * projection m n).rank ≤ l := by
      intro k
      fin_cases k
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hpad := hK' k n m hmn Y ![C, D] l hl₂
    have e₁ : A k - FreeAlgebra.lift F Y (orderedLift (E k)) =
        FreeAlgebra.lift F A (FreeAlgebra.ι F k - Θ (orderedLift (E k))) := by
      rw [map_sub, FreeAlgebra.lift_ι_apply, hΘ, lift_lift_apply]
    have hfirst : ((A k - FreeAlgebra.lift F Y (orderedLift (E k))).rank : ℝ) < ε₁ / 2 * n := by
      rw [e₁]
      exact lt_of_lt_of_le (hbound _ (K₃ k) (hK₃K k) (hK₃ k n A))
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
    have hsecond : ((FreeAlgebra.lift F Y (orderedLift (E k)) -
        inclusion m n * FreeAlgebra.lift F ![C, D] (orderedLift (E k)) * projection m n).rank :
          ℝ) ≤ ε₁ / 2 * n := by
      have h₁ : ((FreeAlgebra.lift F Y (orderedLift (E k)) -
          inclusion m n * FreeAlgebra.lift F ![C, D] (orderedLift (E k)) * projection m n).rank :
            ℝ) ≤ (K' k : ℝ) * (l + (n - m : ℕ)) := by exact_mod_cast hpad
      have h₂ : (K' k : ℝ) * (l + (n - m : ℕ)) ≤ (L : ℝ) * (2 * ε' * n) := by
        have h₃ : (l : ℝ) + ((n - m : ℕ) : ℝ) ≤ 2 * ε' * n := by linarith
        have h₄ : (K' k : ℝ) ≤ L := by exact_mod_cast hK'L k
        have h₅ : (0 : ℝ) ≤ (l : ℝ) + ((n - m : ℕ) : ℝ) := by positivity
        calc (K' k : ℝ) * (l + (n - m : ℕ)) ≤ (L : ℝ) * (l + (n - m : ℕ)) :=
              mul_le_mul_of_nonneg_right h₄ h₅
          _ ≤ (L : ℝ) * (2 * ε' * n) := mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg _)
      have h₃ : (L : ℝ) * (2 * ε' * n) ≤ ε₁ / 2 * n := by
        have h₄ : (L : ℝ) * (2 * ε' * n) = (L : ℝ) * (2 * ε') * n := by ring
        rw [h₄]
        exact mul_le_mul_of_nonneg_right hLε' (Nat.cast_nonneg _)
      linarith
    have htri := rank_sub_le_add (A k) (FreeAlgebra.lift F Y (orderedLift (E k)))
      (inclusion m n * FreeAlgebra.lift F ![C, D] (orderedLift (E k)) * projection m n)
    have htri' : ((A k - inclusion m n * FreeAlgebra.lift F ![C, D] (orderedLift (E k)) *
        projection m n).rank : ℝ) ≤ ((A k - FreeAlgebra.lift F Y (orderedLift (E k))).rank : ℝ) +
        ((FreeAlgebra.lift F Y (orderedLift (E k)) - inclusion m n *
          FreeAlgebra.lift F ![C, D] (orderedLift (E k)) * projection m n).rank : ℝ) := by
      exact_mod_cast htri
    have hεn : ε₁ * n ≤ ε * n := mul_le_mul_of_nonneg_right hε₁ε (Nat.cast_nonneg _)
    linarith

theorem quotientsRankStable : Statements.QuotientsRankStable.{u} := by
  intro F _ I
  refine ⟨exists_fin_generators I, fun s f hf =>
    ⟨canonicalMap_surjective I, canonicalMap_eq_zero_iff f I hf⟩, ?_⟩
  intro d r P φ hφ hker ε hε
  obtain ⟨δ, hδ, H⟩ := exists_close_exact_solution I P φ hφ hker ε hε
  refine ⟨δ, hδ, fun n hn A hA => ?_⟩
  obtain ⟨m, hmn, hm, hnm, C, hC, hclose⟩ := H n hn A hA
  refine ⟨m, hmn, hm, hnm, C, hC, fun k => ?_⟩
  rw [← padding_eq]
  exact hclose k

end B0112
