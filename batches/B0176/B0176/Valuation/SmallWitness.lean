module

public import B0176.Valuation.Witness
public import B0176.Valuation.Necessity
public import B0176.Series.SingleLetter

@[expose] public section

noncomputable section

namespace B0176

universe u v w

section Reindex

variable {α : Type*} [CommRing α]

theorem mul_submatrix {l m n o p : Type*} [Fintype n] (P : Matrix l n α) (Q : Matrix n m α)
    (f : o → l) (g : p → m) : (P * Q).submatrix f g = P.submatrix f id * Q.submatrix id g :=
  Matrix.ext fun _ _ => rfl

theorem submatrix_mul_submatrix_equiv {l m n o : Type*} [Fintype n] [Fintype o]
    (M : Matrix l n α) (N : Matrix n m α) (e : o ≃ n) :
    M.submatrix id e * N.submatrix e id = M * N := by
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

theorem flatKernel_descends {S T : Type*} [Ring S] [Ring T] (f : S →+* T) (g : T →+* S)
    (hgf : ∀ a, g (f a) = a) {a b m n : ℕ} (A : Mat S a b) (Z : Mat S b m) (R : Mat S m n)
    (hAZ : A * Z = 0) (hZR : Z * R = 0)
    (hno : ∀ (l : ℕ) (U : Mat S b l) (D : Mat S l m), A * U = 0 → Z = U * D → D * R ≠ 0) :
    ¬ FlatKernel (A.map f) := by
  have hback : ∀ {p q : ℕ} (M : Mat S p q), (M.map f).map g = M := fun M =>
    Matrix.ext fun i j => hgf (M i j)
  intro hF
  obtain ⟨l, U, D, h1, h2, h3⟩ := hF m n (Z.map f) (R.map f)
    (by rw [← Matrix.map_mul, hAZ, Matrix.map_zero _ (map_zero f)])
    (by rw [← Matrix.map_mul, hZR, Matrix.map_zero _ (map_zero f)])
  refine hno l (U.map g) (D.map g) ?_ ?_ ?_
  · rw [← hback A, ← Matrix.map_mul, h1, Matrix.map_zero _ (map_zero g)]
  · rw [← hback Z, h2, Matrix.map_mul]
  · rw [← hback R, ← Matrix.map_mul, h3, Matrix.map_zero _ (map_zero g)]

theorem FlatKernel.neg {S : Type*} [Ring S] {a b : ℕ} {A : Mat S a b} (h : FlatKernel A) :
    FlatKernel (-A) := by
  intro m n Z R hAZ hZR
  obtain ⟨l, U, D, h1, h2, h3⟩ := h m n Z R (by rwa [Matrix.neg_mul, neg_eq_zero] at hAZ) hZR
  exact ⟨l, U, D, by rw [Matrix.neg_mul, h1, neg_zero], h2, h3⟩

end Reindex

variable {K : Type u} [Field K] {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] {v : AddValuation K (WithTop Γ)}

theorem exists_smallWitness {r : ℕ} (h : ¬ FinitelyGeneratedInterpolation v r) :
    ∃ (C : Mat (PowerSeries (integer v)) (r + 1) (2 * r + 1))
      (A : Mat (PowerSeries (integer v)) (2 * r + 1) (2 * r + 1)),
      C * A = 0 ∧ ∀ (X : Type w) (x : X),
        2 * r + 1 < innerRank (C.map (Series.ofPowerSeries x)) +
          innerRank (A.map (Series.ofPowerSeries x)) ∧
        ¬ FlatKernel (C.map (Series.ofPowerSeries x)) ∧
        innerRank ((A.map (Series.ofPowerSeries x)).map (Series.map (Subtype.val : integer v → K)))
          ≤ r := by
  obtain ⟨Cs, As, Rs, hCA, hAR, ⟨Pk, Qk, hPQ⟩, hrankC, hrankA, hflat⟩ := exists_blocks h
  let e : Fin (2 * r + 1) ≃ Fin r ⊕ Fin (r + 1) :=
    (finCongr (by omega : 2 * r + 1 = r + (r + 1))).trans finSumFinEquiv.symm
  let C : Mat (PowerSeries (integer v)) (r + 1) (2 * r + 1) := Cs.submatrix id e
  let A : Mat (PowerSeries (integer v)) (2 * r + 1) (2 * r + 1) := As.submatrix e e
  let R : Mat (PowerSeries (integer v)) (2 * r + 1) (r + 1) := Rs.submatrix e id
  have hCs : Cs = C.submatrix id e.symm := by
    refine Matrix.ext fun i j => ?_
    simp [C]
  have hAs : As = A.submatrix e.symm e.symm := by
    refine Matrix.ext fun i j => ?_
    simp [A]
  have hRs : Rs = R.submatrix e.symm id := by
    refine Matrix.ext fun i j => ?_
    simp [R]
  have hCA' : C * A = 0 := by
    simp only [C, A]
    rw [Matrix.submatrix_mul_equiv, hCA]
    rfl
  have hAR' : A * R = 0 := by
    simp only [A, R]
    rw [Matrix.submatrix_mul_equiv, hAR]
    rfl
  have hC : r + 1 ≤ innerRank C := le_innerRank fun s P Q hPQ =>
    hrankC s P (Q.submatrix id e.symm) (by rw [hCs, hPQ, mul_submatrix, Matrix.submatrix_id_id])
  have hA : r + 1 ≤ innerRank A := le_innerRank fun s P Q hPQ =>
    hrankA s (P.submatrix e.symm id) (Q.submatrix id e.symm) (by rw [hAs, hPQ, mul_submatrix])
  have hno : ∀ (l : ℕ) (U : Mat (PowerSeries (integer v)) (2 * r + 1) l)
      (D : Mat (PowerSeries (integer v)) l (2 * r + 1)), -C * U = 0 → A = U * D → D * R ≠ 0 := by
    intro l U D hU hUD hDR
    refine hflat l (U.submatrix e.symm id) (D.submatrix id e.symm) ?_ ?_ ?_
    · rw [hCs, submatrix_mul_submatrix_equiv]
      rw [Matrix.neg_mul, neg_eq_zero] at hU
      exact hU
    · rw [hAs, hUD, mul_submatrix]
    · rw [hRs, submatrix_mul_submatrix_equiv, hDR]
  have hAK : A.map (PowerSeries.map (integer v).subtype) =
      Pk.submatrix e id * Qk.submatrix id e := by
    simp only [A]
    rw [← Matrix.submatrix_map, hPQ, mul_submatrix]
  refine ⟨C, A, hCA', fun X x => ⟨?_, ?_, ?_⟩⟩
  · have hφ := Series.restrictToLetter_ofPowerSeries (B := integer v) x
    rw [show C.map (Series.ofPowerSeries x) = C.map (Series.ofPowerSeriesHom x) from rfl,
      show A.map (Series.ofPowerSeries x) = A.map (Series.ofPowerSeriesHom x) from rfl,
      innerRank_map_eq_of_leftInverse _ (Series.restrictToLetter x) hφ,
      innerRank_map_eq_of_leftInverse _ (Series.restrictToLetter x) hφ]
    omega
  · have hφ := Series.restrictToLetter_ofPowerSeries (B := integer v) x
    have hTA : -C * A = 0 := by rw [Matrix.neg_mul, hCA', neg_zero]
    have key := flatKernel_descends (S := PowerSeries (integer v)) (T := Series (integer v) X)
      (Series.ofPowerSeriesHom x) (Series.restrictToLetter x) hφ (-C) A R hTA hAR' hno
    have e : (-C).map (Series.ofPowerSeries x) = (-C).map (Series.ofPowerSeriesHom x) :=
      Matrix.ext fun _ _ => (Series.ofPowerSeriesHom_apply x _).symm
    have e' : (-C).map (Series.ofPowerSeries x) = -C.map (Series.ofPowerSeries x) :=
      Matrix.map_neg _ (fun a => by
        rw [← Series.ofPowerSeriesHom_apply, ← Series.ofPowerSeriesHom_apply, map_neg]) C
    rw [e] at e'
    rw [e'] at key
    exact fun hF => key hF.neg
  · have e : (A.map (Series.ofPowerSeries x)).map (Series.map (Subtype.val : integer v → K)) =
        (A.map (PowerSeries.map (integer v).subtype)).map (Series.ofPowerSeriesHom x) :=
      Matrix.ext fun i j => Series.map_ofPowerSeries (integer v).subtype x (A i j)
    rw [e]
    exact innerRank_map_le_of_eq_mul _ _ _ hAK

theorem exists_smallWitness_of_not_criterion (hsurj : ∀ γ : Γ, ∃ x, v x = γ)
    (hP : ¬ (InterpolationOver Γ ℕ ∧ NestedBallsCondition v)) :
    ∃ (r : ℕ) (C : Mat (PowerSeries (integer v)) (r + 1) (2 * r + 1))
      (A : Mat (PowerSeries (integer v)) (2 * r + 1) (2 * r + 1)),
      (r = 1 ∨ r = 2) ∧ C * A = 0 ∧ ∀ (X : Type w) (x : X),
        2 * r + 1 < innerRank (C.map (Series.ofPowerSeries x)) +
          innerRank (A.map (Series.ofPowerSeries x)) ∧
        ¬ FlatKernel (C.map (Series.ofPowerSeries x)) ∧
        innerRank ((A.map (Series.ofPowerSeries x)).map (Series.map (Subtype.val : integer v → K)))
          ≤ r := by
  have hr : ¬ FinitelyGeneratedInterpolation v 1 ∨ ¬ FinitelyGeneratedInterpolation v 2 := by
    by_contra hcon
    push Not at hcon
    exact hP ⟨interpolationOver_of_finitelyGeneratedInterpolation hsurj hcon.1,
      nestedBallsCondition_of_finitelyGeneratedInterpolation hsurj hcon.2⟩
  rcases hr with h1 | h2
  · obtain ⟨C, A, hCA, hX⟩ := exists_smallWitness h1
    exact ⟨1, C, A, Or.inl rfl, hCA, hX⟩
  · obtain ⟨C, A, hCA, hX⟩ := exists_smallWitness h2
    exact ⟨2, C, A, Or.inr rfl, hCA, hX⟩

theorem smallWitness : Statements.SmallWitness := by
  intro K _ Γ _ _ _ _ v hsurj hP
  obtain ⟨r, C, A, hr, hCA, hX⟩ := exists_smallWitness_of_not_criterion hsurj hP
  exact ⟨r, C, A, hr, hCA, fun X x => ⟨(hX X x).1, (hX X x).2.2, (hX X x).2.1⟩⟩

theorem not_criterion_properties (hsurj : ∀ γ : Γ, ∃ x, v x = γ)
    (hP : ¬ (InterpolationOver Γ ℕ ∧ NestedBallsCondition v)) (X : Type w) (x : X) :
    ¬ WeakDimensionLETwo (Series (integer v) X) ∧ ¬ IsSylvesterDomain (Series (integer v) X) ∧
      ¬ InnerRanksPreserved v X := by
  obtain ⟨r, C, A, -, hCA, hX⟩ := exists_smallWitness_of_not_criterion hsurj hP
  obtain ⟨hsum, hflat, hfield⟩ := hX X x
  have hCrows : innerRank (C.map (Series.ofPowerSeries x)) ≤ r + 1 :=
    innerRank_le_of_eq_mul 1 _ (Matrix.one_mul _).symm
  refine ⟨fun hW => hflat (hW _), fun hS => ?_, fun hR => ?_⟩
  · have hz : C.map (Series.ofPowerSeries x) * A.map (Series.ofPowerSeries x) = 0 := by
      rw [show C.map (Series.ofPowerSeries x) = C.map (Series.ofPowerSeriesHom x) from rfl,
        show A.map (Series.ofPowerSeries x) = A.map (Series.ofPowerSeriesHom x) from rfl,
        ← Matrix.map_mul, hCA, Matrix.map_zero _ (map_zero _)]
    have := hS.2 _ _ hz
    omega
  · have := hR (A.map (Series.ofPowerSeries x))
    omega

end B0176
