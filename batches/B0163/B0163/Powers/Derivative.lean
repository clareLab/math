module

public import B0163.Powers.Generic
public import B0163.RationalFunction.Derivation
public import Mathlib.Algebra.MvPolynomial.PDeriv

@[expose] public section

namespace B0163

open Matrix

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem pderiv_add_apply (j : ℕ) (a b : MvPolynomial ℕ k) :
    MvPolynomial.pderiv j (a + b) = MvPolynomial.pderiv j a + MvPolynomial.pderiv j b :=
  map_add _ _ _

theorem pderiv_mul_apply (j : ℕ) (a b : MvPolynomial ℕ k) :
    MvPolynomial.pderiv j (a * b) = a * MvPolynomial.pderiv j b + b * MvPolynomial.pderiv j a := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

noncomputable def partialDerivative (j : ℕ) (x : FractionRing (MvPolynomial ℕ k)) :
    FractionRing (MvPolynomial ℕ k) :=
  fractionDerivation (A := MvPolynomial ℕ k) (fun a => MvPolynomial.pderiv j a) x

theorem partialDerivative_mul (j : ℕ) (x y : FractionRing (MvPolynomial ℕ k)) :
    partialDerivative j (x * y) = x * partialDerivative j y + y * partialDerivative j x :=
  fractionDerivation_mul (pderiv_mul_apply j) x y

theorem partialDerivative_algebraMap (j : ℕ) (a : MvPolynomial ℕ k) :
    partialDerivative j (algebraMap (MvPolynomial ℕ k) (FractionRing (MvPolynomial ℕ k)) a) =
      algebraMap (MvPolynomial ℕ k) (FractionRing (MvPolynomial ℕ k))
        (MvPolynomial.pderiv j a) :=
  fractionDerivation_algebraMap (pderiv_mul_apply j) a

theorem partialDerivative_genericEmbedding (j : ℕ) (x : k) :
    partialDerivative j (genericEmbedding k x) = 0 := by
  rw [genericEmbedding, RingHom.comp_apply, partialDerivative_algebraMap, MvPolynomial.pderiv_C,
    map_zero]

theorem partialDerivative_genericCoefficient (j i : ℕ) :
    partialDerivative j (genericCoefficient k i) = if i = j then 1 else 0 := by
  rw [genericCoefficient, partialDerivative_algebraMap, MvPolynomial.pderiv_X, Pi.single_apply]
  split_ifs <;> simp

theorem partialDerivative_matrix_mul (j : ℕ) {m n o : Type*} [Fintype n]
    (M : Matrix m n (FractionRing (MvPolynomial ℕ k)))
    (N : Matrix n o (FractionRing (MvPolynomial ℕ k))) :
    (M * N).map (partialDerivative j) =
      M.map (partialDerivative j) * N + M * N.map (partialDerivative j) :=
  fractionDerivation_matrix_mul (pderiv_add_apply j) (pderiv_mul_apply j) M N

theorem partialDerivative_matrix_sub (j : ℕ) {m n : Type*}
    (M N : Matrix m n (FractionRing (MvPolynomial ℕ k))) :
    (M - N).map (partialDerivative j) =
      M.map (partialDerivative j) - N.map (partialDerivative j) :=
  fractionDerivation_matrix_sub (pderiv_add_apply j) (pderiv_mul_apply j) M N

theorem partialDerivative_matrix_sum (j : ℕ) {m n : Type*} (s : Finset ℕ)
    (M : ℕ → Matrix m n (FractionRing (MvPolynomial ℕ k))) :
    (∑ i ∈ s, M i).map (partialDerivative j) = ∑ i ∈ s, (M i).map (partialDerivative j) := by
  ext a b
  simp only [Matrix.map_apply, Matrix.sum_apply]
  have h := map_sum (fractionDerivationHom (A := MvPolynomial ℕ k)
    (K := FractionRing (MvPolynomial ℕ k))
    (pderiv_add_apply j) (pderiv_mul_apply j)) (fun i => M i a b) s
  exact h

theorem partialDerivative_matrix_genericEmbedding (j : ℕ) {m n : Type*} (M : Matrix m n k) :
    (M.map (genericEmbedding k)).map (partialDerivative j) = 0 := by
  ext a b
  simp [partialDerivative_genericEmbedding]

theorem partialDerivative_smul_genericEmbedding (j i : ℕ) {m n : Type*} (M : Matrix m n k) :
    (genericCoefficient k i • M.map (genericEmbedding k)).map (partialDerivative j) =
      (if i = j then (1 : FractionRing (MvPolynomial ℕ k)) else 0) •
        M.map (genericEmbedding k) := by
  ext a b
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, partialDerivative_mul,
    partialDerivative_genericEmbedding, partialDerivative_genericCoefficient, mul_zero, zero_add]
  rw [mul_comm]

theorem rank_add_add_sub_le {K : Type*} [Field K] {m n : Type*} [Fintype n]
    (X₁ X₂ X₃ X₄ : Matrix m n K) :
    (X₁ + X₂ + X₃ - X₄).rank ≤ X₁.rank + X₂.rank + X₃.rank + X₄.rank := by
  have h1 := rank_sub_le (X₁ + X₂ + X₃) X₄
  have h2 := rank_add_le (X₁ + X₂) X₃
  have h3 := rank_add_le X₁ X₂
  omega

theorem rank_pow_sub_pow_le_of_commuting {m : ℕ} (hm : (m : k) ≠ 0) {ζ : k}
    (hζ : IsPrimitiveRoot ζ m) (A B : Matrix ι ι k) (hA : A ^ m = 1)
    (X : Matrix ι ι (FractionRing (MvPolynomial ℕ k)))
    (hXA : X * A.map (genericEmbedding k) = A.map (genericEmbedding k) * X) (s : ℕ)
    (hs : (X - ∑ i ∈ Finset.range (m + 1),
      genericCoefficient k i • (B ^ i).map (genericEmbedding k)).rank ≤ s)
    (l : ℕ) (hl : l ≤ m) : (B ^ l - A ^ l).rank ≤ 7 * s + (B - A).rank := by
  have hpowA : ∀ n, (A ^ n).map (genericEmbedding k) = A.map (genericEmbedding k) ^ n :=
    fun n => map_pow (genericEmbedding k).mapMatrix A n
  have hpowB : ∀ n, (B ^ n).map (genericEmbedding k) = B.map (genericEmbedding k) ^ n :=
    fun n => map_pow (genericEmbedding k).mapMatrix B n
  have hA0 : ∀ j, (A.map (genericEmbedding k)).map (partialDerivative j) = 0 :=
    fun j => partialDerivative_matrix_genericEmbedding j A
  have hDp : ∀ j ≤ m, (∑ i ∈ Finset.range (m + 1),
      genericCoefficient k i • (B ^ i).map (genericEmbedding k)).map (partialDerivative j) =
        B.map (genericEmbedding k) ^ j := by
    intro j hj
    rw [partialDerivative_matrix_sum]
    simp only [partialDerivative_smul_genericEmbedding, ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_eq' (Finset.range (m + 1)) j, ite_eq_left (Finset.mem_range.2 (by omega)),
      hpowB]
  have hA'm : A.map (genericEmbedding k) ^ m = 1 := by
    rw [← hpowA, hA, Matrix.map_one _ (map_zero _) (map_one _)]
  have hrank : (B ^ l - A ^ l).rank =
      (B.map (genericEmbedding k) ^ l - A.map (genericEmbedding k) ^ l).rank := by
    rw [← hpowA, ← hpowB, ← Matrix.map_sub _ (map_sub (genericEmbedding k))]
    exact (rank_map_eq _ _).symm
  have hBA : ((B.map (genericEmbedding k) - A.map (genericEmbedding k)).map
      (genericEmbedding (FractionRing (MvPolynomial ℕ k)))).rank = (B - A).rank := by
    rw [← Matrix.map_sub _ (map_sub (genericEmbedding k)), Matrix.map_map]
    exact rank_map_eq ((genericEmbedding (FractionRing (MvPolynomial ℕ k))).comp
      (genericEmbedding k)) (B - A)
  have hmK : (m : FractionRing (MvPolynomial ℕ k)) ≠ 0 := by
    rw [← map_natCast (genericEmbedding k)]
    exact (map_ne_zero _).2 hm
  have hζK := hζ.map_of_injective (genericEmbedding k).injective
  set p := ∑ i ∈ Finset.range (m + 1), genericCoefficient k i • (B ^ i).map (genericEmbedding k)
    with hp
  set A' := A.map (genericEmbedding k) with hA'
  set B' := B.map (genericEmbedding k) with hB'
  obtain ⟨ψ, hψ⟩ : ∃ ψ : FractionRing (MvPolynomial ℕ k) →+*
      FractionRing (MvPolynomial ℕ (FractionRing (MvPolynomial ℕ k))),
      ψ = genericEmbedding (FractionRing (MvPolynomial ℕ k)) := ⟨_, rfl⟩
  rw [← hψ] at hBA
  set r := (X - p).rank with hr
  obtain ⟨J, T, hJT⟩ := exists_rank_factor (X - p)
  set Y : ℕ → Matrix ι ι (FractionRing (MvPolynomial ℕ k)) :=
    fun j => X.map (partialDerivative j) with hY
  have hYB : ∀ j ≤ m, Y j - B' ^ j =
      J.map (partialDerivative j) * T + J * T.map (partialDerivative j) := by
    intro j hj
    have h := congrArg (fun M => M.map (partialDerivative j)) hJT
    simp only [partialDerivative_matrix_sub, partialDerivative_matrix_mul] at h
    rw [hDp j hj] at h
    exact h
  have hYA : ∀ j, Y j * A' = A' * Y j := by
    intro j
    have h := congrArg (fun M => M.map (partialDerivative j)) hXA
    simp only [partialDerivative_matrix_mul, hA0, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add] at h
    exact h
  set Z : ℕ → Matrix ι ι (FractionRing (MvPolynomial ℕ k)) :=
    fun j => Y (j + 1) - A' * Y j with hZ
  have hZA : ∀ j, Z j * A' = A' * Z j := by
    intro j
    simp only [hZ, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, hYA]
  have htel : ∀ l, Y l - A' ^ l * Y 0 = ∑ j ∈ Finset.range l, A' ^ (l - 1 - j) * Z j := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Finset.sum_range_succ, show l + 1 - 1 - l = 0 by omega, pow_zero, Matrix.one_mul]
      have e : ∑ j ∈ Finset.range l, A' ^ (l + 1 - 1 - j) * Z j =
          A' * ∑ j ∈ Finset.range l, A' ^ (l - 1 - j) * Z j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjl := Finset.mem_range.1 hj
        rw [← Matrix.mul_assoc, ← pow_succ', show l - 1 - j + 1 = l + 1 - 1 - j by omega]
      rw [e, ← ih]
      simp only [hZ]
      rw [Matrix.mul_sub, pow_succ' A' l, Matrix.mul_assoc]
      abel
  have hTr : ∀ M : Matrix ι (Fin r) (FractionRing (MvPolynomial ℕ k)),
      (M * T).rank ≤ r := fun M =>
    (Matrix.rank_mul_le_right _ _).trans
      ((Matrix.rank_le_card_height T).trans (Fintype.card_fin r).le)
  have hJr : ∀ M : Matrix (Fin r) ι (FractionRing (MvPolynomial ℕ k)),
      (J * M).rank ≤ r := fun M =>
    (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_le_card_width J).trans (Fintype.card_fin r).le)
  have hYr : ∀ j ≤ m, (Y j - B' ^ j).rank ≤ 2 * r := by
    intro j hj
    rw [hYB j hj, two_mul]
    exact (rank_add_le _ _).trans (add_le_add (hTr _) (hJr _))
  have hZeq : ∀ j < m, Z j = (B' - A') * B' ^ j +
      (J.map (partialDerivative (j + 1)) - A' * J.map (partialDerivative j)) * T +
      J * T.map (partialDerivative (j + 1)) - (A' * J) * T.map (partialDerivative j) := by
    intro j hj
    have h1 := sub_eq_iff_eq_add.1 (hYB (j + 1) (by omega))
    have h2 := sub_eq_iff_eq_add.1 (hYB j (by omega))
    simp only [hZ]
    rw [h1, h2, pow_succ' B' j]
    simp only [Matrix.mul_add, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  obtain ⟨c, hc⟩ : ∃ c : ℕ → FractionRing (MvPolynomial ℕ (FractionRing (MvPolynomial ℕ k))),
      c = genericCoefficient (FractionRing (MvPolynomial ℕ k)) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Matrix ι ι
      (FractionRing (MvPolynomial ℕ (FractionRing (MvPolynomial ℕ k)))),
      N = ∑ j ∈ Finset.range m, c j • (Z j).map ψ := ⟨_, rfl⟩
  have hNeq : N = (B' - A').map ψ * (∑ j ∈ Finset.range m, c j • (B' ^ j).map ψ) +
      (∑ j ∈ Finset.range m, c j •
        (J.map (partialDerivative (j + 1)) - A' * J.map (partialDerivative j)).map ψ) * T.map ψ +
      J.map ψ * (∑ j ∈ Finset.range m, c j • (T.map (partialDerivative (j + 1))).map ψ) -
      (A' * J).map ψ * (∑ j ∈ Finset.range m, c j • (T.map (partialDerivative j)).map ψ) := by
    have hterm : ∀ j ∈ Finset.range m, c j • (Z j).map ψ =
        (B' - A').map ψ * (c j • (B' ^ j).map ψ) +
        (c j • (J.map (partialDerivative (j + 1)) -
          A' * J.map (partialDerivative j)).map ψ) * T.map ψ +
        J.map ψ * (c j • (T.map (partialDerivative (j + 1))).map ψ) -
        (A' * J).map ψ * (c j • (T.map (partialDerivative j)).map ψ) := by
      intro j hj
      rw [hZeq j (Finset.mem_range.1 hj)]
      simp only [Matrix.map_sub _ (map_sub ψ), Matrix.map_add _ (map_add ψ), Matrix.map_mul,
        Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub]
    rw [hN, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum,
      ← Matrix.mul_sum]
  have hNr : N.rank ≤ 3 * r + (B - A).rank := by
    rw [hNeq]
    have a1 : ((B' - A').map ψ * (∑ j ∈ Finset.range m, c j • (B' ^ j).map ψ)).rank ≤
        (B - A).rank := (Matrix.rank_mul_le_left _ _).trans hBA.le
    have a2 : ((∑ j ∈ Finset.range m, c j • (J.map (partialDerivative (j + 1)) -
        A' * J.map (partialDerivative j)).map ψ) * T.map ψ).rank ≤ r :=
      (Matrix.rank_mul_le_right _ _).trans
        ((Matrix.rank_le_card_height _).trans (Fintype.card_fin r).le)
    have a3 : (J.map ψ * (∑ j ∈ Finset.range m,
        c j • (T.map (partialDerivative (j + 1))).map ψ)).rank ≤ r :=
      (Matrix.rank_mul_le_left _ _).trans
        ((Matrix.rank_le_card_width _).trans (Fintype.card_fin r).le)
    have a4 : ((A' * J).map ψ * (∑ j ∈ Finset.range m,
        c j • (T.map (partialDerivative j)).map ψ)).rank ≤ r :=
      (Matrix.rank_mul_le_left _ _).trans
        ((Matrix.rank_le_card_width _).trans (Fintype.card_fin r).le)
    exact (rank_add_add_sub_le _ _ _ _).trans (by omega)
  rw [hN, hc, hψ] at hNr
  have hsum := rank_sum_pow_mul_le hmK hζK A' hA'm Z hZA _ hNr l hl
  have hfin : B' ^ l - A' ^ l =
      -(Y l - B' ^ l) + (Y l - A' ^ l * Y 0) + A' ^ l * (Y 0 - B' ^ 0) := by
    rw [pow_zero, Matrix.mul_sub, Matrix.mul_one]
    abel
  have hr' : r ≤ s := hs
  have b1 := hYr l hl
  have b3 : (A' ^ l * (Y 0 - B' ^ 0)).rank ≤ 2 * r :=
    (Matrix.rank_mul_le_right _ _).trans (hYr 0 (Nat.zero_le _))
  rw [htel] at hfin
  rw [hrank, hfin]
  refine (rank_add_le _ _).trans ?_
  have b4 := rank_add_le (-(Y l - B' ^ l)) (∑ j ∈ Finset.range l, A' ^ (l - 1 - j) * Z j)
  rw [rank_neg] at b4
  omega

end B0163
