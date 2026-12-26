module

public import B0038.Main
public import Mathlib.Algebra.MvPolynomial.CommRing
public import B0134.Stability.Reduction

@[expose] public section

namespace B0134

open Module B0038 MvPolynomial

universe u

noncomputable section

theorem exists_nat_lt_forall_le {x : ℝ} (hx : 0 < x) :
    ∃ ν : ℕ, (ν : ℝ) < x ∧ ∀ r : ℕ, (r : ℝ) < x → r ≤ ν := by
  refine ⟨⌈x⌉₊ - 1, ?_, fun r hr => ?_⟩
  · have h₁ : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hx).ne'
    have h₂ := Nat.ceil_lt_add_one hx.le
    rw [Nat.cast_sub h₁, Nat.cast_one]
    linarith
  · have h₁ : r < ⌈x⌉₊ := Nat.lt_ceil.2 hr
    omega

theorem modulus_bound {ε δ : ℝ} {P κ c μ ν n : ℕ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hP : 1 ≤ P) (hc : c ≤ P) (hμ : μ ≤ κ * ν)
    (hν : (ν : ℝ) < ε * δ / (2 * (P : ℝ) * (1 + 5 * (κ : ℝ))) * n) :
    (μ : ℝ) + ε / 2 * n + ((c * (ν + 4 * μ) : ℕ) : ℝ) / δ < ε * n := by
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hk0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  have hx0 : (0 : ℝ) ≤ ν := Nat.cast_nonneg _
  have hD : (0 : ℝ) < 2 * P * (1 + 5 * κ) := by positivity
  have h₁ : (ν : ℝ) * (2 * P * (1 + 5 * κ)) < ε * δ * n := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hD] at hν
    exact hν
  have h₂ : (μ : ℝ) ≤ κ * ν := by exact_mod_cast hμ
  have h₃n : c * (ν + 4 * μ) ≤ P * (ν + 4 * (κ * ν)) := Nat.mul_le_mul hc (by omega)
  have h₃ : ((c * (ν + 4 * μ) : ℕ) : ℝ) / δ ≤ (P : ℝ) * (ν + 4 * (κ * ν)) / δ := by
    gcongr
    exact_mod_cast h₃n
  have h₄ : (κ : ℝ) * ν ≤ P * (κ * ν) / δ := by
    rw [le_div_iff₀ hδ]
    have : 0 ≤ (κ : ℝ) * ν := mul_nonneg hk0 hx0
    nlinarith
  have h₅ : (P : ℝ) * (ν + 4 * (κ * ν)) / δ + P * (κ * ν) / δ < ε / 2 * n := by
    rw [← add_div, div_lt_iff₀ hδ]
    nlinarith
  linarith

theorem modulus_bound_le {ε δ : ℝ} {P κ τ ν n : ℕ} (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hP : 1 ≤ P) (hτ : τ ≤ κ * ν)
    (hν : (ν : ℝ) < ε * δ / (2 * (P : ℝ) * (1 + 5 * (κ : ℝ))) * n) : (τ : ℝ) < ε * n := by
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hk0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  have hx0 : (0 : ℝ) ≤ ν := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hD : (0 : ℝ) < 2 * P * (1 + 5 * κ) := by positivity
  have h₁ : (ν : ℝ) * (2 * P * (1 + 5 * κ)) < ε * δ * n := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hD] at hν
    exact hν
  have h₂ : (τ : ℝ) ≤ κ * ν := by exact_mod_cast hτ
  have h₃ : (κ : ℝ) * ν ≤ ν * (2 * P * (1 + 5 * κ)) := by nlinarith
  have h₄ : ε * δ * n ≤ ε * n := by
    have : 0 ≤ ε * n := mul_nonneg hε.le hn0
    nlinarith
  linarith

variable {K : Type u} [Field K]

theorem rk_comm_toLinAlgEquiv' {n : ℕ} (M N : Matrix (Fin n) (Fin n) K) :
    rk (comm (Matrix.toLinAlgEquiv' M) (Matrix.toLinAlgEquiv' N)) = (M * N - N * M).rank := by
  rw [B0038.comm, ← map_mul, ← map_mul, ← map_sub, rk_toLinAlgEquiv']

theorem toLinAlgEquiv'_orderedEval {n s : ℕ} (T : Fin s → Matrix (Fin n) (Fin n) K)
    (f : MvPolynomial (Fin s) K) :
    Matrix.toLinAlgEquiv' (Statements.orderedEval T f) =
      orderedEval (fun j => Matrix.toLinAlgEquiv' (T j)) f :=
  map_orderedEval (Matrix.toLinAlgEquiv' (R := K) (n := Fin n)).toAlgHom T f

theorem commutingApproximation_of_toLinAlgEquiv' {n m s : ℕ} {ε : ℝ}
    (A : Fin m → Matrix (Fin n) (Fin n) K) (T : Fin s → Matrix (Fin n) (Fin n) K)
    (A' : Fin m → Module.End K (Fin n → K)) (T' : Fin s → Module.End K (Fin n → K))
    (hAA : ∀ i l, A' i * A' l = A' l * A' i) (hAT : ∀ i j, A' i * T' j = T' j * A' i)
    (hTT : ∀ j l, T' j * T' l = T' l * T' j)
    (hA : ∀ i, (rk (Matrix.toLinAlgEquiv' (A i) - A' i) : ℝ) < ε * n ∧
      (IsUnit (Matrix.toLinAlgEquiv' (A i)) → IsUnit (A' i)))
    (hT : ∀ j, (rk (Matrix.toLinAlgEquiv' (T j) - T' j) : ℝ) < ε * n ∧
      (IsUnit (Matrix.toLinAlgEquiv' (T j)) → IsUnit (T' j))) :
    Statements.CommutingApproximation ε A T (fun i => Matrix.toLinAlgEquiv'.symm (A' i))
      (fun j => Matrix.toLinAlgEquiv'.symm (T' j)) := by
  have hm : ∀ X Y : Module.End K (Fin n → K),
      Matrix.toLinAlgEquiv'.symm X * Matrix.toLinAlgEquiv'.symm Y =
        Matrix.toLinAlgEquiv'.symm (X * Y) := fun X Y => (map_mul _ X Y).symm
  have hr : ∀ (M : Matrix (Fin n) (Fin n) K) (X : Module.End K (Fin n → K)),
      (M - Matrix.toLinAlgEquiv'.symm X).rank = rk (Matrix.toLinAlgEquiv' M - X) := by
    intro M X
    rw [← rk_toLinAlgEquiv', map_sub, AlgEquiv.apply_symm_apply]
  have hu : ∀ (M : Matrix (Fin n) (Fin n) K) (X : Module.End K (Fin n → K)),
      (IsUnit (Matrix.toLinAlgEquiv' M) → IsUnit X) → IsUnit M →
        IsUnit (Matrix.toLinAlgEquiv'.symm X) :=
    fun M X h hM => (h (hM.map _)).map _
  refine ⟨fun i l => ?_, fun i j => ?_, fun j l => ?_, fun i => ⟨?_, hu _ _ (hA i).2⟩,
    fun j => ⟨?_, hu _ _ (hT j).2⟩⟩
  · dsimp only
    rw [hm, hm, hAA]
  · dsimp only
    rw [hm, hm, hAT]
  · dsimp only
    rw [hm, hm, hTT]
  · dsimp only
    rw [hr]
    exact (hA i).1
  · dsimp only
    rw [hr]
    exact (hT j).1

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {s : ℕ}

omit [FiniteDimensional K V] in
theorem exists_relationDefect_eq (T : Fin s → Module.End K V) (I : Ideal (MvPolynomial (Fin s) K))
    {Δ : Finset (Fin s →₀ ℕ)} (β : Basis Δ K (MvPolynomial (Fin s) K ⧸ I))
    (hβ : ∀ a : Δ, β a = Ideal.Quotient.mk I (monomial (a : Fin s →₀ ℕ) 1)) (j : Fin s)
    (a : Δ) : ∃ p : MvPolynomial (Fin s) K, (p.support : Set (Fin s →₀ ℕ)) ⊆ Δ ∧
      X j * monomial (a : Fin s →₀ ℕ) (1 : K) - p ∈ I ∧
      relationDefect T I β j a = T j * orderedEval T (monomial (a : Fin s →₀ ℕ) (1 : K)) -
        orderedEval T p := by
  classical
  refine ⟨∑ b : Δ, β.repr (quotientVariable I j * β a) b • monomial (b : Fin s →₀ ℕ) 1,
    fun c hc => ?_, ?_, ?_⟩
  · rw [Finset.mem_coe, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hc
    by_contra hcΔ
    apply hc
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
      ite_eq_right (fun h : (b : Fin s →₀ ℕ) = c => hcΔ (Finset.mem_coe.2 (h ▸ b.2))), smul_zero]
  · rw [← Ideal.Quotient.eq]
    have h₁ : Ideal.Quotient.mk I (∑ b : Δ, β.repr (quotientVariable I j * β a) b •
        monomial (b : Fin s →₀ ℕ) (1 : K)) =
        ∑ b : Δ, β.repr (quotientVariable I j * β a) b • β b := by
      rw [← Ideal.Quotient.mkₐ_eq_mk K I, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_smul, Ideal.Quotient.mkₐ_eq_mk, ← hβ b]
    rw [h₁, β.sum_repr, map_mul, hβ]
    rfl
  · rw [relationDefect, orderedEval_monomial, one_smul, orderedEval_sum]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [orderedEval_smul, orderedEval_monomial, one_smul]

theorem X_mul_monomial_one (j : Fin s) (a : Fin s →₀ ℕ) :
    (X j * monomial a 1 : MvPolynomial (Fin s) K) = monomial (a + Finsupp.single j 1) 1 := by
  rw [show (X j : MvPolynomial (Fin s) K) = monomial (Finsupp.single j 1) 1 from rfl,
    monomial_mul_monomial, one_mul, add_comm]

theorem exists_commuting_approximation_lt {m : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hCT : Statements.CommutingTuplesRankStable.{u} m (ε / 2) δ)
    (A : Fin m → Module.End K V) (T : Fin s → Module.End K V)
    (I : Ideal (MvPolynomial (Fin s) K)) [IsReduced (MvPolynomial (Fin s) K ⧸ I)]
    {Δ : Finset (Fin s →₀ ℕ)} (β : Basis Δ K (MvPolynomial (Fin s) K ⧸ I))
    (h0 : (0 : Fin s →₀ ℕ) ∈ Δ) (κ ν σ : ℕ)
    (hμ : commutantDistanceBound Δ.card s ν σ ≤ κ * ν) (hτ : s * Δ.card * σ ≤ κ * ν)
    (hν : (ν : ℝ) < ε * δ / (2 * ((max 1 (m.choose 2) : ℕ) : ℝ) * (1 + 5 * (κ : ℝ))) *
      finrank K V)
    (hAA : ∀ i l, rk (comm (A i) (A l)) ≤ ν) (hAT : ∀ i j, rk (comm (A i) (T j)) ≤ ν)
    (hD : ∀ j a, rk (relationDefect T I β j a) ≤ σ) :
    ∃ (A' : Fin m → Module.End K V) (T' : Fin s → Module.End K V),
      (∀ i l, A' i * A' l = A' l * A' i) ∧ (∀ i j, A' i * T' j = T' j * A' i) ∧
      (∀ j l, T' j * T' l = T' l * T' j) ∧
      (∀ i, (rk (A i - A' i) : ℝ) < ε * finrank K V ∧ (IsUnit (A i) → IsUnit (A' i))) ∧
      (∀ j, (rk (T j - T' j) : ℝ) < ε * finrank K V ∧ (IsUnit (T j) → IsUnit (T' j))) ∧
      ((∀ j a, relationDefect T I β j a = 0) → T' = T) := by
  obtain ⟨A', T', hAA', hAT', hTT', hA', hT', hE⟩ := exists_commuting_approximation
    (half_pos hε).le hδ hCT A T I β h0 ν σ hAA hAT hD
  have hP : 1 ≤ max 1 (m.choose 2) := le_max_left _ _
  refine ⟨A', T', hAA', hAT', hTT', fun i => ⟨(hA' i).1.trans_lt ?_, (hA' i).2⟩,
    fun j => ⟨?_, (hT' j).2⟩, hE⟩
  · exact modulus_bound hδ hδ1 hP (le_max_right _ _) hμ hν
  · exact modulus_bound_le hε hδ hδ1 hP ((hT' j).1.trans hτ) hν

theorem commutantDistanceBound_eq (d s ν σ : ℕ) :
    commutantDistanceBound d s ν σ = (d + 1) ^ 2 * (d * (ν + 2 * (s * d * σ))) := rfl

theorem multiplication_table_modulus : Statements.MultiplicationTableModulus.{u} := by
  intro m s q ε δ hε hδ hδ1 hCT K _ n A T I Δ hred h0 hcard hind hspan hAA hAT hrel
  classical
  let β : Basis Δ K (MvPolynomial (Fin s) K ⧸ I) := Basis.mk hind hspan.ge
  have hβ : ∀ a : Δ, β a = Ideal.Quotient.mk I (monomial (a : Fin s →₀ ℕ) 1) := fun a =>
    Basis.mk_apply _ _ _
  let Al : Fin m → Module.End K (Fin n → K) := fun i => Matrix.toLinAlgEquiv' (A i)
  let Tl : Fin s → Module.End K (Fin n → K) := fun j => Matrix.toLinAlgEquiv' (T j)
  have hD : ∀ j (a : Δ), ∃ p : MvPolynomial (Fin s) K, (p.support : Set (Fin s →₀ ℕ)) ⊆ Δ ∧
      X j * monomial (a : Fin s →₀ ℕ) 1 - p ∈ I ∧
      relationDefect Tl I β j a = Matrix.toLinAlgEquiv'
        (T j * Statements.orderedEval T (monomial (a : Fin s →₀ ℕ) (1 : K)) -
          Statements.orderedEval T p) := by
    intro j a
    obtain ⟨p, hp, hpI, hpD⟩ := exists_relationDefect_eq Tl I β hβ j a
    refine ⟨p, hp, hpI, ?_⟩
    rw [hpD, map_sub, map_mul, toLinAlgEquiv'_orderedEval, toLinAlgEquiv'_orderedEval]
  have hDr : ∀ j (a : Δ), (rk (relationDefect Tl I β j a) : ℝ) <
      ε * δ / (2 * ((max 1 (m.choose 2) : ℕ) : ℝ) *
        (1 + 5 * ((q * (q + 1) ^ 2 * (1 + 2 * s * q) : ℕ) : ℝ))) * n := by
    intro j a
    obtain ⟨p, hp, hpI, hpD⟩ := hD j a
    rw [hpD, rk_toLinAlgEquiv']
    exact hrel j a a.2 p hp hpI
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have hn' : (n : ℝ) = 0 := by exact_mod_cast hn
    have hi : ∀ i : Fin m, False := fun i => by
      have h := hAA i i
      rw [hn', mul_zero] at h
      exact absurd h (not_lt.2 (Nat.cast_nonneg _))
    have hj : ∀ j : Fin s, False := fun j => by
      have h := hDr j ⟨0, h0⟩
      rw [hn', mul_zero] at h
      exact absurd h (not_lt.2 (Nat.cast_nonneg _))
    exact ⟨A, T, ⟨fun i _ => (hi i).elim, fun i _ => (hi i).elim, fun j _ => (hj j).elim,
      fun i => (hi i).elim, fun j => (hj j).elim⟩, fun _ => funext fun j => (hj j).elim⟩
  have hP : (0 : ℝ) < ((max 1 (m.choose 2) : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have hδ' : (0 : ℝ) < ε * δ / (2 * ((max 1 (m.choose 2) : ℕ) : ℝ) *
      (1 + 5 * ((q * (q + 1) ^ 2 * (1 + 2 * s * q) : ℕ) : ℝ))) * n :=
    mul_pos (div_pos (mul_pos hε hδ) (mul_pos (mul_pos two_pos hP) (by positivity)))
      (Nat.cast_pos.2 hn)
  obtain ⟨ν, hνlt, hνle⟩ := exists_nat_lt_forall_le hδ'
  have hfin : finrank K (Fin n → K) = n := Module.finrank_fin_fun K
  have hq : 1 ≤ q := Nat.lt_of_lt_of_le (Finset.card_pos.2 ⟨0, h0⟩) hcard
  obtain ⟨A', T', hAA', hAT', hTT', hA', hT', hE⟩ := exists_commuting_approximation_lt hε hδ hδ1
    hCT Al Tl I β h0 (q * (q + 1) ^ 2 * (1 + 2 * s * q)) ν ν
    (by
      rw [commutantDistanceBound_eq]
      calc (Δ.card + 1) ^ 2 * (Δ.card * (ν + 2 * (s * Δ.card * ν))) =
            Δ.card * (Δ.card + 1) ^ 2 * (1 + 2 * s * Δ.card) * ν := by ring
        _ ≤ q * (q + 1) ^ 2 * (1 + 2 * s * q) * ν := by gcongr)
    (by
      have h₁ : s * Δ.card ≤ q * (q + 1) ^ 2 * (1 + 2 * s * q) :=
        calc s * Δ.card ≤ 1 + 2 * s * q := by nlinarith
          _ ≤ q * (q + 1) ^ 2 * (1 + 2 * s * q) :=
            Nat.le_mul_of_pos_left _ (Nat.mul_pos hq (by positivity))
      exact Nat.mul_le_mul_right ν h₁)
    (by rw [hfin]; exact hνlt)
    (fun i l => hνle _ (by rw [rk_comm_toLinAlgEquiv']; exact hAA i l))
    (fun i j => hνle _ (by rw [rk_comm_toLinAlgEquiv']; exact hAT i j))
    (fun j a => hνle _ (hDr j a))
  rw [hfin] at hA' hT'
  refine ⟨_, _, commutingApproximation_of_toLinAlgEquiv' A T A' T' hAA' hAT' hTT' hA' hT',
    fun hex => funext fun j => ?_⟩
  have hT'eq : T' = Tl := hE fun j a => by
    obtain ⟨p, hp, hpI, hpD⟩ := hD j a
    rw [hpD, hex j a a.2 p hp hpI, sub_self, map_zero]
  show Matrix.toLinAlgEquiv'.symm (T' j) = T j
  rw [hT'eq, AlgEquiv.symm_apply_apply]

theorem totalDegree_le_of_support_subset {p : MvPolynomial (Fin s) K}
    {Δ : Finset (Fin s →₀ ℕ)} {d : ℕ} (h : (p.support : Set (Fin s →₀ ℕ)) ⊆ Δ)
    (hd : ∀ b ∈ Δ, b.degree ≤ d) : p.totalDegree ≤ d := by
  rw [MvPolynomial.totalDegree]
  exact Finset.sup_le fun b hb => hd b (h hb)

theorem reduced_relations_modulus : ∀ (m s q : ℕ) (ε δ : ℝ), 0 < ε → 0 < δ → δ ≤ 1 →
    Statements.CommutingTuplesRankStable.{u} m (ε / 2) δ →
    Statements.ReducedRelationsRankStable.{u} m s q ε
      (ε * δ / (2 * ((max 1 (m.choose 2) : ℕ) : ℝ) *
        (1 + 5 * ((q * (q + 1) ^ 2 * (1 + 2 * s * q ^ 2) : ℕ) : ℝ)))) := by
  intro m s q ε δ hε hδ hδ1 hCT K _ n A T I hred hfd hq hAA hAT hTT hf
  classical
  set δ' := ε * δ / (2 * ((max 1 (m.choose 2) : ℕ) : ℝ) *
    (1 + 5 * ((q * (q + 1) ^ 2 * (1 + 2 * s * q ^ 2) : ℕ) : ℝ))) with hδ'def
  have hpos : (0 : ℝ) < δ' * n := by
    have h := hf 0 I.zero_mem (by rw [totalDegree_zero]; exact Nat.zero_le _)
    have e : Statements.orderedEval T (0 : MvPolynomial (Fin s) K) = 0 := by
      simp [Statements.orderedEval]
    rw [e, Matrix.rank_zero, Nat.cast_zero] at h
    exact h
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, Nat.cast_zero, mul_zero] at hpos
      exact absurd hpos (lt_irrefl 0)
    · exact h
  have hδ'ε : δ' ≤ ε := by
    have hP : (1 : ℝ) ≤ ((max 1 (m.choose 2) : ℕ) : ℝ) := by
      exact_mod_cast le_max_left 1 (m.choose 2)
    have hk : (0 : ℝ) ≤ ((q * (q + 1) ^ 2 * (1 + 2 * s * q ^ 2) : ℕ) : ℝ) := Nat.cast_nonneg _
    have h₁ : (1 : ℝ) ≤ 2 * ((max 1 (m.choose 2) : ℕ) : ℝ) *
        (1 + 5 * ((q * (q + 1) ^ 2 * (1 + 2 * s * q ^ 2) : ℕ) : ℝ)) := by nlinarith
    rw [hδ'def, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hδ1 hε.le, mul_le_mul_of_nonneg_left h₁ hε.le]
  by_cases hI : I = ⊤
  · have h1 : (1 : MvPolynomial (Fin s) K) ∈ I := hI ▸ Submodule.mem_top
    have h := hf 1 h1 (by rw [totalDegree_one]; exact Nat.zero_le _)
    have e : Statements.orderedEval T (1 : MvPolynomial (Fin s) K) = 1 := orderedEval_one T
    rw [e, Matrix.rank_one, Fintype.card_fin] at h
    have hnε : (n : ℝ) < ε * n := h.trans_le (mul_le_mul_of_nonneg_right hδ'ε (Nat.cast_nonneg _))
    have hle : ∀ M : Matrix (Fin n) (Fin n) K, ((M - 1).rank : ℝ) < ε * n := fun M =>
      lt_of_le_of_lt (by
        have := Matrix.rank_le_card_width (M - 1)
        rw [Fintype.card_fin] at this
        exact_mod_cast this) hnε
    refine ⟨fun _ => 1, fun _ => 1, ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun i => ⟨hle _, fun _ => isUnit_one⟩, fun j => ⟨hle _, fun _ => isUnit_one⟩⟩,
      fun _ hex => ?_⟩
    have h10 : (1 : Matrix (Fin n) (Fin n) K) = 0 := by
      have := hex 1 h1
      rwa [e] at this
    funext j
    calc (1 : Matrix (Fin n) (Fin n) K) = T j * 1 := by rw [h10, mul_zero]
      _ = T j := mul_one _
  have : Nontrivial (MvPolynomial (Fin s) K ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
  have htop : monomialSpanAll (K := K) (quotientVariable I) = ⊤ := by
    refine eq_top_iff.2 fun r _ => ?_
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [← aeval_quotientVariable, ← orderedEval_eq_aeval, orderedEval]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  obtain ⟨Δ, h0, hdeg, hind, hspan⟩ := exists_monomial_basis (K := K) (quotientVariable I)
  rw [htop, finrank_top] at hdeg
  rw [htop] at hspan
  let β : Basis Δ K (MvPolynomial (Fin s) K ⧸ I) := Basis.mk hind hspan.ge
  have hβ : ∀ a : Δ, β a = Ideal.Quotient.mk I (monomial (a : Fin s →₀ ℕ) 1) := fun a => by
    rw [Basis.mk_apply, orderedMonomial_eq_aeval (K := K), aeval_quotientVariable]
  have hDcard : Δ.card = finrank K (MvPolynomial (Fin s) K ⧸ I) := by
    rw [Module.finrank_eq_card_basis β, Fintype.card_coe]
  have hD1 : 1 ≤ Δ.card := Finset.card_pos.2 ⟨0, h0⟩
  have hDq : Δ.card ≤ q := hDcard ▸ hq
  have hq1 : 1 ≤ q := hD1.trans hDq
  rw [← hDcard] at hdeg
  let Al : Fin m → Module.End K (Fin n → K) := fun i => Matrix.toLinAlgEquiv' (A i)
  let Tl : Fin s → Module.End K (Fin n → K) := fun j => Matrix.toLinAlgEquiv' (T j)
  have hD : ∀ j (a : Δ), ∃ f ∈ I, f.totalDegree ≤ q ∧
      relationDefect Tl I β j a =
        (Tl j * orderedMonomial Tl (a : Fin s →₀ ℕ) -
          orderedMonomial Tl ((a : Fin s →₀ ℕ) + Finsupp.single j 1)) +
          Matrix.toLinAlgEquiv' (Statements.orderedEval T f) := by
    intro j a
    obtain ⟨p, hp, hpI, hpD⟩ := exists_relationDefect_eq Tl I β hβ j a
    refine ⟨_, hpI, ?_, ?_⟩
    · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · rw [X_mul_monomial_one]
        refine (totalDegree_monomial_le _ _).trans ?_
        rw [sum_id_eq_degree, map_add, Finsupp.degree_single]
        have := hdeg a a.2
        omega
      · refine totalDegree_le_of_support_subset hp fun b hb => (hdeg b hb).trans ?_
        omega
    · rw [hpD, toLinAlgEquiv'_orderedEval, orderedEval_sub, X_mul_monomial_one,
        orderedEval_monomial, one_smul, orderedEval_monomial, one_smul]
      abel
  have hδ'n : (0 : ℝ) < δ' * n := hpos
  obtain ⟨ν, hνlt, hνle⟩ := exists_nat_lt_forall_le hδ'n
  have hTc : ∀ j i, rk (comm (Tl j) (Tl i)) ≤ ν := fun j i =>
    hνle _ (by rw [rk_comm_toLinAlgEquiv']; exact hTT j i)
  have hDr : ∀ j (a : Δ), rk (relationDefect Tl I β j a) ≤ Δ.card * ν := by
    intro j a
    obtain ⟨f, hfI, hfd, hfD⟩ := hD j a
    rw [hfD]
    have h₁ := rk_add_le (Tl j * orderedMonomial Tl (a : Fin s →₀ ℕ) -
      orderedMonomial Tl ((a : Fin s →₀ ℕ) + Finsupp.single j 1))
      (Matrix.toLinAlgEquiv' (Statements.orderedEval T f))
    have h₂ := rk_mul_orderedMonomial_sub_le Tl (a : Fin s →₀ ℕ) j
    have h₃ : ∑ i, (a : Fin s →₀ ℕ) i * rk (comm (Tl j) (Tl i)) ≤
        (a : Fin s →₀ ℕ).degree * ν := by
      rw [← sum_apply_eq_degree, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hTc j i)
    have h₄ : rk (Matrix.toLinAlgEquiv' (Statements.orderedEval T f)) ≤ ν := by
      rw [rk_toLinAlgEquiv']
      exact hνle _ (hf f hfI hfd)
    have h₅ := hdeg a a.2
    have h₆ : (a : Fin s →₀ ℕ).degree * ν ≤ (Δ.card - 1) * ν := Nat.mul_le_mul_right _ h₅
    have h₇ : (Δ.card - 1) * ν + ν = Δ.card * ν := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hD1]
    omega
  have hfin : finrank K (Fin n → K) = n := Module.finrank_fin_fun K
  obtain ⟨A', T', hAA', hAT', hTT', hA', hT', hE⟩ := exists_commuting_approximation_lt hε hδ hδ1
    hCT Al Tl I β h0 (q * (q + 1) ^ 2 * (1 + 2 * s * q ^ 2)) ν (Δ.card * ν)
    (by
      rw [commutantDistanceBound_eq]
      calc (Δ.card + 1) ^ 2 * (Δ.card * (ν + 2 * (s * Δ.card * (Δ.card * ν)))) =
            Δ.card * (Δ.card + 1) ^ 2 * (1 + 2 * s * Δ.card ^ 2) * ν := by ring
        _ ≤ q * (q + 1) ^ 2 * (1 + 2 * s * q ^ 2) * ν := by gcongr)
    (by
      have h₁ : s * Δ.card * Δ.card ≤ q * (q + 1) ^ 2 * (1 + 2 * s * q ^ 2) :=
        calc s * Δ.card * Δ.card ≤ s * q * q := Nat.mul_le_mul (Nat.mul_le_mul_left _ hDq) hDq
          _ ≤ 1 + 2 * s * q ^ 2 := by
            have e : s * q * q = s * q ^ 2 := by ring
            have e2 : 2 * s * q ^ 2 = 2 * (s * q ^ 2) := by ring
            omega
          _ ≤ q * (q + 1) ^ 2 * (1 + 2 * s * q ^ 2) :=
            Nat.le_mul_of_pos_left _ (Nat.mul_pos hq1 (by positivity))
      calc s * Δ.card * (Δ.card * ν) = s * Δ.card * Δ.card * ν := by ring
        _ ≤ _ := Nat.mul_le_mul_right ν h₁)
    (by rw [hfin]; exact hνlt)
    (fun i l => hνle _ (by rw [rk_comm_toLinAlgEquiv']; exact hAA i l))
    (fun i j => hνle _ (by rw [rk_comm_toLinAlgEquiv']; exact hAT i j)) hDr
  rw [hfin] at hA' hT'
  refine ⟨_, _, commutingApproximation_of_toLinAlgEquiv' A T A' T' hAA' hAT' hTT' hA' hT',
    fun hcomm hex => funext fun j => ?_⟩
  have hT'eq : T' = Tl := hE fun j a => by
    obtain ⟨f, hfI, -, hfD⟩ := hD j a
    have h₁ : Tl j * orderedMonomial Tl (a : Fin s →₀ ℕ) -
        orderedMonomial Tl ((a : Fin s →₀ ℕ) + Finsupp.single j 1) = 0 := by
      refine eq_zero_of_rk_eq_zero _ (Nat.le_zero.1 ((rk_mul_orderedMonomial_sub_le Tl _ j).trans
        (le_of_eq (Finset.sum_eq_zero fun i _ => ?_))))
      have hc : comm (Tl j) (Tl i) = 0 := by
        rw [B0038.comm, ← map_mul, ← map_mul, hcomm j i, sub_self]
      rw [hc, rk_zero, mul_zero]
    rw [hfD, h₁, hex f hfI, map_zero, add_zero]
  show Matrix.toLinAlgEquiv'.symm (T' j) = T j
  rw [hT'eq, AlgEquiv.symm_apply_apply]

theorem commutingTuplesRankStable_two {ε δ : ℝ}
    (h : ∀ (K : Type u) [Field K] (n : ℕ) (A B : Matrix (Fin n) (Fin n) K),
      ((A * B - B * A).rank : ℝ) < δ * n →
        ∃ A' B' : Matrix (Fin n) (Fin n) K, A' * B' = B' * A' ∧
          ((A - A').rank : ℝ) < ε * n ∧ ((B - B').rank : ℝ) < ε * n ∧
          (IsUnit A → IsUnit A') ∧ (IsUnit B → IsUnit B')) :
    Statements.CommutingTuplesRankStable.{u} 2 ε (min 1 δ) := by
  intro K _ n X hX
  obtain ⟨A', B', hc, hA, hB, hAu, hBu⟩ := h K n (X 0) (X 1)
    ((hX 0 1).trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)))
  exact ⟨![A', B'], Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨rfl, hc⟩,
    Fin.forall_fin_two.2 ⟨hc.symm, rfl⟩⟩, Fin.forall_fin_two.2 ⟨⟨hA, hAu⟩, ⟨hB, hBu⟩⟩⟩

theorem reduced_relations_stability_two : ∀ ε : ℝ, 0 < ε → ∀ s q : ℕ, ∃ δ : ℝ, 0 < δ ∧
    Statements.ReducedRelationsRankStable.{u} 2 s q ε δ := by
  intro ε hε s q
  obtain ⟨δP, hδP, hP⟩ := commuting_pairs_rank_stable.{u} (ε / 2) (half_pos hε)
  have hδ : 0 < min 1 δP := lt_min one_pos hδP
  have hC : (0 : ℝ) < ((max 1 (Nat.choose 2 2) : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  exact ⟨_, div_pos (mul_pos hε hδ) (mul_pos (mul_pos two_pos hC) (by positivity)),
    reduced_relations_modulus 2 s q ε (min 1 δP) hε hδ (min_le_left _ _)
      (commutingTuplesRankStable_two hP)⟩

theorem reduced_relations_stability : Statements.ReducedRelationsStability.{u} :=
  ⟨reduced_relations_modulus, reduced_relations_stability_two⟩

end

end B0134
