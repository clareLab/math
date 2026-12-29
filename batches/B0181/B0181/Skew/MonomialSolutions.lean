module

public import B0181.Configuration.Commutators
public import B0181.Skew.Reciprocal

@[expose] public section

open B0178

namespace B0181.GateSystem

variable {Λ A M R K : Type} [Field K] {p : ℕ} {S : GateSystem Λ A M}
  {n : Λ → ℕ} {c : Λ → K}

structure IsMonomialSolution (S : GateSystem Λ A M) (p : ℕ) (n : Λ → ℕ) (c : Λ → K) : Prop where
  injective : ∀ x y, n x = n y → c x = c y → x = y
  ne_zero : ∀ x, c x ≠ 0
  one : n S.one = 0 ∧ c S.one = 1
  sum : ∀ g, n (S.sum g) = n (S.summand₁ g) ∧ n (S.sum g) = n (S.summand₂ g) ∧
    c (S.sum g) = c (S.summand₁ g) + c (S.summand₂ g)
  product : ∀ g, n (S.product g) = n (S.factor₁ g) + n (S.factor₂ g) ∧
    c (S.product g) = c (S.factor₁ g) * c (S.factor₂ g) ^ p ^ n (S.factor₁ g)

theorem IsMonomialSolution.isGateValuation [Fact p.Prime] [CharP K p]
    (h : S.IsMonomialSolution p n c) :
    IsGateValuation S (fun x =>
      monomialElement K p (FractionRing (MvPolynomial ℕ K)) (n x) (c x)) := by
  refine ⟨fun x y he => ?_, fun x => monomialElement_ne_zero (h.ne_zero x), ?_, fun g => ?_,
    fun g => ?_⟩
  · obtain ⟨hn, hc⟩ := eq_of_monomialElement_eq (h.ne_zero x) he
    exact h.injective x y hn hc
  · rw [h.one.1, h.one.2, monomialElement_zero_one]
  · obtain ⟨h₁, h₂, he⟩ := h.sum g
    rw [← h₁, ← h₂, he, monomialElement_add]
  · rw [(h.product g).1, (h.product g).2, monomialElement_mul]

theorem IsMonomialSolution.isAdmissible [Fact p.Prime] [CharP K p]
    (h : S.IsMonomialSolution p n c)
    (hf : ∀ g, S.factor₁ g ≠ S.one ∧ S.factor₂ g ≠ S.one) : S.IsAdmissible := by
  constructor
  · intro g
    have hs := (h.sum g).2.2
    constructor
    · intro he
      rw [he] at hs
      exact h.ne_zero _ (add_left_cancel (hs.symm.trans (add_zero _).symm))
    · intro he
      rw [he] at hs
      exact h.ne_zero _ (add_right_cancel (hs.symm.trans (zero_add _).symm))
  · intro g
    obtain ⟨hn, hc⟩ := h.product g
    refine ⟨(hf g).1, (hf g).2, ?_, ?_⟩
    · intro he
      rw [he] at hn hc
      have hn' : n (S.factor₂ g) = 0 := by omega
      have hp : c (S.factor₂ g) ^ p ^ n (S.product g) = 1 :=
        mul_left_cancel₀ (h.ne_zero _) (hc.symm.trans (mul_one _).symm)
      have h₀ : c (S.factor₂ g) = 1 := by
        exact (show Function.Injective (fun x : K => x ^ p ^ n (S.product g)) from
          (iterateFrobenius K p (n (S.product g))).injective)
          (hp.trans (one_pow _).symm)
      exact (hf g).2 (h.injective _ _ (hn'.trans h.one.1.symm) (h₀.trans h.one.2.symm))
    · intro he
      rw [he] at hn hc
      have hn' : n (S.factor₁ g) = 0 := by omega
      rw [hn', pow_zero, pow_one] at hc
      have h₀ : c (S.factor₁ g) = 1 := mul_right_cancel₀ (h.ne_zero _)
        (hc.symm.trans (one_mul _).symm)
      exact (hf g).1 (h.injective _ _ (hn'.trans h.one.1.symm) (h₀.trans h.one.2.symm))

theorem IsMonomialSolution.exists_commutator [Fact p.Prime] [IsAlgClosed K] [Finite Λ]
    [Finite R] (h : S.IsMonomialSolution p n c) {r : R → Λ} (hr : ∀ s, r s ≠ S.one)
    (hn : ∀ s, n (r s) = 0) :
    ∃ (d : Λ ⊕ R × Fin 4 → ℕ) (v : Λ ⊕ R × Fin 4 → K),
      (S.commutatorSystem r).IsMonomialSolution p d v := by
  classical
  obtain ⟨N, hN⟩ := (Set.finite_range n).bddAbove
  let j (s : R) := N + ((Finite.equivFin R) s).val
  have hj (s t : R) (he : j s = j t) : s = t :=
    (Finite.equivFin R).injective (Fin.ext (Nat.add_left_cancel he))
  have hl (s : R) : 1 < p ^ (3 * j s + 1) :=
    Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
  choose b hb using fun s => IsAlgClosed.exists_pow_nat_eq (c (r s))
    (Nat.sub_pos_of_lt (hl s))
  have h₀ (s : R) : b s ≠ 0 := by
    intro he
    have he' := hb s
    rw [he, zero_pow (Nat.sub_pos_of_lt (hl s)).ne'] at he'
    exact h.ne_zero _ he'.symm
  have hpow (s : R) : b s ^ p ^ (3 * j s + 1) = c (r s) * b s := by
    conv_lhs => rw [← Nat.sub_add_cancel (hl s).le, pow_succ]
    rw [hb]
  let d : Λ ⊕ R × Fin 4 → ℕ := Sum.elim n fun z =>
    ![3 * j z.1 + 1, 3 * j z.1 + 2, 6 * j z.1 + 3, 6 * j z.1 + 3] z.2
  let v : Λ ⊕ R × Fin 4 → K := Sum.elim c fun z =>
    ![1, b z.1, c (r z.1) * b z.1, b z.1] z.2
  refine ⟨d, v, ?_, ?_, h.one, h.sum, ?_⟩
  · rintro (x | ⟨s, i⟩) (y | ⟨t, k⟩) he hc
    · exact congrArg Sum.inl (h.injective x y he hc)
    · have hnx : n x ≤ j t := (hN (Set.mem_range_self x)).trans (Nat.le_add_right _ _)
      fin_cases k <;> simp [d] at he <;> omega
    · have hny : n y ≤ j s := (hN (Set.mem_range_self y)).trans (Nat.le_add_right _ _)
      fin_cases i <;> simp [d] at he <;> omega
    · have hst : s = t := by
        apply hj
        fin_cases i <;> fin_cases k <;> simp [d] at he <;> omega
      subst t
      have hne : c (r s) * b s ≠ b s := by
        intro h'
        have hu : c (r s) = 1 := mul_right_cancel₀ (h₀ s) (h'.trans (one_mul _).symm)
        exact hr s (h.injective _ _ ((hn s).trans h.one.1.symm) (hu.trans h.one.2.symm))
      fin_cases i <;> fin_cases k <;> first
        | rfl
        | (solve | simp [d] at he)
        | (simp [d] at he; omega)
        | exact (hne hc).elim
        | exact (hne hc.symm).elim
  · rintro (x | ⟨s, i⟩)
    · exact h.ne_zero x
    · fin_cases i <;> simp [v, h₀, h.ne_zero]
  · rintro (g | ⟨s, i⟩)
    · exact h.product g
    · fin_cases i <;>
        simp [commutatorSystem, d, v, hpow, hn] <;> omega

end B0181.GateSystem
