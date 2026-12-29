module

public import B0181.Configuration.PowerRelations
public import B0181.Configuration.TripleProducts

@[expose] public section

noncomputable section

open B0178

namespace B0181.PowerIndex

open MvPolynomial Finsupp

variable {R Λ K : Type} [Field K] {h : ℕ}

def exponents : PowerIndex h → Fin 3 → ℕ
  | parameter => ![1, 0, 0]
  | multiple => ![1, 0, 0]
  | left i => ![i.val, 1, 0]
  | right i => ![i.val, 0, 1]
  | result => ![h, 1, 1]

def coefficient (x : K) : PowerIndex h → K
  | multiple => x
  | left i => x ^ i.val
  | _ => 1

def degrees (s : R) (a : PowerIndex h) : R × Fin 3 →₀ ℕ :=
  single (s, 0) (exponents a 0) + single (s, 1) (exponents a 1) +
    single (s, 2) (exponents a 2)

def polynomial (x : R → K) (z : R × PowerIndex h) : MvPolynomial (R × Fin 3) K :=
  MvPolynomial.monomial (degrees z.1 z.2) (coefficient (x z.1) z.2)

theorem degrees_apply (s : R) (a : PowerIndex h) (i : Fin 3) :
    degrees s a (s, i) = exponents a i := by
  classical
  fin_cases i <;> simp [degrees]

theorem degrees_ne_zero (s : R) (a : PowerIndex h) : degrees s a ≠ 0 := by
  intro he
  have H (i : Fin 3) := degrees_apply s a i
  rw [he] at H
  have h₀ := H 0
  have h₁ := H 1
  have h₂ := H 2
  cases a <;> simp [exponents] at h₀ h₁ h₂

theorem eq_of_degrees_eq {s t : R} {a b : PowerIndex h} (he : degrees s a = degrees t b) :
    s = t ∧ exponents a = exponents b := by
  classical
  have hst : s = t := by
    by_contra hn
    have H (i : Fin 3) : exponents a i = 0 := by
      rw [← degrees_apply s, he]
      simp [degrees, hn]
    exact degrees_ne_zero s a (by simp [degrees, H])
  subst t
  exact ⟨rfl, funext fun i => by rw [← degrees_apply s a, ← degrees_apply s b, he]⟩

theorem coeff_ne_zero {x : K} (hx : x ≠ 0) (a : PowerIndex h) : coefficient x a ≠ 0 := by
  cases a <;> simp [coefficient, hx]

theorem polynomial_injective {x : R → K} (h₀ : ∀ s, x s ≠ 0) (h₁ : ∀ s, x s ≠ 1) :
    Function.Injective (polynomial (h := h) x) := by
  rintro ⟨s, a⟩ ⟨t, b⟩ he
  obtain ⟨hd, hc⟩ := ((monomial_eq_monomial_iff _ _ _ _).mp he).resolve_right
    (fun h => coeff_ne_zero (h₀ s) a h.1)
  obtain ⟨hst, H⟩ := eq_of_degrees_eq hd
  change s = t at hst
  subst t
  have e₀ := congrFun H 0
  have e₁ := congrFun H 1
  have e₂ := congrFun H 2
  cases a <;> cases b <;>
    simp [exponents, coefficient, h₁, Ne.symm (h₁ s), Fin.ext_iff] at e₀ e₁ e₂ hc ⊢ <;>
    assumption

def value (x : R → K) (y : R × Fin 3 → K) (s : R) : PowerIndex h → K
  | parameter => y (s, 0)
  | multiple => y (s, 0) * x s
  | left i => y (s, 1) * (y (s, 0) * x s) ^ i.val
  | right i => y (s, 2) * y (s, 0) ^ i.val
  | result => y (s, 1) * y (s, 2) * y (s, 0) ^ h

theorem eval_polynomial (x : R → K) (y : R × Fin 3 → K) (s : R) (a : PowerIndex h) :
    eval y (polynomial x (s, a)) = value x y s a := by
  cases a <;> simp [polynomial, degrees, monomial_add_single, ← C_mul_X_pow_eq_monomial,
    exponents, coefficient, value, mul_pow] <;> ring

theorem exists_parameters [Finite R] [Finite Λ] [Infinite K] {x : R → K}
    (h₀ : ∀ s, x s ≠ 0) (h₁ : ∀ s, x s ≠ 1) {c : Λ → K} (hc : ∀ i, c i ≠ 0) (h : ℕ) :
    ∃ y : R × Fin 3 → K,
      Function.Injective (fun z : R × PowerIndex h => value x y z.1 z.2) ∧
      (∀ s (a : PowerIndex h), value x y s a ≠ 0) ∧
      ∀ s (a : PowerIndex h) i, value x y s a ≠ c i := by
  have : Finite (Set.range c) := Set.finite_range _
  let f : Set.range c ⊕ R × PowerIndex h → MvPolynomial (R × Fin 3) K :=
    Sum.elim (fun z => C z.val) (polynomial x)
  have hne (z : R × PowerIndex h) (v : K) : polynomial x z ≠ C v := by
    rw [polynomial, C_apply]
    intro he
    exact ((monomial_eq_monomial_iff _ _ _ _).mp he).elim
      (fun he => degrees_ne_zero _ _ he.1) (fun he => coeff_ne_zero (h₀ _) _ he.1)
  have hi : Function.Injective f := by
    rintro (a | a) (b | b) he
    · exact congrArg Sum.inl (Subtype.ext (C_injective _ _ he))
    · exact (hne _ _ he.symm).elim
    · exact (hne _ _ he).elim
    · exact congrArg Sum.inr (polynomial_injective h₀ h₁ he)
  have hf (z) : f z ≠ 0 := by
    rcases z with ⟨_, i, rfl⟩ | a
    · exact (map_ne_zero_iff C (C_injective _ _)).mpr (hc i)
    · exact monomial_eq_zero.not.mpr (coeff_ne_zero (h₀ _) _)
  obtain ⟨y, hy, hy'⟩ := exists_injective_specialization f hi hf
  refine ⟨y, ?_, ?_, ?_⟩
  · rintro ⟨s, a⟩ ⟨t, b⟩ he
    apply Sum.inr_injective (α := Set.range c)
    apply hy
    simpa [f, eval_polynomial] using he
  · intro s a
    simpa [f, eval_polynomial] using hy' (.inr (s, a))
  · intro s a i he
    have H : (Sum.inr (s, a) : Set.range c ⊕ R × PowerIndex h) =
        .inl ⟨c i, Set.mem_range_self i⟩ := hy (by simpa [f, eval_polynomial] using he)
    contradiction

end B0181.PowerIndex

namespace B0181

open PowerIndex

theorem IsGateValuation.exists_powerSystem {K Λ A M R : Type} [Field K] [Infinite K]
    [Finite Λ] [Finite R] {S : GateSystem Λ A M} {c : Λ → K}
    (hc : IsGateValuation S c) {r : R → Λ} (hr : ∀ s, r s ≠ S.one)
    {h : ℕ} (he : ∀ s, c (r s) ^ h = 1) :
    ∃ v, IsGateValuation (S.powerSystem r h) (v : Λ ⊕ R × PowerIndex h → K) := by
  let x := c ∘ r
  have h₀ (s : R) : x s ≠ 0 := hc.ne_zero _
  have h₁ (s : R) : x s ≠ 1 := fun H => hr s (hc.injective (H.trans hc.one.symm))
  obtain ⟨y, hi, hn, hm⟩ := exists_parameters h₀ h₁ hc.ne_zero h
  let v : Λ ⊕ R × PowerIndex h → K := Sum.elim c fun z => value x y z.1 z.2
  refine ⟨v, ?_, ?_, hc.one, hc.sum, ?_⟩
  · rintro (a | a) (b | b) H
    · exact congrArg Sum.inl (hc.injective H)
    · exact (hm _ _ _ H.symm).elim
    · exact (hm _ _ _ H).elim
    · exact congrArg Sum.inr (hi H)
  · rintro (a | a)
    · exact hc.ne_zero _
    · exact hn _ _
  · rintro (g | ⟨s, i⟩)
    · exact hc.product g
    cases i <;> simp [GateSystem.powerSystem, v, value, Fin.val_succ, pow_succ, mul_assoc,
      mul_pow, x, he, mul_comm, mul_left_comm]

end B0181
