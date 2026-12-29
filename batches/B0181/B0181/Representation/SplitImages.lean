module

public import B0181.Configuration.SplitImages

@[expose] public section

noncomputable section

open B0178

namespace B0181.SplitSystem

variable {Λ A M J T K : Type} [Field K] (S : SplitSystem Λ A M J T)

local notation "I" => Λ ⊕ J ⊕ T × Fin 3

def index : I → Option J
  | .inl _ => none
  | .inr (.inl j) => some j
  | .inr (.inr (t, _)) => some (S.operator t)

def coefficient (σ : J → K ≃+* K) (c : Λ → K) : I → K
  | .inl x => c x
  | .inr (.inl _) => 1
  | .inr (.inr (t, i)) =>
      if i = 0 then σ (S.operator t) (c (S.argument t)) else c (S.operand t i)

variable {S} {σ : J → K ≃+* K} {c : Λ → K}

theorem IsInjectiveSolution.coefficient_ne_zero (h : S.IsInjectiveSolution σ c)
    (x : I) : S.coefficient σ c x ≠ 0 := by
  rcases x with a | j | ⟨t, i⟩
  · exact h.ne_zero _
  · exact one_ne_zero
  · by_cases hi : i = 0 <;> simp [coefficient, hi, h.ne_zero]

theorem IsInjectiveSolution.coefficient_injective (h : S.IsInjectiveSolution σ c)
    (hs : S.IsAdmissible) (x y : I) (hi : S.index x = S.index y)
    (hc : S.coefficient σ c x = S.coefficient σ c y) : x = y := by
  have hn (t : T) (i : Fin 3) : c (S.operand t i) ≠ 1 :=
    fun H => hs.2.1 t i (h.injective (H.trans h.one.symm))
  have ho (t : T) : c (S.argument t) ≠ 1 := hn t 0
  have hm (t : T) (i : Fin 3) : S.coefficient σ c (.inr (.inr (t, i))) ≠ 1 := by
    by_cases h₀ : i = 0
    · simp [coefficient, h₀, ho]
    · simpa [coefficient, h₀] using hn t i
  rcases x with a | j | ⟨t, i⟩ <;> rcases y with b | k | ⟨u, l⟩ <;> simp [index] at hi
  · exact congrArg Sum.inl (h.injective hc)
  · rw [hi]
  · exact (hm u l hc.symm).elim
  · exact (hm t i hc).elim
  · by_cases h₁ : i = 0
    · subst i
      by_cases h₂ : l = 0
      · subst l
        simp only [coefficient, ↓reduceIte, hi] at hc
        have htu : (t, (0 : Fin 3)) = (u, 0) :=
          hs.2.2 (Prod.ext hi (h.injective ((σ _).injective hc)))
        rw [htu]
      · rw [coefficient, ite_eq_left rfl, coefficient, ite_eq_right h₂] at hc
        exact (h.distinct t u hi l h₂ hc).elim
    · by_cases h₂ : l = 0
      · subst l
        rw [coefficient, ite_eq_right h₁, coefficient, ite_eq_left rfl] at hc
        exact (h.distinct u t hi.symm i h₁ hc.symm).elim
      · rw [coefficient, ite_eq_right h₁, coefficient, ite_eq_right h₂] at hc
        have htu : (t, i) = (u, l) := hs.2.2 (Prod.ext hi (h.injective hc))
        rw [htu]

theorem IsInjectiveSolution.monomial (h : S.IsInjectiveSolution σ c) (hs : S.IsAdmissible)
    {n : J → ℕ} (hn : Function.Injective n) (hp : ∀ i, 0 < n i) {p : ℕ}
    (he : ∀ i z, σ i z = z ^ p ^ n i) :
    S.system.IsMonomialSolution p (fun x => (S.index x).elim 0 n) (S.coefficient σ c) := by
  have hi : Function.Injective (fun i : Option J => i.elim 0 n) := by
    rintro (_ | i) (_ | j) H
    · rfl
    · exact ((hp j).ne H).elim
    · exact ((hp i).ne' H).elim
    · exact congrArg some (hn H)
  refine ⟨fun x y H => h.coefficient_injective hs x y (hi H), h.coefficient_ne_zero,
    ⟨rfl, h.one⟩, ?_, ?_⟩
  · rintro (g | t)
    · exact ⟨rfl, rfl, h.sum g⟩
    · exact ⟨rfl, rfl, h.apply t⟩
  · rintro (g | ⟨t, i⟩)
    · simp [system, index, coefficient, Option.elim, h.product]
    · by_cases hi : i = 0 <;> simp [system, index, coefficient, Option.elim, hi, he]

theorem IsInjectiveSolution.exists_isGateValuation [Finite Λ] [Finite J] [Finite T]
    [Infinite K] (h : S.IsInjectiveSolution (fun _ => 1) c) (hs : S.IsAdmissible) :
    ∃ v : I → K, IsGateValuation S.system v := by
  let f := S.coefficient (fun _ => 1) c
  let d : Option J → J →₀ ℕ := fun o => o.elim 0 fun j => Finsupp.single j 1
  have hd : Function.Injective d := by
    classical
    rintro (_ | j) (_ | k) he
    · rfl
    · have H := congrArg (fun z : J →₀ ℕ => z k) he
      simp [d, Option.elim] at H
    · have H := congrArg (fun z : J →₀ ℕ => z j) he
      simp [d, Option.elim] at H
    · by_contra hn
      have hne : j ≠ k := fun he => hn (by rw [he])
      have H := congrArg (fun z : J →₀ ℕ => z j) he
      simp [d, Option.elim, hne] at H
  let F (i : I) := MvPolynomial.monomial (d (S.index i)) (f i)
  have hinj : Function.Injective F := by
    intro i j he
    rcases (MvPolynomial.monomial_eq_monomial_iff _ _ _ _).mp he with H | H
    · exact h.coefficient_injective hs _ _ (hd H.1) H.2
    · exact (h.coefficient_ne_zero i H.1).elim
  obtain ⟨y, hy, hn⟩ := exists_injective_specialization F hinj fun i =>
    MvPolynomial.monomial_eq_zero.not.mpr (h.coefficient_ne_zero i)
  let v (i : I) := MvPolynomial.eval y (F i)
  have he (i : I) : v i = f i * (S.index i).elim 1 y := by
    unfold v F
    cases S.index i <;>
      simp [d, Option.elim, ← MvPolynomial.C_mul_X_pow_eq_monomial, ← MvPolynomial.C_apply]
  refine ⟨v, hy, hn, ?_, ?_, ?_⟩
  · simp [he, system, f, coefficient, index, Option.elim, h.one]
  · rintro (g | t)
    · simp [he, system, f, coefficient, index, Option.elim, h.sum]
    · have H : c (S.argument t) = c (S.value t) + c (S.complement t) := h.apply t
      simp [he, system, f, coefficient, index, operand, Option.elim, H, add_mul]
  · rintro (g | ⟨t, i⟩)
    · simp [he, system, f, coefficient, index, Option.elim, h.product]
    · by_cases hi : i = 0 <;> simp [he, system, f, coefficient, index, Option.elim, hi, mul_comm]

end B0181.SplitSystem
