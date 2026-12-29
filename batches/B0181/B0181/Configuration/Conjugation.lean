module

public import B0181.Skew.MonomialSolutions

@[expose] public section

open B0178

namespace B0181

structure DifferenceGateSystem (Λ A M J T : Type) extends GateSystem Λ A M where
  operator : T → J
  argument : T → Λ
  value : T → Λ

namespace DifferenceGateSystem

variable {Λ A M J T K : Type} [Field K] (S : DifferenceGateSystem Λ A M J T)

def conjugationSystem : GateSystem (Λ ⊕ J ⊕ T) A (M ⊕ T ⊕ T) where
  one := .inl S.one
  summand₁ g := .inl (S.summand₁ g)
  summand₂ g := .inl (S.summand₂ g)
  sum g := .inl (S.sum g)
  factor₁
    | .inl g => .inl (S.factor₁ g)
    | .inr (.inl t) => .inr (.inl (S.operator t))
    | .inr (.inr t) => .inl (S.value t)
  factor₂
    | .inl g => .inl (S.factor₂ g)
    | .inr (.inl t) => .inl (S.argument t)
    | .inr (.inr t) => .inr (.inl (S.operator t))
  product
    | .inl g => .inl (S.product g)
    | .inr (.inl t) => .inr (.inr t)
    | .inr (.inr t) => .inr (.inr t)

abbrev Nonunit := {x : Λ // x ≠ S.one}

def scalar (x : S.Nonunit) : Λ ⊕ J ⊕ T := .inl x.val

def system := S.conjugationSystem.commutatorSystem S.scalar

structure IsSolution (σ : J → K ≃+* K) (c : Λ → K) : Prop where
  one : c S.one = 1
  sum : ∀ g, c (S.sum g) = c (S.summand₁ g) + c (S.summand₂ g)
  product : ∀ g, c (S.product g) = c (S.factor₁ g) * c (S.factor₂ g)
  apply : ∀ t, c (S.value t) = σ (S.operator t) (c (S.argument t))

def spectrum : Set ℕ :=
  {p | p.Prime ∧ ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : CharP L p)
    (τ : J → L ≃+* L) (c : Λ → L), S.IsSolution τ c}

def IsAdmissible : Prop :=
  (∀ g, S.factor₁ g ≠ S.one ∧ S.factor₂ g ≠ S.one) ∧
  (∀ t, S.argument t ≠ S.one ∧ S.value t ≠ S.one) ∧ Function.Injective S.value

structure IsInjectiveSolution (p : ℕ) (n : J → ℕ) (c : Λ → K) : Prop where
  injective : Function.Injective c
  ne_zero : ∀ x, c x ≠ 0
  one : c S.one = 1
  sum : ∀ g, c (S.sum g) = c (S.summand₁ g) + c (S.summand₂ g)
  product : ∀ g, c (S.product g) = c (S.factor₁ g) * c (S.factor₂ g)
  apply : ∀ t, c (S.value t) = c (S.argument t) ^ p ^ n (S.operator t)
  distinct : Function.Injective n
  positive : ∀ j, 0 < n j

def injectiveSpectrum : Set ℕ :=
  {p | p.Prime ∧ ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : CharP L p)
    (n : J → ℕ) (c : Λ → L), S.IsInjectiveSolution p n c}

def degree (n : J → ℕ) : Λ ⊕ J ⊕ T → ℕ
  | .inl _ => 0
  | .inr (.inl j) => n j
  | .inr (.inr t) => n (S.operator t)

def coefficient (c : Λ → K) : Λ ⊕ J ⊕ T → K
  | .inl x => c x
  | .inr (.inl _) => 1
  | .inr (.inr t) => c (S.value t)

variable {S}

theorem isSolution_of_satisfiesEquations {σ : K ≃+* K} {w c}
    (h : S.system.SatisfiesEquations σ w c) :
    ∃ (τ : J → K ≃+* K) (v : Λ → K), S.IsSolution τ v := by
  obtain ⟨H, hw⟩ := h.of_commutatorSystem
  let z := w ∘ Sum.inl
  let b := c ∘ Sum.inl
  have hz (x : Λ) : z (.inl x) = 0 := by
    by_cases hx : x = S.one
    · exact hx.symm ▸ H.weight_one
    · exact hw ⟨x, hx⟩
  refine ⟨fun j => σ ^ z (.inr (.inl j)), fun x => b (.inl x), H.one,
    fun g => H.sum g (hz _) (hz _) (hz _), fun g => ?_, fun t => ?_⟩
  · have he := H.product (.inl g)
    change b (.inl (S.product g)) = b (.inl (S.factor₁ g)) *
      (σ ^ z (.inl (S.factor₁ g))) (b (.inl (S.factor₂ g))) at he
    rwa [hz, zpow_zero] at he
  · let i : Λ ⊕ J ⊕ T := .inr (.inl (S.operator t))
    have he := (H.product (.inr (.inr t))).symm.trans (H.product (.inr (.inl t)))
    change b (.inl (S.value t)) * (σ ^ z (.inl (S.value t))) (b i) =
      b i * (σ ^ z i) (b (.inl (S.argument t))) at he
    rw [hz, zpow_zero, mul_comm (b i)] at he
    exact mul_right_cancel₀ (H.ne_zero i) he

theorem IsInjectiveSolution.monomial {p : ℕ} {n : J → ℕ} {c : Λ → K}
    (h : S.IsInjectiveSolution p n c) (hS : S.IsAdmissible) :
    S.conjugationSystem.IsMonomialSolution p (S.degree n) (S.coefficient c) := by
  refine ⟨?_, ?_, ⟨rfl, h.one⟩, fun g => ⟨rfl, rfl, h.sum g⟩, ?_⟩
  · have hn (t : T) : c (S.value t) ≠ 1 :=
      fun he => (hS.2.1 t).2 (h.injective (he.trans h.one.symm))
    rintro (x | j | t) (y | k | u) he hc
    · exact congrArg Sum.inl (h.injective hc)
    · exact ((h.positive k).ne he).elim
    · exact ((h.positive _).ne he).elim
    · exact ((h.positive j).ne' he).elim
    · exact congrArg (fun x => Sum.inr (Sum.inl x)) (h.distinct he)
    · exact (hn u hc.symm).elim
    · exact ((h.positive _).ne' he).elim
    · exact (hn t hc).elim
    · exact congrArg (fun x => Sum.inr (Sum.inr x)) (hS.2.2 (h.injective hc))
  · rintro (x | j | t)
    · exact h.ne_zero x
    · exact one_ne_zero
    · exact h.ne_zero _
  · rintro (g | t | t)
    · simp [conjugationSystem, degree, coefficient, h.product]
    · simp [conjugationSystem, degree, coefficient, h.apply]
    · simp [conjugationSystem, degree, coefficient]

theorem isAdmissible_system (hS : S.IsAdmissible) {p : ℕ} (hp : p ∈ S.injectiveSpectrum) :
    S.system.IsAdmissible := by
  obtain ⟨hprime, L, _, _, _, n, c, h⟩ := hp
  have : Fact p.Prime := ⟨hprime⟩
  apply GateSystem.isAdmissible_commutatorSystem
  · apply (h.monomial hS).isAdmissible
    rintro (g | t | t) <;> simp [conjugationSystem, hS.1, hS.2.1]
  · exact fun x he => x.2 (Sum.inl_injective he)

end DifferenceGateSystem

end B0181
