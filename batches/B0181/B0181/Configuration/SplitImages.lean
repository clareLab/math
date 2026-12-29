module

public import B0181.Configuration.Conjugation
public import B0181.PowerCharacteristicSets

@[expose] public section

open B0178

namespace B0181

structure SplitSystem (Λ A M J T : Type) extends DifferenceGateSystem Λ A M J T where
  complement : T → Λ

namespace SplitSystem

variable {Λ A M J T K : Type} [Field K] (S : SplitSystem Λ A M J T)

def operand (t : T) : Fin 3 → Λ := ![S.argument t, S.value t, S.complement t]

def IsAdmissible : Prop :=
  (∀ g, S.factor₁ g ≠ S.one ∧ S.factor₂ g ≠ S.one) ∧
  (∀ t i, S.operand t i ≠ S.one) ∧
    Function.Injective (fun w : T × Fin 3 => (S.operator w.1, S.operand w.1 w.2))

structure IsSolution (σ : J → K ≃+* K) (c : Λ → K) : Prop where
  one : c S.one = 1
  sum : ∀ g, c (S.sum g) = c (S.summand₁ g) + c (S.summand₂ g)
  product : ∀ g, c (S.product g) = c (S.factor₁ g) * c (S.factor₂ g)
  apply : ∀ t, σ (S.operator t) (c (S.argument t)) = c (S.value t) + c (S.complement t)

structure IsInjectiveSolution (σ : J → K ≃+* K) (c : Λ → K) : Prop extends S.IsSolution σ c where
  injective : Function.Injective c
  ne_zero : ∀ x, c x ≠ 0
  distinct : ∀ t u, S.operator t = S.operator u → ∀ i : Fin 3, i ≠ 0 →
    σ (S.operator t) (c (S.argument t)) ≠ c (S.operand u i)

def system : GateSystem (Λ ⊕ J ⊕ T × Fin 3) (A ⊕ T) (M ⊕ T × Fin 3) where
  one := .inl S.one
  summand₁
    | .inl g => .inl (S.summand₁ g)
    | .inr t => .inr (.inr (t, 1))
  summand₂
    | .inl g => .inl (S.summand₂ g)
    | .inr t => .inr (.inr (t, 2))
  sum
    | .inl g => .inl (S.sum g)
    | .inr t => .inr (.inr (t, 0))
  factor₁
    | .inl g => .inl (S.factor₁ g)
    | .inr (t, i) => if i = 0 then .inr (.inl (S.operator t)) else .inl (S.operand t i)
  factor₂
    | .inl g => .inl (S.factor₂ g)
    | .inr (t, i) => if i = 0 then .inl (S.argument t) else .inr (.inl (S.operator t))
  product
    | .inl g => .inl (S.product g)
    | .inr w => .inr (.inr w)

abbrev Nonunit := {x : Λ // x ≠ S.one}

def scalar (x : S.Nonunit) : Λ ⊕ J ⊕ T × Fin 3 := .inl x.val

variable {S}

theorem IsAdmissible.factors (hs : S.IsAdmissible) :
    ∀ g, S.system.factor₁ g ≠ S.system.one ∧ S.system.factor₂ g ≠ S.system.one := by
  rintro (g | ⟨t, i⟩)
  · simpa [system] using hs.1 g
  · have H : S.argument t ≠ S.one := hs.2.1 t 0
    by_cases h : i = 0 <;> simp [system, h, H, hs.2.1]

theorem isSolution_of_homogeneous {σ : K ≃+* K} {w c}
    (h : S.system.SatisfiesHomogeneousEquations σ w c) (hw : ∀ x, w (S.scalar x) = 0) :
    S.IsSolution (fun j => σ ^ w (.inr (.inl j))) (c ∘ Sum.inl) := by
  have hz (x : Λ) : w (.inl x) = 0 := by
    by_cases hx : x = S.one
    · exact hx.symm ▸ h.weight_one
    · exact hw ⟨x, hx⟩
  refine ⟨h.one, fun g => h.sum (.inl g) (hz _) (hz _) (hz _), fun g => ?_, fun t => ?_⟩
  · have H := h.product (.inl g)
    simpa [system, hz] using H
  · have H (i : Fin 3) : w (.inr (.inr (t, i))) = w (.inr (.inl (S.operator t))) := by
      have he := h.weight_product (.inr (t, i))
      by_cases hi : i = 0 <;> simpa [system, hi, hz] using he
    have hs := h.homogeneous_sum (.inr t) ((H 1).trans (H 0).symm) ((H 2).trans (H 0).symm)
    change c (.inr (.inr (t, 0))) = c (.inr (.inr (t, 1))) + c (.inr (.inr (t, 2))) at hs
    have he (i : Fin 3) := h.product (.inr (t, i))
    rw [show c (.inr (.inr (t, 0))) = _ from he 0,
      show c (.inr (.inr (t, 1))) = _ from he 1, show c (.inr (.inr (t, 2))) = _ from he 2] at hs
    simp [system, operand, hz] at hs
    apply mul_right_cancel₀ (h.ne_zero (.inr (.inl (S.operator t))))
    rw [add_mul, mul_comm _ (c (.inr (.inl (S.operator t))))]
    exact hs

end SplitSystem

end B0181
