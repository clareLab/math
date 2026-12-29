module

public import B0181.Flock.ConstantValuation
public import B0181.Skew.MonomialSolutions

@[expose] public section

open B0178

namespace B0181

inductive PowerIndex (h : ℕ) where
  | parameter
  | multiple
  | left (i : Fin (h + 1))
  | right (i : Fin (h + 1))
  | result
  deriving Fintype, DecidableEq

inductive PowerRelation (h : ℕ) where
  | multiple
  | left (i : Fin h)
  | right (i : Fin h)
  | first
  | second
  deriving Fintype, DecidableEq

namespace GateSystem

variable {Λ A M R K : Type} [Field K] (S : GateSystem Λ A M) (r : R → Λ) (h : ℕ)

def powerSystem : GateSystem (Λ ⊕ R × PowerIndex h) A (M ⊕ R × PowerRelation h) where
  one := .inl S.one
  summand₁ g := .inl (S.summand₁ g)
  summand₂ g := .inl (S.summand₂ g)
  sum g := .inl (S.sum g)
  factor₁
    | .inl g => .inl (S.factor₁ g)
    | .inr (s, .multiple) => .inr (s, .parameter)
    | .inr (s, .left i) => .inr (s, .left i.castSucc)
    | .inr (s, .right i) => .inr (s, .right i.castSucc)
    | .inr (s, .first) => .inr (s, .left (Fin.last h))
    | .inr (s, .second) => .inr (s, .right (Fin.last h))
  factor₂
    | .inl g => .inl (S.factor₂ g)
    | .inr (s, .multiple) => .inl (r s)
    | .inr (s, .left _) => .inr (s, .multiple)
    | .inr (s, .right _) => .inr (s, .parameter)
    | .inr (s, .first) => .inr (s, .right 0)
    | .inr (s, .second) => .inr (s, .left 0)
  product
    | .inl g => .inl (S.product g)
    | .inr (s, .multiple) => .inr (s, .multiple)
    | .inr (s, .left i) => .inr (s, .left i.succ)
    | .inr (s, .right i) => .inr (s, .right i.succ)
    | .inr (s, .first) => .inr (s, .result)
    | .inr (s, .second) => .inr (s, .result)

variable {S r h}

theorem isAdmissible_powerSystem (hS : S.IsAdmissible) (hr : ∀ s, r s ≠ S.one) :
    (S.powerSystem r h).IsAdmissible := by
  constructor
  · intro g
    simpa [powerSystem] using hS.1 g
  · rintro (g | ⟨s, i⟩)
    · simpa [powerSystem] using hS.2 g
    · cases i <;> simp [powerSystem, hr s, Fin.ext_iff]

theorem SatisfiesHomogeneousEquations.of_powerSystem {σ : K ≃+* K}
    {w : Λ ⊕ R × PowerIndex h → ℤ} {c : Λ ⊕ R × PowerIndex h → K} (hh : 0 < h)
    (H : (S.powerSystem r h).SatisfiesHomogeneousEquations σ w c) :
    S.SatisfiesHomogeneousEquations σ (w ∘ Sum.inl) (c ∘ Sum.inl) ∧ ∀ s, w (.inl (r s)) = 0 := by
  refine ⟨⟨⟨fun s => H.ne_zero (.inl s), H.one, H.weight_one,
    fun g => H.weight_product (.inl g), fun g => H.product (.inl g), H.sum⟩,
    H.homogeneous_sum⟩, fun s => ?_⟩
  let v (i : PowerIndex h) := w (.inr (s, i))
  have hl (i : Fin (h + 1)) : v (.left i) = v (.left 0) + i.val * v .multiple := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have he : v (.left i.succ) = v (.left i.castSucc) + v .multiple :=
        H.weight_product (.inr (s, .left i))
      rw [he, ih, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        add_assoc]
  have hr (i : Fin (h + 1)) : v (.right i) = v (.right 0) + i.val * v .parameter := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have he : v (.right i.succ) = v (.right i.castSucc) + v .parameter :=
        H.weight_product (.inr (s, .right i))
      rw [he, ih, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        add_assoc]
  have he : v (.left (Fin.last h)) + v (.right 0) =
      v (.right (Fin.last h)) + v (.left 0) :=
    (H.weight_product (.inr (s, .first))).symm.trans (H.weight_product (.inr (s, .second)))
  have ht : v .multiple = v .parameter + w (.inl (r s)) := H.weight_product (.inr (s, .multiple))
  rw [hl, hr (Fin.last h), Fin.val_last, ht, mul_add] at he
  have hg : (h : ℤ) * w (.inl (r s)) = 0 := by linear_combination he
  exact (mul_eq_zero.mp hg).resolve_left (by omega)

end GateSystem

end B0181
