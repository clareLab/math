module

public import B0178.Configuration.PrimeBound
public import B0178.Configuration.Trinomial

@[expose] public section

namespace B0178

variable {N l : ℕ}

theorem card_prismParam_le (N : ℕ) : Fintype.card (PrismParam N) ≤ prismSize N + 2 := by
  unfold PrismParam
  rw [Fintype.card_sum, Fintype.card_fin]
  exact Nat.add_le_add_right ((Fintype.card_le_of_injective Subtype.val
    Subtype.val_injective).trans_eq (Fintype.card_fin _)) _

namespace PrismPoint

def index : PrismPoint N l → Fin 5 ⊕ Fin (prismSize N) ⊕ (Fin 2 × Fin (prismSize N)) ⊕
    Fin 2 ⊕ (PrismParam N × Fin ((chainKinds l).length - 1)) ⊕
    (PrismParam N × Fin (chainKinds l).length × Fin 5)
  | P => .inl 0
  | A => .inl 1
  | B => .inl 2
  | Z0 => .inl 3
  | X1 => .inl 4
  | rung i => .inr (.inl i.val)
  | edge c i => .inr (.inr (.inl (c, i)))
  | base c => .inr (.inr (.inr (.inl c)))
  | power q k => .inr (.inr (.inr (.inr (.inl (q, k)))))
  | gate q k g => .inr (.inr (.inr (.inr (.inr (q, k, g)))))

theorem index_injective : Function.Injective (@index N l) := by
  intro x y
  cases x <;> cases y <;> simp [index, Subtype.ext_iff]

end PrismPoint

theorem card_prismPoint_le (N l : ℕ) :
    Fintype.card (PrismPoint N l) ≤ (6 * prismSize N + 12) * ((chainKinds l).length + 1) := by
  have h := Fintype.card_le_of_injective _ (@PrismPoint.index_injective N l)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
  have h₁ := Nat.mul_le_mul (card_prismParam_le N) (Nat.sub_le (chainKinds l).length 1)
  have h₂ := Nat.mul_le_mul_right ((chainKinds l).length * 5) (card_prismParam_le N)
  simp only [PrismParam, Fintype.card_sum, Fintype.card_fin] at h₁ h₂
  nlinarith only [h, h₁, h₂, Nat.zero_le (prismSize N)]

theorem exists_prime_prismPoint_bound (N b : ℕ) :
    ∃ l : ℕ, l.Prime ∧ b < l ∧
      Fintype.card (PrismPoint N l) ^ 3 * ((l - 1).sqrt + 1) < l - 1 := by
  obtain ⟨l, hl, hb, h⟩ := exists_prime_chain_bound (6 * prismSize N + 12) b (by omega)
  exact ⟨l, hl, hb, lt_of_le_of_lt (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (card_prismPoint_le N l) _)) h⟩

end B0178
