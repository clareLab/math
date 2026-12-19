module

public import B0027.Parts
public import B0027.Main

@[expose] public section

namespace B0027
open B0023.Statements B0027.Statements

def splitB (m : ℕ) :
    (Σ i, Fin (sizeB m i)) × Bool ≃ (Fin 1 × (Fin m × Bool)) ⊕ (Fin (m - 1) × (Fin 2 × Bool)) where
  toFun
    | (⟨.inl a, x⟩, y) => .inl (a, x, y)
    | (⟨.inr b, x⟩, y) => .inr (b, x, y)
  invFun
    | .inl (a, x, y) => (⟨.inl a, x⟩, y)
    | .inr (b, x, y) => (⟨.inr b, x⟩, y)
  left_inv := by rintro ⟨⟨a | b, x⟩, y⟩ <;> rfl
  right_inv := by rintro (⟨a, x, y⟩ | ⟨b, x, y⟩) <;> rfl

def pairsB (m : ℕ) : (∀ i, Fin (sizeB m i)) ≃ (Fin 1 → Fin m) × (Fin (m - 1) → Fin 2) where
  toFun h := (fun a => h (.inl a), fun b => h (.inr b))
  invFun p
    | .inl a => p.1 a
    | .inr b => p.2 b
  left_inv h := funext fun i => by cases i <;> rfl
  right_inv _ := rfl

theorem small_B (m : ℕ) (pos : 0 < m) :
    Nonempty (StrongCompression Unit (fitsOf (evalB m)) m) := by
  obtain ⟨C₁⟩ := strong_compression_upper m 1 (m / 2) pos (by omega)
  obtain ⟨C₂⟩ := strong_compression_upper 2 (m - 1) (m / 2) (by omega) (by omega)
  obtain ⟨F₁⟩ := flat_strong C₁
  obtain ⟨F₂⟩ := flat_strong C₂
  obtain ⟨T⟩ := sum_strong F₁ F₂
  obtain ⟨R⟩ := reindex_strong (test' := fitsOf (evalB m)) (splitB m) (pairsB m)
    (by rintro ⟨⟨a | b, x⟩, y⟩ h <;> exact Iff.rfl) T
  exact relax_strong R (by omega)

end B0027
