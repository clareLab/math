module

public import B0106.Size.Basic

@[expose] public section

namespace B0106

open B0040 B0064

variable {r p : ℕ} (L : LinList r) (S : LinSys p)

def Aux.equivSum : Aux L ≃ (Fin L.cons.length × Fin 3) ⊕ L.V ⊕ Unit where
  toFun
    | .occ i k => .inl (i, k)
    | .var v => .inr (.inl v)
    | .root => .inr (.inr ())
  invFun
    | .inl (i, k) => .occ i k
    | .inr (.inl v) => .var v
    | .inr (.inr ()) => .root
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨i, k⟩ | v | ⟨⟩ <;> rfl

def LiftVar.equivSum : LiftVar L S ≃
    L.V ⊕ (Fin L.cons.length × Fin 3) ⊕ Aux L ⊕ (Aux L × S.V) ⊕ (Aux L × S.V) where
  toFun
    | .var v => .inl v
    | .occ i k => .inr (.inl (i, k))
    | .aux d => .inr (.inr (.inl d))
    | .copy d v => .inr (.inr (.inr (.inl (d, v))))
    | .link d v => .inr (.inr (.inr (.inr (d, v))))
  invFun
    | .inl v => .var v
    | .inr (.inl (i, k)) => .occ i k
    | .inr (.inr (.inl d)) => .aux d
    | .inr (.inr (.inr (.inl (d, v)))) => .copy d v
    | .inr (.inr (.inr (.inr (d, v)))) => .link d v
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with v | ⟨i, k⟩ | d | ⟨d, v⟩ | ⟨d, v⟩ <;> rfl

def LiftRow.equivSum : LiftRow L S ≃
    Fin L.cons.length ⊕ (Fin L.cons.length × Fin 3) ⊕ L.V ⊕ Unit ⊕ (Aux L × S.V) ⊕ Aux L ⊕
      (Aux L × S.V) ⊕ (Aux L × S.R) where
  toFun
    | .cons i => .inl i
    | .occ i k => .inr (.inl (i, k))
    | .var v => .inr (.inr (.inl v))
    | .root => .inr (.inr (.inr (.inl ())))
    | .copyPow d v => .inr (.inr (.inr (.inr (.inl (d, v)))))
    | .auxPow d => .inr (.inr (.inr (.inr (.inr (.inl d)))))
    | .link d v => .inr (.inr (.inr (.inr (.inr (.inr (.inl (d, v)))))))
    | .copyRow d ρ => .inr (.inr (.inr (.inr (.inr (.inr (.inr (d, ρ)))))))
  invFun
    | .inl i => .cons i
    | .inr (.inl (i, k)) => .occ i k
    | .inr (.inr (.inl v)) => .var v
    | .inr (.inr (.inr (.inl ()))) => .root
    | .inr (.inr (.inr (.inr (.inl (d, v))))) => .copyPow d v
    | .inr (.inr (.inr (.inr (.inr (.inl d))))) => .auxPow d
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl (d, v))))))) => .link d v
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (d, ρ))))))) => .copyRow d ρ
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with i | ⟨i, k⟩ | v | ⟨⟩ | ⟨d, v⟩ | d | ⟨d, v⟩ | ⟨d, ρ⟩ <;> rfl

theorem card_aux : Fintype.card (Aux L) = Fintype.card L.V + 3 * L.cons.length + 1 := by
  rw [Fintype.card_congr (Aux.equivSum L)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  ring

theorem card_liftVar : Fintype.card (LiftVar L S) + 1 =
    (2 + 2 * Fintype.card S.V) * (Fintype.card L.V + 3 * L.cons.length + 1) := by
  rw [Fintype.card_congr (LiftVar.equivSum L S)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_aux]
  ring

theorem card_liftRow : Fintype.card (LiftRow L S) =
    (2 + 2 * Fintype.card S.V + Fintype.card S.R) *
      (Fintype.card L.V + 3 * L.cons.length + 1) + L.cons.length := by
  rw [Fintype.card_congr (LiftRow.equivSum L S)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, card_aux]
  ring

theorem card_liftSystem_V_add_one (m : ℕ) : Fintype.card (liftSystem m L S).V + 1 =
    (2 + 2 * Fintype.card S.V) * (Fintype.card L.V + 3 * L.cons.length + 1) :=
  card_liftVar L S

theorem card_liftSystem_V (m : ℕ) : Fintype.card (liftSystem m L S).V =
    (2 + 2 * Fintype.card S.V) * (Fintype.card L.V + 3 * L.cons.length + 1) - 1 := by
  have h := card_liftSystem_V_add_one L S m
  omega

theorem card_liftSystem_R (m : ℕ) : Fintype.card (liftSystem m L S).R =
    (2 + 2 * Fintype.card S.V + Fintype.card S.R) *
      (Fintype.card L.V + 3 * L.cons.length + 1) + L.cons.length :=
  card_liftRow L S

theorem length_consPositions_le {V : Type} (c : LinCons V r) : (consPositions c).length ≤ 3 := by
  cases c <;> simp [consPositions]

theorem liftSystem_row_length (m k : ℕ) (hk : ∀ ρ, (S.row ρ).length ≤ k) (ρ : LiftRow L S) :
    ((liftSystem m L S).row ρ).length ≤ max 3 (k + 1) := by
  show (normRow (liftRow m ρ)).length ≤ _
  refine (length_normRow_le _).trans ?_
  cases ρ with
  | cons i =>
    refine le_max_of_le_left ?_
    simp only [liftRow, List.length_map]
    exact length_consPositions_le _
  | occ i j => exact le_max_of_le_left (by simp [liftRow])
  | var v => exact le_max_of_le_left (by simp [liftRow])
  | root => exact le_max_of_le_left (by simp [liftRow])
  | copyPow d v => exact le_max_of_le_left (by simp [liftRow])
  | auxPow d => exact le_max_of_le_left (by simp [liftRow])
  | link d v => exact le_max_of_le_left (by simp [liftRow])
  | copyRow d ρ =>
    refine le_max_of_le_right ?_
    have h1 := hk ρ
    simp only [liftRow, List.length_append, List.length_map]
    split <;> simp only [List.length_nil, List.length_cons] <;> omega

end B0106
