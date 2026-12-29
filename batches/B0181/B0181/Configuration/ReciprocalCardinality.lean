module

public import B0181.Configuration.GateBases
public import B0181.Configuration.Reciprocal

@[expose] public section

noncomputable section

open B0178

namespace B0181

def GatePoint.equivSum (Λ A M : Type) :
    GatePoint Λ A M ≃ Option (Option (Λ ⊕ (A × Fin 4) ⊕ (M × Fin 5))) :=
  Equiv.ofBijective GatePoint.toSum ⟨GatePoint.toSum_injective, by
    rintro (_ | (_ | (r | ⟨g, i⟩ | ⟨g, i⟩)))
    · exact ⟨.zero, rfl⟩
    · exact ⟨.infinity, rfl⟩
    · exact ⟨.name r, rfl⟩
    · exact ⟨.addition g i, rfl⟩
    · exact ⟨.multiplication g i, rfl⟩⟩

def ReciprocalOrdinary.equivSum (n : ℕ) :
    ReciprocalOrdinary n ≃ Fin (n + 1) ⊕ Fin (n + 1) ⊕ Fin n ⊕ Fin n ⊕ Fin n where
  toFun
    | ⟨.one, h⟩ => (h rfl).elim
    | ⟨.parameter i, _⟩ => .inl i
    | ⟨.shifted i, _⟩ => .inr (.inl i)
    | ⟨.star i, _⟩ => .inr (.inr (.inl i))
    | ⟨.initial i, _⟩ => .inr (.inr (.inr (.inl i)))
    | ⟨.terminal i, _⟩ => .inr (.inr (.inr (.inr i)))
  invFun
    | .inl i => ⟨.parameter i, by simp⟩
    | .inr (.inl i) => ⟨.shifted i, by simp⟩
    | .inr (.inr (.inl i)) => ⟨.star i, by simp⟩
    | .inr (.inr (.inr (.inl i))) => ⟨.initial i, by simp⟩
    | .inr (.inr (.inr (.inr i))) => ⟨.terminal i, by simp⟩
  left_inv := by
    rintro ⟨r, hr⟩
    cases r <;> first | rfl | exact (hr rfl).elim
  right_inv := by rintro (i | i | i | i | i) <;> rfl

def ReciprocalGate.equivSum (n : ℕ) :
    ReciprocalGate n ≃ Option (Fin n ⊕ Fin n ⊕ Fin n ⊕ Fin n) where
  toFun
    | .star₁ i => some (.inl i)
    | .star₂ i => some (.inr (.inl i))
    | .initial i => some (.inr (.inr (.inl i)))
    | .terminal i => some (.inr (.inr (.inr i)))
    | .final => none
  invFun
    | some (.inl i) => .star₁ i
    | some (.inr (.inl i)) => .star₂ i
    | some (.inr (.inr (.inl i))) => .initial i
    | some (.inr (.inr (.inr i))) => .terminal i
    | none => .final
  left_inv := by intro g; cases g <;> rfl
  right_inv := by rintro (_ | (i | i | i | i)) <;> rfl

theorem card_reciprocalPoint (n : ℕ) : Nat.card (ReciprocalPoint n) = 116 * n + 47 := by
  have ho : Fintype.card (ReciprocalOrdinary n) + 1 = Fintype.card (ReciprocalName n) := by
    have h := Fintype.card_subtype_compl (fun r : ReciprocalName n => r = .one)
    have h1 : Fintype.card {r : ReciprocalName n // r = .one} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨.one, rfl⟩, fun r => Subtype.ext r.2⟩
    rw [h1] at h
    have : 0 < Fintype.card (ReciprocalName n) := Fintype.card_pos_iff.mpr ⟨.one⟩
    change Fintype.card (ReciprocalOrdinary n) = _ at h
    omega
  unfold ReciprocalPoint
  rw [Nat.card_congr (GatePoint.equivSum _ _ _), Nat.card_eq_fintype_card]
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    ← ho, Fintype.card_congr (ReciprocalGate.equivSum n),
    Fintype.card_congr (ReciprocalOrdinary.equivSum n)]
  omega

def reciprocalEquiv (n : ℕ) : ReciprocalPoint n ≃ Fin (116 * n + 47) :=
  (Finite.equivFin _).trans (finCongr (card_reciprocalPoint n))

end B0181
