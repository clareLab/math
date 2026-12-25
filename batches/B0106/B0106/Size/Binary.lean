module

public import B0106.Size.Basic

@[expose] public section

namespace B0106

open B0040 B0064 Statements

variable {P : FinPres} {w : Word P.n}

def binaryGadgetSum : BinaryGadget P w → CInst P w ⊕ (Bool × Fin 2)
  | .chain ι => .inl ι
  | .endpt β k => .inr (β, k)

theorem card_binaryGadget : Fintype.card (BinaryGadget P w) ≤ Fintype.card (CInst P w) + 4 := by
  have h := Fintype.card_le_of_injective (binaryGadgetSum (P := P) (w := w)) (by
    intro a b h
    cases a <;> cases b <;> simp_all [binaryGadgetSum])
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at h
  omega

def binaryVarSum : BinaryVar P w → PrefVar P w ⊕ PrefVarPair P w ⊕ (Side × (P.Letter × Fin 4)) ⊕
    CInst P w ⊕ ((P.Letter × Fin 4) × (P.Letter × Fin 4)) ⊕ Fin 2 ⊕ Bool ⊕ Bool ⊕
      (BinaryGadget P w × Fin 8)
  | .pref x => .inl x
  | .lc xx => .inr (.inl xx)
  | .chain σ c => .inr (.inr (.inl (σ, c)))
  | .fx ι => .inr (.inr (.inr (.inl ι)))
  | .lr c c' => .inr (.inr (.inr (.inr (.inl (c, c')))))
  | .endv i => .inr (.inr (.inr (.inr (.inr (.inl i)))))
  | .mid β => .inr (.inr (.inr (.inr (.inr (.inr (.inl β))))))
  | .endpt β => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl β)))))))
  | .gadget g i => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (g, i))))))))

theorem binaryVarSum_injective : Function.Injective (binaryVarSum (P := P) (w := w)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [binaryVarSum]

def binaryRowSum : BinaryRow P w → PrefVarPair P w ⊕ P.RelIdx w ⊕ CInst P w ⊕
    ((P.Letter × Fin 4) × (P.Letter × Fin 4)) ⊕ (BinaryGadget P w × Fin 7) ⊕ Fin 1
  | .lc xx => .inl xx
  | .rel r => .inr (.inl r)
  | .fx ι => .inr (.inr (.inl ι))
  | .lr c c' => .inr (.inr (.inr (.inl (c, c'))))
  | .gadget g t => .inr (.inr (.inr (.inr (.inl (g, t)))))
  | .final => .inr (.inr (.inr (.inr (.inr 0))))

theorem binaryRowSum_injective : Function.Injective (binaryRowSum (P := P) (w := w)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [binaryRowSum]

theorem card_binaryVar_le :
    Fintype.card (BinaryVar P w) ≤ 2 ^ 10 * presentationSize P w ^ 2 := by
  have h := Fintype.card_le_of_injective (binaryVarSum (P := P) (w := w))
    binaryVarSum_injective
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    card_side] at h
  have hN : 1 ≤ presentationSize P w := by unfold presentationSize; omega
  have hn : P.n ≤ presentationSize P w := by unfold presentationSize; omega
  have hPr := card_pref_le P w
  have hL := card_prefVar (P := P) (w := w)
  have hLP := card_prefVarPair (P := P) (w := w)
  have hCI := card_cinst (P := P) (w := w)
  have hG := card_binaryGadget (P := P) (w := w)
  rw [show (2 : ℕ) ^ 10 = 1024 by norm_num]
  set N := presentationSize P w
  have hL' : Fintype.card (PrefVar P w) ≤ 24 * N := by omega
  have hc' : P.n * 2 * 4 ≤ 8 * N := by omega
  have p1 := Nat.mul_le_mul hL' hL'
  have p2 := Nat.mul_le_mul hc' hc'
  have hNN : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) N
  linarith

theorem card_binaryRow_le :
    Fintype.card (BinaryRow P w) ≤ 2 ^ 10 * presentationSize P w ^ 2 := by
  have h := Fintype.card_le_of_injective (binaryRowSum (P := P) (w := w))
    binaryRowSum_injective
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h
  have hN : 1 ≤ presentationSize P w := by unfold presentationSize; omega
  have hn : P.n ≤ presentationSize P w := by unfold presentationSize; omega
  have hPr := card_pref_le P w
  have hRel : Fintype.card (P.RelIdx w) ≤ Fintype.card (P.Pref w) := Fintype.card_subtype_le _
  have hL := card_prefVar (P := P) (w := w)
  have hLP := card_prefVarPair (P := P) (w := w)
  have hCI := card_cinst (P := P) (w := w)
  have hG := card_binaryGadget (P := P) (w := w)
  rw [show (2 : ℕ) ^ 10 = 1024 by norm_num]
  set N := presentationSize P w
  have hL' : Fintype.card (PrefVar P w) ≤ 24 * N := by omega
  have hc' : P.n * 2 * 4 ≤ 8 * N := by omega
  have p1 := Nat.mul_le_mul hL' hL'
  have p2 := Nat.mul_le_mul hc' hc'
  have hNN : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) N
  linarith

theorem binarySystem_row_length (ρ : BinaryRow P w) : ((binarySystem P w).row ρ).length ≤ 3 := by
  show (normRow ρ.row).length ≤ 3
  refine (length_normRow_le _).trans ?_
  cases ρ with
  | lc xx => simp [BinaryRow.row]
  | rel r => simp [BinaryRow.row]
  | fx ι => simp [BinaryRow.row]
  | lr c c' => simp [BinaryRow.row]
  | gadget g t =>
    simp only [BinaryRow.row, List.length_map]
    fin_cases t <;> simp [gadgetRow]
  | final => simp [BinaryRow.row]

end B0106
