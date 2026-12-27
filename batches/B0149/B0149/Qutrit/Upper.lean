module

public import B0076.Elementary
public import B0149.Controlled.Protocol
public import B0149.Qutrit.Weyl

@[expose] public section

namespace B0149

open Matrix Finset B0059.Statements Statements
open scoped Kronecker ENNReal

theorem cost_mono {ι κ : Type} {S T : B0076.Statements.Map ι κ → Prop} (h : ∀ G, S G → T G)
    (N : B0076.Statements.Map ι κ) :
    B0076.Statements.cost T N ≤ B0076.Statements.cost S N := by
  unfold B0076.Statements.cost
  refine le_iInf fun m => le_iInf fun c => le_iInf fun G => le_iInf fun hG => ?_
  exact iInf_le_of_le m (iInf_le_of_le c (iInf_le_of_le G
    (iInf_le_of_le ⟨fun t => h _ (hG.1 t), hG.2⟩ le_rfl)))

theorem hasSum_of_eq_zero_of_two_le {M : Type} [AddCommMonoid M] [TopologicalSpace M]
    (f : ℕ → M) (hf : ∀ i, 2 ≤ i → f i = 0) : HasSum f (f 0 + f 1) := by
  have h : HasSum f (∑ i ∈ range 2, f i) := hasSum_sum_of_ne_finset_zero fun i hi =>
    hf i (by simp only [mem_range, not_lt] at hi; exact hi)
  simpa [Finset.sum_range_succ] using h

theorem hasSum_prod_of_eq_zero_of_two_le {M : Type} [AddCommMonoid M] [TopologicalSpace M]
    (f : ℕ × ℕ → M) (hf : ∀ i j, 2 ≤ i ∨ 2 ≤ j → f (i, j) = 0) :
    HasSum f (f (0, 0) + f (0, 1) + (f (1, 0) + f (1, 1))) := by
  have h : HasSum f (∑ p ∈ range 2 ×ˢ range 2, f p) := hasSum_sum_of_ne_finset_zero
    fun p hp => by
    obtain ⟨i, j⟩ := p
    refine hf i j ?_
    simp only [mem_product, mem_range, not_and_or, not_lt] at hp
    exact hp
  simpa [Finset.sum_product, Finset.sum_range_succ] using h

theorem exists_seq_append {M : Type} [Zero M] {r s : ℕ} (P : Fin r → M) (Q : Fin s → M) :
    ∃ K : ℕ → Fin (r + s) → M,
      K 0 = Fin.append P 0 ∧ K 1 = Fin.append 0 Q ∧ ∀ i, 2 ≤ i → K i = 0 :=
  ⟨fun i => if i = 0 then Fin.append P 0 else if i = 1 then Fin.append 0 Q else 0, by simp,
    by simp, fun i hi => by
      simp only [ite_eq_right_of_eq_false _ _ (eq_false (show i ≠ 0 by omega)),
        ite_eq_right_of_eq_false _ _ (eq_false (show i ≠ 1 by omega))]⟩

theorem isLOStar_of_isSignedLO {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] {G : Op (A × B)} (hG : B0076.Statements.IsSignedLO G) : IsLOStar G := by
  obtain ⟨r₁, r₂, s₁, s₂, P, Q, R, S, hPQ, hRS, hG⟩ := hG
  obtain ⟨K, hK0, hK1, hK2⟩ := exists_seq_append P Q
  obtain ⟨L, hL0, hL1, hL2⟩ := exists_seq_append R S
  refine ⟨r₁ + r₂, s₁ + s₂, K, L,
    fun i j => if i < 2 ∧ j < 2 then (if i = j then 1 else -1) else 0, ?_, ?_, ?_, fun X => ?_⟩
  · have h := hasSum_of_eq_zero_of_two_le (fun i => ∑ l, (K i l)ᴴ * K i l) fun i hi => by
      simp [hK2 i hi]
    convert h using 1
    simpa [hK0, hK1, Fin.sum_univ_add] using hPQ.symm
  · have h := hasSum_of_eq_zero_of_two_le (fun j => ∑ m, (L j m)ᴴ * L j m) fun j hj => by
      simp [hL2 j hj]
    convert h using 1
    simpa [hL0, hL1, Fin.sum_univ_add] using hRS.symm
  · intro i j
    show |(if i < 2 ∧ j < 2 then (if i = j then (1 : ℝ) else -1) else 0)| ≤ 1
    split_ifs <;> simp
  · have h := hasSum_prod_of_eq_zero_of_two_le (fun p : ℕ × ℕ =>
      (((if p.1 < 2 ∧ p.2 < 2 then (if p.1 = p.2 then 1 else -1) else 0 : ℝ)) : ℂ) •
        ∑ l, ∑ m, (K p.1 l ⊗ₖ L p.2 m) * X * (K p.1 l ⊗ₖ L p.2 m)ᴴ) fun i j hij => by
      simp only [ite_eq_right_of_eq_false _ _ (eq_false (show ¬(i < 2 ∧ j < 2) by omega)),
        Complex.ofReal_zero, zero_smul]
    convert h using 1
    rw [hG X]
    simp [hK0, hK1, hL0, hL1, Fin.sum_univ_add]
    abel

theorem qutrit_upper_loStar :
    B0076.Statements.cost IsLOStar
      (fun X => controlledUnitary qutritTargets * X * (controlledUnitary qutritTargets)ᴴ) ≤ 45 := by
  obtain ⟨m, c, Λ, hΛ, hdec, hsum⟩ := controlled_upper qutritTargets qutritTargets_unitary
  have hsep : B0076.Statements.cost B0076.Statements.IsSEPStar
      (fun X => controlledUnitary qutritTargets * X * (controlledUnitary qutritTargets)ᴴ) ≤
        ENNReal.ofReal 5 := by
    refine B0076.cost_le_of_hasDecomposition ⟨m, c, Λ, fun t => B0059.IsLOCCChannel.isSEPStar
      (hΛ t), hdec, ?_⟩
    rw [hsum, Fintype.card_fin]
    norm_num
  have h1 := B0076.product_cost_elementary (Fin 3) (Fin 3) (Fin 3) (Fin 3)
    (fun X => controlledUnitary qutritTargets * X * (controlledUnitary qutritTargets)ᴴ)
  have h2 := cost_mono (S := B0076.Statements.IsSignedLO) (T := IsLOStar)
    (fun G hG => isLOStar_of_isSignedLO hG)
    (fun X => controlledUnitary qutritTargets * X * (controlledUnitary qutritTargets)ᴴ)
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h1
  calc B0076.Statements.cost IsLOStar
        (fun X => controlledUnitary qutritTargets * X * (controlledUnitary qutritTargets)ᴴ)
      ≤ B0076.Statements.cost B0076.Statements.IsSignedLO
        (fun X => controlledUnitary qutritTargets * X * (controlledUnitary qutritTargets)ᴴ) := h2
    _ ≤ 3 * 3 * B0076.Statements.cost B0076.Statements.IsSEPStar
        (fun X => controlledUnitary qutritTargets * X * (controlledUnitary qutritTargets)ᴴ) := h1
    _ ≤ 3 * 3 * ENNReal.ofReal 5 := by gcongr
    _ = 45 := by
        rw [ENNReal.ofReal_ofNat]
        norm_num

end B0149
