module

public import B0076.ProductBound
public import B0059.ZeroSwap.Lower
public import B0059.ZeroSwap.Protocol

@[expose] public section

namespace B0076

open Matrix Statements Finset
open scoped Kronecker ComplexOrder ENNReal
open B0059
open B0059.Statements (Op IsLOStar IsLOCCChannel)

theorem cost_mono {ι κ : Type} {S T : Map ι κ → Prop} (h : ∀ G, S G → T G) (N : Map ι κ) :
    cost T N ≤ cost S N := by
  unfold cost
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
    [DecidableEq B] {G : Op (A × B)} (hG : IsSignedLO G) : IsLOStar G := by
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

theorem cost_swapWithBasisZeroChannel_le (d : ℕ) [NeZero d] :
    cost IsLOCCChannel (swapWithBasisZeroChannel d) ≤ ENNReal.ofReal (8 * (d : ℝ) - 1) := by
  obtain ⟨m, c, Λ, hΛ, hdec, hsum⟩ := zeroSwap_upper (d := d) 1
  refine (cost_le_of_hasDecomposition ⟨m, c, Λ, hΛ, hdec, le_of_eq hsum⟩).trans (le_of_eq ?_)
  congr 1
  ring

theorem sq_le_cost_swapWithBasisZeroChannel (d : ℕ) :
    (d : ℝ≥0∞) ^ 2 ≤ cost IsLOStar (swapWithBasisZeroChannel d) := by
  unfold cost
  refine le_iInf fun m => le_iInf fun c => le_iInf fun G => le_iInf fun h => ?_
  have h1 := zeroSwap_lower d 1 m c G h.1 h.2
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by simpa using h1)

theorem local_cost_le {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B]
    [DecidableEq B] [Nonempty B] (N : Op (A × B)) :
    cost IsLOStar N ≤ 16 * ((Fintype.card A : ℝ≥0∞) + Fintype.card B) *
      cost IsLOCCChannel N :=
  calc cost IsLOStar N ≤ cost IsSignedLO N :=
        cost_mono (fun _ hG => isLOStar_of_isSignedLO hG) N
    _ ≤ 16 * ((Fintype.card A : ℝ≥0∞) + Fintype.card B) * cost IsSEPStar N :=
        product_cost_bound A B A B N
    _ ≤ 16 * ((Fintype.card A : ℝ≥0∞) + Fintype.card B) * cost IsLOCCChannel N := by
        gcongr
        exact cost_mono (fun _ hG => IsLOCCChannel.isSEPStar hG) N

theorem local_cost_ratio : Statements.LocalCostRatio := by
  refine ⟨fun A B _ _ _ _ _ _ N => local_cost_le N, fun d hd => ?_⟩
  have : NeZero d := ⟨by omega⟩
  exact ⟨cost_swapWithBasisZeroChannel_le d, sq_le_cost_swapWithBasisZeroChannel d⟩

end B0076
