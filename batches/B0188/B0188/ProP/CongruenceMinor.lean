module

public import B0188.ProP.CongruenceLimit

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MatrixRepresentation IsLocalRing Filter Topology Series

universe u v

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsDomain R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {a c : ℕ} (s : R) (hs : ∀ a ∈ maximalIdeal R, s ∣ a)
  (hm : s ∈ maximalIdeal R) (hn : s ≠ 0)
  (hr : HasIntegralApproximation G (ResidueField R))
  (ch : SeparatingChain G) (U : OpenNormalSubgroup G)

include hs hm hn hr ch in
theorem congruenceLimit_of_minor [Fintype (GroupQuotient U)] [DecidableEq (GroupQuotient U)]
    (h k : ℕ) (A : Mat (completedGroupAlgebra G R) a c)
    {α : Type v} [Fintype α] [DecidableEq α]
    (i : α → Fin a × GroupQuotient U) (j : α → Fin c × GroupQuotient U)
    (hc : k * Fintype.card (GroupQuotient U) < Fintype.card α)
    (hd : ¬ s ^ h ∣ ((evaluate (integralRepresentation R U) A).submatrix i j).det) :
    ∃ (l : ℕ) (d : ℝ), 0 < l ∧ k < d ∧ CongruenceLimit s A l d := by
  induction h generalizing a c k α with
  | zero => exact (hd (by rw [pow_zero]; exact one_dvd _)).elim
  | succ h ih =>
    by_cases hk : k < innerRank (A.map (mapCoefficients G (residue R)))
    · exact ⟨1, _, Nat.zero_lt_one, Nat.cast_lt.mpr hk, congruenceLimit_one s hs hm hr A⟩
    obtain ⟨r, D, P, Q, he, hA⟩ := lift_factorization (mapCoefficients G (residue R))
      (mapCoefficients_surjective hs hm ch) _ (mapCoefficients_kernel hs hn) A
    have hc' : r * Fintype.card (GroupQuotient U) < Fintype.card α :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hc
    let i' := borderEquiv a r _ ∘ Sum.map i (id : Fin r × GroupQuotient U → Fin r × GroupQuotient U)
    let j' := borderEquiv c r _ ∘ Sum.map j (id : Fin r × GroupQuotient U → Fin r × GroupQuotient U)
    let B := border (algebraMap R _ s) D P Q
    have hd' : ¬ s ^ h ∣ ((evaluate (integralRepresentation R U) B).submatrix i' j').det := by
      intro hx
      apply hd
      rw [pow_succ']
      exact (mul_dvd_mul_left s hx).trans (det_border (integralRepresentation R U)
        (integralRepresentation_scalar U s) D P Q hn hA i j hc')
    have hcard : (k + r) * Fintype.card (GroupQuotient U) <
        Fintype.card (α ⊕ Fin r × GroupQuotient U) := by
      rw [add_mul, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      exact Nat.add_lt_add_right hc _
    obtain ⟨l, d, hl, hlt, hlim⟩ := ih (k + r) B i' j' hcard hd'
    rw [Nat.cast_add] at hlt
    exact ⟨l + 1, _, Nat.succ_pos _, lt_sub_iff_add_lt.mpr hlt,
      congruenceLimit_of_border s hs hm hn hr A D P Q hA he hl hlim⟩

include hs hm hn hr ch in
theorem exists_congruenceLimit_gt [IsNoetherianRing R]
    (A : Mat (completedGroupAlgebra G R) a c) (k : ℕ) (hk : k < integralRank A U) :
    ∃ (l : ℕ) (d : ℝ), 0 < l ∧ k < d ∧ CongruenceLimit s A l d := by
  classical
  let _ := Fintype.ofFinite (GroupQuotient U)
  obtain ⟨α, _, _, i, j, hq, hd⟩ := exists_quotient_minor U A k hk
  let M := evaluate (integralRepresentation R U) A
  have hex : ∃ h : ℕ, ¬ s ^ h ∣ (M.submatrix i j).det := by
    by_contra! h
    apply hd
    rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal R)
      (maximalIdeal.isMaximal R).ne_top]
    refine (Submodule.mem_iInf _).mpr fun n => ?_
    obtain ⟨y, hy⟩ := h n
    change (M.submatrix i j).det ∈ maximalIdeal R ^ n
    rw [hy]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hm n)
  obtain ⟨h, hh⟩ := hex
  exact congruenceLimit_of_minor s hs hm hn hr ch U h k A i j hq hh

end B0188
