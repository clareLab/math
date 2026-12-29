module

public import B0181.Primes.Diagonal

@[expose] public section

open B0178

namespace B0181

variable {p : ℕ} [Fact p.Prime] {a b : ℤ}

theorem diagonalRows_iff {K : Type} [Field K] [CharP K p] (σ : Fin 2 → K ≃+* K)
    (x : Fin 2 → K) (u v : (ZMod p)ˣ) (hu : (u : ZMod p) = (a : ZMod p))
    (hv : (v : ZMod p) = (b : ZMod p)) :
    (∀ j i, σ j (x i) = ((↑(diagonalRows u v j i) : ZMod p).val : K) * x i) ↔
      σ 0 (x 0) = (a : K) * x 0 ∧ σ 0 (x 1) = x 1 ∧ σ 1 (x 0) = x 0 ∧
        σ 1 (x 1) = (b : K) * x 1 := by
  let := ZMod.algebra K p
  simp only [← algebraMap_zmod_val]
  simp [Fin.forall_fin_two, diagonalRows, hu, hv, and_assoc]

omit [Fact p.Prime] in
theorem mem_coprimeOrderSystem_iff :
    p ∈ (coprimeOrderSystem a b).spectrum ↔
      p.Prime ∧ ¬ (p : ℤ) ∣ a ∧ ¬ (p : ℤ) ∣ b ∧
        ∃ (K : Type) (_ : Field K) (_ : Finite K) (_ : CharP K p)
          (σ : Fin 2 → K ≃+* K) (x : Fin 2 → K), (∀ i, x i ≠ 0) ∧
            σ 0 (x 0) = (a : K) * x 0 ∧ σ 0 (x 1) = x 1 ∧ σ 1 (x 0) = x 0 ∧
              σ 1 (x 1) = (b : K) * x 1 := by
  unfold coprimeOrderSystem
  simp only [DifferenceSystem.spectrum, Set.mem_ofPred_eq, Fin.forall_fin_two,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
    DifferencePolynomial.eval, ← sub_eq_add_neg, sub_eq_zero]
  constructor
  · rintro ⟨hp, K, _, _, _, σ, x, h, ha, hb, hx⟩
    exact ⟨hp, mt (CharP.intCast_eq_zero_iff K p a).mpr ha,
      mt (CharP.intCast_eq_zero_iff K p b).mpr hb, K, inferInstance, inferInstance,
      inferInstance, σ, x, hx, h⟩
  · rintro ⟨hp, ha, hb, K, _, _, _, σ, x, hx, h⟩
    refine ⟨hp, K, inferInstance, inferInstance, inferInstance, σ, x, ?_⟩
    exact ⟨h, mt (CharP.intCast_eq_zero_iff K p a).mp ha,
      mt (CharP.intCast_eq_zero_iff K p b).mp hb, hx⟩

theorem coprimeOrderSpectrum :
  ∀ a b : ℤ, (coprimeOrderSystem a b).spectrum =
    {p : ℕ | p.Prime ∧ ¬ (p : ℤ) ∣ a ∧ ¬ (p : ℤ) ∣ b ∧
      (orderOf (a : ZMod p)).Coprime (orderOf (b : ZMod p))} := by
  intro a b
  ext p
  rw [mem_coprimeOrderSystem_iff, Set.mem_ofPred_eq]
  refine and_congr_right fun hp => and_congr_right fun ha => and_congr_right fun hb => ?_
  have : Fact p.Prime := ⟨hp⟩
  let u := Units.mk0 (a : ZMod p) (mt (CharP.intCast_eq_zero_iff (ZMod p) p a).mp ha)
  let v := Units.mk0 (b : ZMod p) (mt (CharP.intCast_eq_zero_iff (ZMod p) p b).mp hb)
  have hu : (u : ZMod p) = (a : ZMod p) := rfl
  have hv : (v : ZMod p) = (b : ZMod p) := rfl
  rw [← hu, ← hv, orderOf_units, orderOf_units, ← isCyclic_diagonalRows_iff,
    ← multipliers_iff_isCyclic]
  constructor
  · rintro ⟨K, _, _, _, σ, x, hx, h⟩
    exact ⟨K, inferInstance, inferInstance, inferInstance, σ, x, hx,
      (diagonalRows_iff σ x u v hu hv).mpr h⟩
  · rintro ⟨K, _, _, _, σ, x, hx, h⟩
    exact ⟨K, inferInstance, inferInstance, inferInstance, σ, x, hx,
      (diagonalRows_iff σ x u v hu hv).mp h⟩

end B0181
