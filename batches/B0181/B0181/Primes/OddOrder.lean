module

public import B0181.Primes.CoprimeOrder

@[expose] public section

open B0178

namespace B0181

theorem not_dvd_neg_one_of_prime {p : ℕ} (hp : p.Prime) : ¬ (p : ℤ) ∣ -1 := by
  intro h
  apply hp.ne_one
  apply Nat.dvd_one.mp
  simpa using Int.natCast_dvd.mp h

theorem mem_oddOrderSystem_iff {p a : ℕ} :
    p ∈ (oddOrderSystem a).spectrum ↔
      p ≠ 2 ∧ p ∈ (coprimeOrderSystem a (-1)).spectrum := by
  rw [mem_coprimeOrderSystem_iff]
  unfold oddOrderSystem
  simp only [DifferenceSystem.spectrum, Set.mem_ofPred_eq, Fin.forall_fin_two,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
    DifferencePolynomial.eval, ← sub_eq_add_neg, sub_eq_zero, add_eq_zero_iff_eq_neg,
    Int.cast_neg, Int.cast_one, neg_one_mul]
  constructor
  · rintro ⟨hp, K, _, _, _, σ, x, h, h₂, ha, hx⟩
    have hp₂ : p ≠ 2 := by
      intro he
      apply h₂
      rw [CharP.intCast_eq_zero_iff K p, he]
      norm_num
    have hm := not_dvd_neg_one_of_prime hp
    exact ⟨hp₂, hp, mt (CharP.intCast_eq_zero_iff K p _).mpr ha, hm, K,
      inferInstance, inferInstance, inferInstance, σ, x, hx, h⟩
  · rintro ⟨hp₂, hp, ha, -, K, _, _, _, σ, x, hx, h⟩
    refine ⟨hp, K, inferInstance, inferInstance, inferInstance, σ, x, h, ?_,
      mt (CharP.intCast_eq_zero_iff K p _).mp ha, hx⟩
    intro he
    have hd := (CharP.intCast_eq_zero_iff K p 2).mp he
    exact hp₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (Int.natCast_dvd.mp (by simpa using hd)))

theorem oddOrderSpectrum :
  ∀ a : ℕ, (oddOrderSystem a).spectrum =
    {p | p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ a ∧ Odd (orderOf (a : ZMod p))} := by
  intro a
  ext p
  rw [mem_oddOrderSystem_iff, coprimeOrderSpectrum, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  by_cases hp : p.Prime
  · have hm := not_dvd_neg_one_of_prime hp
    have : Fact p.Prime := ⟨hp⟩
    by_cases h : p = 2
    · simp [h]
    · simp [hp, hm, h, Int.natCast_dvd, ringChar.eq (ZMod p) p]
  · simp [hp]

theorem spectrum_oddOrderSystem_two : (oddOrderSystem 2).spectrum = oddOrderPrimes := by
  rw [oddOrderSpectrum]
  ext p
  refine and_congr_right fun hp => ?_
  simp [Nat.prime_dvd_prime_iff_eq hp Nat.prime_two]

theorem isExistentialSpectrum_oddOrderPrimes : IsExistentialSpectrum oddOrderPrimes :=
  ⟨oddOrderSystem 2, spectrum_oddOrderSystem_two⟩

end B0181
