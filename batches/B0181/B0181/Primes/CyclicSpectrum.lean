module

public import B0181.Primes.Reduction
public import B0181.Spectra.IntegralBasis
public import B0181.SpectrumLinearSubset
public import B0181.FlockSpectrum

@[expose] public section

noncomputable section

open B0178

namespace B0181

open NumberField

variable {K : Type} [Field K] [NumberField K]

def integralAction (g : K ≃ₐ[ℚ] K) : 𝓞 K →+* 𝓞 K :=
  MulSemiringAction.toRingHom _ _ g

def residueSpectrum (K : Type) [Field K] [NumberField K] (D : Set (K ≃ₐ[ℚ] K)) : Set ℕ :=
  ⋃ g ∈ D, endomorphismSpectrum (integralAction g)

theorem isExistentialSpectrum_residueSpectrum (D : Set (K ≃ₐ[ℚ] K)) :
    IsExistentialSpectrum (residueSpectrum K D) := by
  let b := RingOfIntegers.basis K
  let e := Fintype.equivFin (Module.Free.ChooseBasisIndex ℤ (𝓞 K))
  exact isExistentialSpectrum_biUnion (Set.toFinite _) fun g _ =>
    isExistentialSpectrum_endomorphism (b.reindex e) (integralAction g)

theorem map_frobenius_pow {L : Type} [Field L] (φ : 𝓞 K →+* L)
    {p : ℕ} {g : K ≃ₐ[ℚ] K} (hg : ∀ x : 𝓞 K, φ (g • x) = φ x ^ p)
    (n : ℕ) (x : 𝓞 K) : φ (g ^ n • x) = φ x ^ p ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_smul, hg, ih, ← pow_mul, pow_succ]

theorem frobeniusCyclicSet_subset_residueSpectrum (D : Set (K ≃ₐ[ℚ] K)) :
    frobeniusCyclicSet K D ⊆ residueSpectrum K D := by
  rintro p ⟨hp, g, ⟨Q, hQ, hq, hg⟩, n, h, hd⟩
  have : Fact p.Prime := ⟨hp⟩
  have hne : Q ≠ ⊥ := fun he =>
    (Nat.cast_ne_zero.mpr hp.ne_zero : (p : 𝓞 K) ≠ 0) (by rwa [he, Ideal.mem_bot] at hq)
  let L := 𝓞 K ⧸ Q
  let : Field L := Ideal.Quotient.field Q
  have : Finite L := Ideal.finiteQuotientOfFreeOfNeBot _ hne
  let φ : 𝓞 K →+* L := Ideal.Quotient.mk Q
  have : CharP L p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast φ]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hq)
  have he (z : 𝓞 K) : φ (g • z) = φ z ^ p := by
    rw [← map_pow, ← sub_eq_zero, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hg z)
  refine Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨hd, hp, L, inferInstance, inferInstance,
    inferInstance, φ.comp (integralAction h⁻¹), frobeniusEquiv L p ^ n, fun z => ?_⟩⟩
  change φ (h⁻¹ • ((h * g ^ n * h⁻¹) • z)) = (frobeniusEquiv L p ^ n) (φ (h⁻¹ • z))
  rw [mul_smul, mul_smul, inv_smul_smul, map_frobenius_pow φ he, frobeniusEquiv_pow_apply]

variable [IsGalois ℚ K]

theorem isExistentialSpectrum_frobeniusCyclicSet (D : Set (K ≃ₐ[ℚ] K)) :
    IsExistentialSpectrum (frobeniusCyclicSet K D) := by
  apply (isExistentialSpectrum_residueSpectrum D).finite_change (t := frobeniusCyclicSet K D)
    (fun _ h => h.1)
  · apply (finite_nonfaithful_reductions K).subset
    rintro p ⟨h, hn⟩
    obtain ⟨g, h⟩ := Set.mem_iUnion.mp h
    obtain ⟨hd, hp, L, _, _, _, φ, σ, he⟩ := Set.mem_iUnion.mp h
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨n, hσ⟩ := exists_pow_frobenius_eq (p := p) σ
    obtain ⟨f, hf, H⟩ := exists_frobenius_at_ker hp φ
    refine ⟨L, inferInstance, inferInstance, φ, g, f ^ n, ?_, fun z => ?_⟩
    · intro heq
      exact hn ⟨hp, f, hf, n, 1, by simpa [← heq] using hd⟩
    · change φ (integralAction g z) = _
      rw [he, hσ, map_frobenius_pow φ H]
  · rw [Set.sdiff_eq_empty.mpr (frobeniusCyclicSet_subset_residueSpectrum D)]
    exact Set.finite_empty

theorem exists_cyclic_rankThree (D : Set (K ≃ₐ[ℚ] K)) (b c : Finset ℕ)
    (hc : ∀ p ∈ c, p.Prime) (l : Set ℕ) (hl : l.Finite)
    (hs : l ⊆ (frobeniusCyclicSet K D \ ↑b) ∪ ↑c) :
    ∃ (n : ℕ) (M : Matroid (Fin n)), M.E = Set.univ ∧ IsSimpleRankThree M ∧
      HasCharacteristicSets M l ((frobeniusCyclicSet K D \ ↑b) ∪ ↑c)
        ((frobeniusCyclicSet K D \ ↑b) ∪ ↑c) ((frobeniusCyclicSet K D \ ↑b) ∪ ↑c) := by
  have h := ((isExistentialSpectrum_frobeniusCyclicSet D).diff_finite b.finite_toSet).union
    (isExistentialSpectrum_finite c.finite_toSet (fun p hp => hc p hp))
  obtain ⟨S, he⟩ := h
  rw [← he] at hs ⊢
  exact spectrumLinearSubset S l hl hs

end B0181
