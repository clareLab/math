module

public import B0181.Spectra.Union
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.CharP.Basic

@[expose] public section

open B0178

namespace B0181

open DifferenceSystem DifferencePolynomial

theorem IsExistentialSpectrum.subset_primes {s : Set ℕ} (h : IsExistentialSpectrum s) :
    s ⊆ primes := by
  obtain ⟨D, rfl⟩ := h
  exact fun _ hp => hp.1

theorem isExistentialSpectrum_dvd (N : ℕ) :
    IsExistentialSpectrum {p | p.Prime ∧ p ∣ N} := by
  refine ⟨⟨0, 0, [.const N], []⟩, ?_⟩
  ext p
  rw [mem_spectrum_mk, Set.mem_ofPred_eq]
  refine and_congr_right fun hp => ?_
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro ⟨K, _, _, _, σ, x, h, -⟩
    have hz := h _ (List.mem_singleton_self _)
    rw [eval, Int.cast_natCast, CharP.cast_eq_zero_iff K p] at hz
    exact hz
  · intro h
    refine ⟨ZMod p, inferInstance, inferInstance, inferInstance, Fin.elim0, Fin.elim0,
      ?_, by simp⟩
    simpa [eval, CharP.cast_eq_zero_iff (ZMod p) p] using h

theorem isExistentialSpectrum_primes : IsExistentialSpectrum primes := by
  simpa [primes] using isExistentialSpectrum_dvd 0

theorem isExistentialSpectrum_empty : IsExistentialSpectrum ∅ := by
  have he : {p : ℕ | p.Prime ∧ p ∣ 1} = ∅ := by
    exact Set.eq_empty_of_forall_notMem fun p h => h.1.ne_one (Nat.dvd_one.mp h.2)
  rw [← he]
  exact isExistentialSpectrum_dvd 1

theorem isExistentialSpectrum_singleton {q : ℕ} (hq : q.Prime) :
    IsExistentialSpectrum {q} := by
  have he : {p : ℕ | p.Prime ∧ p ∣ q} = {q} := by
    ext p
    exact ⟨fun h => (Nat.prime_dvd_prime_iff_eq h.1 hq).mp h.2,
      fun h => by rw [Set.mem_singleton_iff.mp h]; exact ⟨hq, dvd_refl _⟩⟩
  rw [← he]
  exact isExistentialSpectrum_dvd q

theorem isExistentialSpectrum_finite {s : Set ℕ} (hs : s.Finite) (hp : s ⊆ primes) :
    IsExistentialSpectrum s := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact isExistentialSpectrum_empty
  | @insert q s _ _ ih =>
    rw [Set.insert_subset_iff] at hp
    rw [← Set.singleton_union]
    exact (isExistentialSpectrum_singleton hp.1).union (ih hp.2)

theorem IsExistentialSpectrum.not_dvd {s : Set ℕ} (hs : IsExistentialSpectrum s) (N : ℕ) :
    IsExistentialSpectrum {p | p ∈ s ∧ ¬ p ∣ N} := by
  obtain ⟨⟨m, k, e, d⟩, rfl⟩ := hs
  refine ⟨⟨m, k, e, .const N :: d⟩, ?_⟩
  ext p
  rw [mem_spectrum_mk, Set.mem_ofPred_eq, mem_spectrum_mk]
  constructor
  · rintro ⟨hp, K, _, _, _, σ, x, he, hd⟩
    rw [List.forall_mem_cons, eval, Int.cast_natCast, ne_eq, CharP.cast_eq_zero_iff K p] at hd
    exact ⟨⟨hp, K, inferInstance, inferInstance, inferInstance, σ, x, he, hd.2⟩, hd.1⟩
  · rintro ⟨⟨hp, K, _, _, _, σ, x, he, hd⟩, hn⟩
    refine ⟨hp, K, inferInstance, inferInstance, inferInstance, σ, x, he, ?_⟩
    rw [List.forall_mem_cons, eval, Int.cast_natCast, ne_eq, CharP.cast_eq_zero_iff K p]
    exact ⟨hn, hd⟩

theorem isExistentialSpectrum_not_dvd (N : ℕ) :
    IsExistentialSpectrum {p | p.Prime ∧ ¬ p ∣ N} :=
  isExistentialSpectrum_primes.not_dvd N

theorem IsExistentialSpectrum.diff_singleton {s : Set ℕ} (hs : IsExistentialSpectrum s)
    (q : ℕ) : IsExistentialSpectrum (s \ {q}) := by
  by_cases hq : q.Prime
  · have he : s \ {q} = {p | p ∈ s ∧ ¬ p ∣ q} := by
      ext p
      rw [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      exact and_congr_right fun hp => not_congr (Nat.prime_dvd_prime_iff_eq
        (hs.subset_primes hp) hq).symm
    rw [he]
    exact hs.not_dvd q
  · have he : s \ {q} = s := by
      ext p
      exact ⟨fun h => h.1, fun h => ⟨h, fun h' => hq
        (Set.mem_singleton_iff.mp h' ▸ hs.subset_primes h)⟩⟩
    rwa [he]

theorem IsExistentialSpectrum.diff_finite {s b : Set ℕ} (hs : IsExistentialSpectrum s)
    (hb : b.Finite) : IsExistentialSpectrum (s \ b) := by
  induction b, hb using Set.Finite.induction_on with
  | empty => simpa using hs
  | @insert q b _ _ ih =>
    rw [show s \ insert q b = (s \ b) \ {q} by ext; simp; tauto]
    exact ih.diff_singleton q

theorem IsExistentialSpectrum.finite_change {s t : Set ℕ} (hs : IsExistentialSpectrum s)
    (ht : t ⊆ primes) (h₁ : (s \ t).Finite) (h₂ : (t \ s).Finite) :
    IsExistentialSpectrum t := by
  have he : s \ (s \ t) ∪ (t \ s) = t := by ext; simp; tauto
  rw [← he]
  exact (hs.diff_finite h₁).union (isExistentialSpectrum_finite h₂ fun _ h => ht h.1)

theorem isExistentialSpectrum_cofinite {s : Set ℕ} (hs : s ⊆ primes)
    (hc : (primes \ s).Finite) : IsExistentialSpectrum s :=
  isExistentialSpectrum_primes.finite_change hs hc (by simp [Set.sdiff_eq_empty.mpr hs])

end B0181
