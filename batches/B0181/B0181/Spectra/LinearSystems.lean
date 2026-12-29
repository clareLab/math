module

public import B0181.Spectra.LinearPowers
public import B0181.Spectra.Finite

@[expose] public section

open B0178

namespace B0181

variable {m k l : ℕ}

def linearPowerSpectrum (w : Fin l → Fin k → ℤ)
    (E D : Set (DifferencePolynomial m l)) : Set ℕ :=
  {p | p.Prime ∧ ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : CharP L p)
    (σ : L ≃+* L) (z : Fin k → ℤ) (x : Fin m → L),
      (∀ f ∈ E, f.eval (fun j => σ ^ (∑ i, z i * w j i)) x = 0) ∧
        ∀ f ∈ D, f.eval (fun j => σ ^ (∑ i, z i * w j i)) x ≠ 0}

theorem isExistentialSpectrum_linearPowerSpectrum (w : Fin l → Fin k → ℤ)
    {E D : Set (DifferencePolynomial m l)} (hE : E.Finite) (hD : D.Finite) :
    IsExistentialSpectrum (linearPowerSpectrum w E D) := by
  classical
  choose g hg using fun f : DifferencePolynomial m l => f.exists_linear_powers w
  let e := (hE.image g).toFinset.toList
  let d := (hD.image g).toFinset.toList
  refine ⟨⟨m, k, e, d⟩, ?_⟩
  ext p
  rw [DifferenceSystem.mem_spectrum_mk]
  constructor
  · rintro ⟨hp, L, _, _, _, τ, x, he, hd⟩
    have : Fact p.Prime := ⟨hp⟩
    choose n hn using fun i => exists_pow_frobenius_eq (p := p) (τ i)
    let σ := frobeniusEquiv L p
    have ht : τ = fun i => σ ^ (n i : ℤ) := by
      funext i
      ext y
      rw [zpow_natCast]
      exact (hn i y).trans (frobeniusEquiv_pow_apply _ _).symm
    rw [ht] at he hd
    refine ⟨hp, L, inferInstance, inferInstance, inferInstance, σ, fun j => n j, x,
      fun f hf => (hg f L σ _ x).mp (he _ ?_), fun f hf => mt (hg f L σ _ x).mpr (hd _ ?_)⟩
    · simpa only [e, Finset.mem_toList, Set.Finite.mem_toFinset] using Set.mem_image_of_mem g hf
    · simpa only [d, Finset.mem_toList, Set.Finite.mem_toFinset] using Set.mem_image_of_mem g hf
  · rintro ⟨hp, L, _, _, _, σ, z, x, he, hd⟩
    refine ⟨hp, L, inferInstance, inferInstance, inferInstance, fun i => σ ^ z i, x, ?_, ?_⟩
    · intro f hf
      obtain ⟨f, h, rfl⟩ : f ∈ g '' E := by simpa [e] using hf
      exact (hg f L σ z x).mpr (he f h)
    · intro f hf
      obtain ⟨f, h, rfl⟩ : f ∈ g '' D := by simpa [d] using hf
      exact mt (hg f L σ z x).mp (hd f h)

theorem isExistentialSpectrum_biUnion {ι : Type} {s : Set ι} (hs : s.Finite)
    {f : ι → Set ℕ} (h : ∀ i ∈ s, IsExistentialSpectrum (f i)) :
    IsExistentialSpectrum (⋃ i ∈ s, f i) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simpa using isExistentialSpectrum_empty
  | @insert i s hi hs ih =>
    rw [Set.biUnion_insert]
    exact (h i (Set.mem_insert _ _)).union (ih fun j hj => h j (Set.mem_insert_of_mem _ hj))

end B0181
