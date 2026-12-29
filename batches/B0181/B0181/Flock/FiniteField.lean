module

public import B0181.Flock.Dilation
public import B0181.Flock.ScalarExtension
public import B0181.Spectra.Exchange

@[expose] public section

open B0178

namespace B0181

variable {α K : Type} [Fintype α] [DecidableEq α] {M : Matroid α}
  {p : ℕ} [Fact p.Prime] [Field K] [CharP K p]

theorem exists_positive_frobenius_pow [Finite K] (σ : K ≃+* K) :
    ∃ n : ℕ, 0 < n ∧ (frobeniusEquiv K p)⁻¹ ^ n = σ := by
  let F := frobeniusEquiv K p
  obtain ⟨n, hn⟩ := exists_pow_frobenius_eq (p := p) (σ⁻¹ * F⁻¹)
  have he : σ⁻¹ * F⁻¹ = F ^ n := by
    ext x
    exact (hn x).trans (frobeniusEquiv_pow_apply n x).symm
  refine ⟨n + 1, Nat.succ_pos _, ?_⟩
  change F⁻¹ ^ (n + 1) = σ
  rw [inv_pow, pow_succ, ← he, inv_mul_cancel_right, inv_inv]

theorem mem_flockCharacteristicSet_of_finite_matrixCriterion [Finite K]
    {ν : Finset α → ℤ} {σ : K ≃+* K} {c : Finset α → α → α → K}
    (hν : IsMatroidValuation M ν) (hn : ∀ B i j, c B i j ≠ 0)
    (h : SatisfiesMatrixCriterion M ν σ c) : p ∈ flockCharacteristicSet M := by
  obtain ⟨q, hq, he⟩ := exists_positive_frobenius_pow (p := p) σ
  let L := AlgebraicClosure K
  let f := algebraMap K L
  have : CharP L p := charP_of_injective_algebraMap f.injective p
  have : PerfectField L := IsAlgClosed.perfectField _
  have : PerfectRing L p := PerfectField.toPerfectRing p
  let τ := (frobeniusEquiv L p)⁻¹
  have hf (x : K) : f (frobeniusEquiv K p x) = frobeniusEquiv L p (f x) := map_pow f x p
  have hi (x : K) : f (σ x) = (τ ^ (q : ℤ)) (f x) := by
    rw [← he, inv_pow]
    simpa only [τ, zpow_neg, zpow_natCast, inv_pow] using
      map_ringAut_zpow f hf (-(q : ℤ)) x
  have hq' : 0 < (q : ℤ) := by exact_mod_cast hq
  rw [mem_flockCharacteristicSet_iff_matrixCriterion]
  exact ⟨L, inferInstance, inferInstance, inferInstance, τ, _, _,
    fun x => (frobeniusEquiv L p).apply_symm_apply x, IsMatroidValuation.dilation hν hq',
    fun B i j => (map_ne_zero_iff f f.injective).mpr (hn B i j),
    SatisfiesMatrixCriterion.dilation hν hq' (SatisfiesMatrixCriterion.map f hi h)⟩

theorem mem_flockCharacteristicSet_iff_finite :
    p ∈ flockCharacteristicSet M ↔
      ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : CharP L p)
        (τ : L ≃+* L) (ν : Finset α → ℤ) (c : Finset α → α → α → L),
        IsMatroidValuation M ν ∧ (∀ B i j, c B i j ≠ 0) ∧ SatisfiesMatrixCriterion M ν τ c := by
  constructor
  · intro hp
    obtain ⟨L, _, _, _, σ, ν, c, hσ, hν, hc, h⟩ :=
      (mem_flockCharacteristicSet_iff_matrixCriterion M p).mp hp
    have hσ' (z : L) : σ.symm z = z ^ p := by
      obtain ⟨x, rfl⟩ := σ.surjective z
      rw [σ.symm_apply_apply, hσ]
    have h' : SatisfiesMatrixCriterion M ν (σ.symm ^ (-1 : ℤ)) c := by
      rw [zpow_neg_one]
      exact h
    obtain ⟨F, _, _, _, τ, b, -, hb, hf⟩ := exists_finite_matrixCriterion hσ' (-1) hc h'
    exact ⟨F, inferInstance, inferInstance, inferInstance, _, ν, b, hν, hb, hf⟩
  · rintro ⟨L, _, _, _, τ, ν, c, hν, hn, h⟩
    exact mem_flockCharacteristicSet_of_finite_matrixCriterion hν hn h

end B0181
