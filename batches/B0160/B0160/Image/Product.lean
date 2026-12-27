module

public import B0160.Image.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian
public import Mathlib.RingTheory.Localization.AtPrime.Basic

@[expose] public section

namespace B0160

open Matrix Statements Function

universe v

theorem exists_ringEquiv_pi_isLocalRing (S : Type v) [CommRing S] [Finite S] :
    ∃ (ι : Type v) (_ : Fintype ι) (R : ι → Type v) (_ : ∀ i, CommRing (R i))
      (_ : ∀ i, IsLocalRing (R i)) (_ : ∀ i, Finite (R i)), Nonempty (S ≃+* ∀ i, R i) := by
  have : IsArtinianRing S := isArtinian_of_finite
  let e := (MaximalSpectrum.toPiLocalizationEquiv S).toRingEquiv
  have hfin : ∀ I : MaximalSpectrum S, Finite (Localization.AtPrime I.asIdeal) := fun I =>
    Finite.of_surjective _ ((surjective_eval I).comp e.surjective)
  exact ⟨MaximalSpectrum S, Fintype.ofFinite _, fun I => Localization.AtPrime I.asIdeal,
    inferInstance, inferInstance, hfin, ⟨e⟩⟩

variable {R : Type*} [CommRing R] {m n : Type*} [Fintype n] {ι : Type*} [Fintype ι]
  {R' : ι → Type*} [∀ i, CommRing (R' i)] [∀ i, Finite (R' i)]

theorem logImage_eq_sum_of_ringEquiv (e : R ≃+* ∀ i, R' i) (X : Matrix m n R) :
    logImage X = ∑ i, logImage (X.map fun r => e r i) := by
  set Y : ∀ i, Matrix m n (R' i) := fun i => X.map fun r => e r i
  let σ : (n → R) → ∀ i, n → R' i := fun v i j => e (v j) i
  let κ : (∀ i, m → R' i) → m → R := fun p k => e.symm fun i => p i k
  have hσ : Surjective σ := fun p => ⟨fun j => e.symm fun i => p i j, by
    funext i j
    simp [σ]⟩
  have hκ : Injective κ := by
    intro p p' h
    funext i k
    exact congrFun (e.symm.injective (congrFun h k)) i
  have hX : X.mulVec = κ ∘ Pi.map (fun i => (Y i).mulVec) ∘ σ := by
    funext v k
    apply e.injective
    funext i
    simp [κ, σ, Y, Matrix.mulVec, dotProduct, map_sum, Finset.sum_apply]
  have hc : Nat.card (Set.range X.mulVec) = ∏ i, Nat.card (Set.range (Y i).mulVec) := by
    rw [hX, natCard_range_comp _ hκ hσ, Set.range_piMap, Nat.card_congr (Equiv.Set.univPi _),
      Nat.card_pi]
  have hpos : ∀ i, (Nat.card (Set.range (Y i).mulVec) : ℝ) ≠ 0 := fun i => by
    exact_mod_cast (natCard_range_pos (Y i)).ne'
  rw [logImage_eq, hc, Nat.cast_prod, Real.log_prod fun i _ => hpos i]
  exact Finset.sum_congr rfl fun i _ => (logImage_eq (Y i)).symm

theorem logImage_sub_sub_eq_sum (e : R ≃+* ∀ i, R' i) (X Y Z : Matrix m n R) :
    logImage (X - Y - Z) = ∑ i, logImage (X.map (fun r => e r i) - Y.map (fun r => e r i) -
      Z.map fun r => e r i) := by
  rw [logImage_eq_sum_of_ringEquiv e]
  refine Finset.sum_congr rfl fun i _ => congrArg logImage ?_
  ext j k
  simp

end B0160
