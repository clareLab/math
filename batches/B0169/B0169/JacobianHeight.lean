module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.Algebra.Module.SpanRank
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace B0169

open MvPolynomial IsLocalRing Module

variable {K σ : Type*} [Field K] [Fintype σ]

theorem exists_generators_of_height (P : Ideal (MvPolynomial σ K)) [P.IsPrime] :
    ∃ (n : ℕ) (t : Fin n → MvPolynomial σ K), (n : ℕ∞) = P.height ∧ (∀ k, t k ∈ P) ∧
      ∀ g ∈ P, ∃ c ∉ P, c * g ∈ Ideal.span (Set.range t) := by
  classical
  let A := Localization.AtPrime P
  have hreg : IsRegularLocalRing A := inferInstance
  have hdim := hreg.spanFinrank_maximalIdeal
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height P A] at hdim
  have hfg : (maximalIdeal A).FG := IsNoetherian.noetherian _
  obtain ⟨s, hcard, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank hfg
  have hnum : ∀ y : A, ∃ x : MvPolynomial σ K × P.primeCompl, IsLocalization.mk' A x.1 x.2 = y :=
    fun y => IsLocalization.mk'_surjective P.primeCompl y
  let num : A → MvPolynomial σ K × P.primeCompl := fun y => Classical.choose (hnum y)
  have hnum' : ∀ y, IsLocalization.mk' A (num y).1 (num y).2 = y := fun y =>
    Classical.choose_spec (hnum y)
  let e := s.equivFin
  let t : Fin s.card → MvPolynomial σ K := fun k => (num (e.symm k)).1
  have hmk : ∀ y, algebraMap _ A (num y).1 = y * algebraMap _ A ((num y).2 : MvPolynomial σ K) :=
    fun y => by
      have h := IsLocalization.mk'_spec A (num y).1 (num y).2
      rw [hnum' y] at h
      exact h.symm
  have hy : ∀ y ∈ s, y ∈ maximalIdeal A := fun y hy => by
    rw [← hspan]
    exact Submodule.subset_span hy
  have ht : ∀ k, t k ∈ P := by
    intro k
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff A P]
    rw [hmk]
    exact Ideal.mul_mem_right _ _ (hy _ (e.symm k).2)
  refine ⟨s.card, t, ?_, ht, ?_⟩
  · have h1 : ((s.card : ℕ) : WithBot ℕ∞) = ((P.height : ℕ∞) : WithBot ℕ∞) := by
      rw [hcard]
      exact hdim
    exact_mod_cast h1
  · intro g hg
    have hT : maximalIdeal A ≤ (Ideal.span (Set.range t)).map (algebraMap _ A) := by
      rw [← hspan, Submodule.span_le]
      intro y hys
      have hy' : y = algebraMap _ A (num y).1 * IsLocalization.mk' A 1 (num y).2 :=
        (hnum' y).symm.trans (IsLocalization.mk'_eq_mul_mk'_one _ _)
      rw [SetLike.mem_coe, hy']
      refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ?_))
      refine ⟨e ⟨y, hys⟩, ?_⟩
      simp [t]
    have hg' : algebraMap _ A g ∈ maximalIdeal A :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff A P g).2 hg
    obtain ⟨c, hc, hcg⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl A _ g).1 (hT hg')
    exact ⟨c, hc, hcg⟩

theorem card_le_height_ker {L : Type*} [Field L] (φ : MvPolynomial σ K →+* L) {r : ℕ}
    (g : Fin r → MvPolynomial σ K) (hg : ∀ k, φ (g k) = 0)
    (hind : LinearIndependent L fun k i => φ (pderiv i (g k))) :
    (r : ℕ∞) ≤ (RingHom.ker φ).height := by
  classical
  have hP : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  obtain ⟨n, t, hn, ht, hgen⟩ := exists_generators_of_height (RingHom.ker φ)
  let grad : MvPolynomial σ K → σ → L := fun f i => φ (pderiv i f)
  let W := Submodule.span L (Set.range fun k => grad (t k))
  have hmem : ∀ f ∈ RingHom.ker φ, grad f ∈ W := by
    intro f hf
    obtain ⟨c, hc, hcf⟩ := hgen f hf
    obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.1 hcf
    have hc0 : φ c ≠ 0 := fun h => hc (RingHom.mem_ker.2 h)
    have hf0 : φ f = 0 := RingHom.mem_ker.1 hf
    have key : φ c • grad f = ∑ k, φ (a k) • grad (t k) := by
      funext i
      have h1 := congrArg (fun q => φ (pderiv i q)) ha
      simp only [map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul] at h1
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, grad]
      rw [hf0, zero_mul, add_zero] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [RingHom.mem_ker.1 (ht k), zero_mul, add_zero]
    have h2 : grad f = (φ c)⁻¹ • ∑ k, φ (a k) • grad (t k) := by
      rw [← key, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    rw [h2]
    exact W.smul_mem _ (W.sum_mem fun k _ => W.smul_mem _ (Submodule.subset_span ⟨k, rfl⟩))
  let v : Fin r → W := fun k => ⟨grad (g k), hmem _ (RingHom.mem_ker.2 (hg k))⟩
  have hv : LinearIndependent L v := by
    apply LinearIndependent.of_comp W.subtype
    exact hind
  have hfin : FiniteDimensional L W := FiniteDimensional.span_of_finite L (Set.finite_range _)
  have h1 := hv.fintype_card_le_finrank
  have h2 : finrank L W ≤ n := by
    exact (finrank_range_le_card (R := L) (fun k => grad (t k))).trans_eq (Fintype.card_fin n)
  rw [← hn]
  rw [Fintype.card_fin] at h1
  exact_mod_cast h1.trans h2

theorem height_add_ringKrullDim_quotient_le {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime] :
    (P.height : WithBot ℕ∞) + ringKrullDim (R ⧸ P) ≤ ringKrullDim R := by
  set p : PrimeSpectrum R := ⟨P, inferInstance⟩
  have : Nonempty (PrimeSpectrum R) := ⟨p⟩
  have h1 : P.height = Order.height p := PrimeSpectrum.height_eq_orderHeight p
  have hs : PrimeSpectrum.zeroLocus (P : Set R) = Set.Ici p := by
    ext q
    rw [PrimeSpectrum.mem_zeroLocus, Set.mem_Ici]
    exact Iff.rfl
  have h2 : ringKrullDim (R ⧸ P) = ((Order.coheight p : ℕ∞) : WithBot ℕ∞) := by
    rw [ringKrullDim_quotient, Order.coheight_eq_krullDim_Ici, hs]
  have h3 : ((Order.height p + Order.coheight p : ℕ∞) : WithBot ℕ∞) ≤
      Order.krullDim (PrimeSpectrum R) := by
    rw [Order.krullDim_eq_iSup_height_add_coheight_of_nonempty]
    exact WithBot.coe_le_coe.2 (le_iSup (fun a => Order.height a + Order.coheight a) p)
  rw [h1, h2, ← WithBot.coe_add]
  exact h3

theorem card_add_ringKrullDim_quotient_ker_le {L : Type*} [Field L]
    (φ : MvPolynomial σ K →+* L) {r : ℕ} (g : Fin r → MvPolynomial σ K) (hg : ∀ k, φ (g k) = 0)
    (hind : LinearIndependent L fun k i => φ (pderiv i (g k))) :
    (r : WithBot ℕ∞) + ringKrullDim (MvPolynomial σ K ⧸ RingHom.ker φ) ≤ Fintype.card σ := by
  have hP : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  have h1 := card_le_height_ker φ g hg hind
  have h2 := height_add_ringKrullDim_quotient_le (RingHom.ker φ)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_eq_fintype_card] at h2
  have h3 : (r : WithBot ℕ∞) ≤ ((RingHom.ker φ).height : WithBot ℕ∞) := by exact_mod_cast h1
  refine le_trans ?_ h2
  gcongr

end B0169
