module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Regular.Flat
public import Mathlib.RingTheory.Polynomial.Basic
public import B0169.RegularSequenceDimension
public import B0169.RegularSequence

@[expose] public section

universe u

namespace B0169

open MvPolynomial RingTheory.Sequence IsLocalRing Module

variable {K σ : Type u} [Field K]

theorem isWeaklyRegular_map_X (l : List σ) (hl : l.Nodup) :
    IsWeaklyRegular (MvPolynomial σ K) (l.map (X (R := K))) := by
  induction l using List.reverseRecOn with
  | nil => exact IsWeaklyRegular.nil _ _
  | append_singleton l s ih =>
    have h2 := (List.perm_append_singleton s l).nodup_iff.1 hl
    rw [List.nodup_cons] at h2
    rw [List.map_append, List.map_singleton, isWeaklyRegular_append_iff,
      isWeaklyRegular_singleton_iff]
    refine ⟨ih h2.2, isSMulRegular_of_forall_mul_mem fun g hg => ?_⟩
    have hspan : Ideal.ofList (l.map (X (R := K))) = Ideal.span (X '' {i | i ∈ l}) := by
      unfold Ideal.ofList
      congr 1
      ext p
      simp
    rw [hspan, mem_ideal_span_X_image] at hg ⊢
    intro m hm
    have hm' : m + Finsupp.single s 1 ∈ (X s * g).support := by
      rw [mul_comm, support_mul_X]
      exact Finset.mem_map_of_mem _ hm
    obtain ⟨i, hi, hmi⟩ := hg _ hm'
    refine ⟨i, hi, ?_⟩
    have his : s ≠ i := fun h => h2.1 (h ▸ hi)
    simpa [Finsupp.single_apply, his] using hmi

theorem homogeneousComponent_mem_span {S : Set (MvPolynomial σ K)}
    (hS : ∀ f ∈ S, ∃ n, f.IsHomogeneous n) {r : MvPolynomial σ K} (hr : r ∈ Ideal.span S)
    (d : ℕ) : homogeneousComponent d r ∈ Ideal.span S := by
  let _ : GradedAlgebra (homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
  have hh : (Ideal.span S).IsHomogeneous (homogeneousSubmodule σ K) :=
    Ideal.homogeneous_span _ _ fun f hf => by
      obtain ⟨n, hn⟩ := hS f hf
      exact ⟨n, (mem_homogeneousSubmodule n f).2 hn⟩
  have h := hh.mem_iff.1 hr d
  rwa [show (DirectSum.decompose (homogeneousSubmodule σ K) r d : MvPolynomial σ K) =
    homogeneousComponent d r from decomposition.decompose'_apply r d] at h

theorem mem_span_of_mul_mem_of_constantCoeff_ne_zero {S : Set (MvPolynomial σ K)}
    (hS : ∀ f ∈ S, ∃ n, f.IsHomogeneous n) {s x : MvPolynomial σ K}
    (hs : constantCoeff s ≠ 0) (h : s * x ∈ Ideal.span S) : x ∈ Ideal.span S := by
  classical
  by_contra hx
  have hex : ∃ d, homogeneousComponent d x ∉ Ideal.span S := by
    by_contra hall
    push Not at hall
    apply hx
    rw [← sum_homogeneousComponent x]
    exact Ideal.sum_mem _ fun d _ => hall d
  have hd₀ : homogeneousComponent (Nat.find hex) x ∉ Ideal.span S := Nat.find_spec hex
  have hlow : ∀ d < Nat.find hex, homogeneousComponent d x ∈ Ideal.span S := fun d hd => by
    have := Nat.find_min hex hd
    push Not at this
    exact this
  set d₀ := Nat.find hex
  set y := x - ∑ d ∈ Finset.range d₀, homogeneousComponent d x with hydef
  have hsum : ∑ d ∈ Finset.range d₀, homogeneousComponent d x ∈ Ideal.span S :=
    Ideal.sum_mem _ fun d hd => hlow d (Finset.mem_range.1 hd)
  have hy : s * y ∈ Ideal.span S := by
    rw [hydef, mul_sub]
    exact Ideal.sub_mem _ h (Ideal.mul_mem_left _ _ hsum)
  have hcy : ∀ p : σ →₀ ℕ, y.coeff p = if p.degree < d₀ then 0 else x.coeff p := by
    intro p
    rw [hydef, coeff_sub, coeff_sum]
    simp only [coeff_homogeneousComponent]
    rw [Finset.sum_ite_eq]
    by_cases hp : p.degree < d₀
    · simp [Finset.mem_range, hp]
    · simp [Finset.mem_range, hp]
  have hcomp : homogeneousComponent d₀ (s * y) =
      C (constantCoeff s) * homogeneousComponent d₀ x := by
    ext m
    rw [coeff_homogeneousComponent, coeff_C_mul, coeff_homogeneousComponent]
    split_ifs with hm
    · rw [coeff_mul, Finset.sum_eq_single (0, m)]
      · rw [hcy m, constantCoeff_eq]
        simp [hm]
      · intro p hp hp0
        rw [Finset.mem_antidiagonal] at hp
        have hdeg : p.1.degree + p.2.degree = d₀ := by
          rw [← map_add, hp, hm]
        by_cases h1 : p.1 = 0
        · exfalso
          apply hp0
          rw [h1, zero_add] at hp
          rw [Prod.ext_iff]
          exact ⟨h1, hp⟩
        · have h3 : p.1.degree ≠ 0 := fun h => h1 ((Finsupp.degree_eq_zero_iff _).1 h)
          have h4 : p.2.degree < d₀ := by omega
          rw [hcy]
          simp [h4]
      · intro h0
        exact absurd (Finset.mem_antidiagonal.2 (zero_add m)) h0
    · rw [mul_zero]
  have hmem := homogeneousComponent_mem_span hS hy d₀
  rw [hcomp] at hmem
  apply hd₀
  exact (Ideal.unit_mul_mem_iff_mem _ ((isUnit_iff_ne_zero.2 hs).map C)).1 hmem

theorem ringKrullDim_quotient_map_le {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (T : Submonoid R) [IsLocalization T S] (I : Ideal R) :
    ringKrullDim (S ⧸ I.map (algebraMap R S)) ≤ ringKrullDim (R ⧸ I) := by
  let g : R ⧸ I →+* S ⧸ I.map (algebraMap R S) :=
    Ideal.quotientMap _ (algebraMap R S) Ideal.le_comap_map
  refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap g) ?_
  refine Monotone.strictMono_of_injective (fun P Q h => Ideal.comap_mono h) ?_
  intro P Q hPQ
  have e : ∀ P' : PrimeSpectrum (S ⧸ I.map (algebraMap R S)),
      (PrimeSpectrum.comap g P').asIdeal.comap (Ideal.Quotient.mk I) =
        (P'.asIdeal.comap (Ideal.Quotient.mk _)).comap (algebraMap R S) := by
    intro P'
    rw [PrimeSpectrum.comap_asIdeal, Ideal.comap_comap, Ideal.comap_comap,
      Ideal.quotientMap_comp_mk]
  have h1 := congrArg (fun Z : PrimeSpectrum (R ⧸ I) => Z.asIdeal.comap (Ideal.Quotient.mk I)) hPQ
  rw [e, e] at h1
  have h2 := congrArg (Ideal.map (algebraMap R S)) h1
  have hmc : ∀ J : Ideal S, Ideal.map (algebraMap R S) (Ideal.comap (algebraMap R S) J) = J :=
    fun J => IsLocalization.map_under T S J
  rw [hmc, hmc] at h2
  have h3 := congrArg (Ideal.map (Ideal.Quotient.mk (I.map (algebraMap R S)))) h2
  rw [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective,
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at h3
  exact PrimeSpectrum.ext h3

theorem isWeaklyRegular_of_ringKrullDim_quotient_add_le [Fintype σ] {m : ℕ}
    (f : Fin m → MvPolynomial σ K) (hf : ∀ l, ∃ n, 0 < n ∧ (f l).IsHomogeneous n)
    (hdim : ringKrullDim (MvPolynomial σ K ⧸ Ideal.span (Set.range f)) + m ≤
      Fintype.card σ) :
    IsWeaklyRegular (MvPolynomial σ K) (List.ofFn f) := by
  classical
  set 𝔪 : Ideal (MvPolynomial σ K) := RingHom.ker (constantCoeff (σ := σ) (R := K))
  have h𝔪 : 𝔪.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun a => ⟨C a, constantCoeff_C _ _⟩
  have := h𝔪.isPrime
  let A := Localization.AtPrime 𝔪
  have : IsNoetherianRing A := IsLocalization.isNoetherianRing 𝔪.primeCompl A inferInstance
  have hmem : ∀ g, g ∈ 𝔪 ↔ constantCoeff g = 0 := fun g => RingHom.mem_ker
  have hmemf : ∀ l, f l ∈ 𝔪 := by
    intro l
    obtain ⟨n, hn, hh⟩ := hf l
    rw [hmem, constantCoeff_eq]
    exact hh.coeff_eq_zero (by simp; omega)
  set xs := (Finset.univ : Finset σ).toList.map (X (R := K))
  have hxs : IsWeaklyRegular (MvPolynomial σ K) xs :=
    isWeaklyRegular_map_X _ (Finset.nodup_toList _)
  have hxsA : IsRegular A (xs.map (algebraMap _ A)) :=
    hxs.isRegular_of_isLocalization_of_mem A 𝔪 fun r hr => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
      rw [hmem, constantCoeff_X]
  have hlen : (xs.map (algebraMap _ A)).length = Fintype.card σ := by simp [xs]
  set fs := (List.ofFn f).map (algebraMap (MvPolynomial σ K) A)
  have hmax : ∀ g, g ∈ 𝔪 → algebraMap _ A g ∈ maximalIdeal A := fun g hg =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff A 𝔪 g).2 hg
  have hfsm : ∀ g ∈ fs, g ∈ maximalIdeal A := by
    intro g hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hg'
    exact hmax _ (hmemf l)
  have hxsm : ∀ r ∈ xs.map (algebraMap _ A), r ∈ maximalIdeal A := by
    intro r hr
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hg'
    exact hmax _ ((hmem _).2 (constantCoeff_X K i))
  have hI : Ideal.ofList fs = (Ideal.span (Set.range f)).map (algebraMap _ A) := by
    rw [← Ideal.map_ofList, ofList_ofFn]
  have hdimA : supportDim A (A ⧸ Ideal.ofList fs • (⊤ : Submodule A A)) + fs.length ≤
      (xs.map (algebraMap _ A)).length := by
    have eq : Ideal.ofList fs • (⊤ : Submodule A A) = Ideal.ofList fs := by simp
    rw [eq, supportDim_quotient_eq_ringKrullDim, hlen, hI]
    have hle := ringKrullDim_quotient_map_le 𝔪.primeCompl (S := A) (Ideal.span (Set.range f))
    have hfl : fs.length = m := by simp [fs]
    rw [hfl]
    calc _ ≤ ringKrullDim (MvPolynomial σ K ⧸ Ideal.span (Set.range f)) + (m : WithBot ℕ∞) := by
          gcongr
      _ ≤ _ := hdim
  have hA := isWeaklyRegular_of_supportDim_add_length_le fs _ hxsA hxsm hfsm hdimA
  rw [isWeaklyRegular_iff] at hA ⊢
  intro i hi
  have hr := hA i (by simpa [fs] using hi)
  rw [List.getElem_map, ← List.map_take, ← Ideal.map_ofList] at hr
  refine isSMulRegular_of_forall_mul_mem fun x hx => ?_
  have h1 : algebraMap _ A x ∈ (Ideal.ofList ((List.ofFn f).take i)).map (algebraMap _ A) := by
    apply mem_of_mul_mem_of_isSMulRegular hr
    rw [← map_mul]
    exact Ideal.mem_map_of_mem _ hx
  obtain ⟨s, hs, hsx⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔪.primeCompl A _ x).1 h1
  refine mem_span_of_mul_mem_of_constantCoeff_ne_zero ?_ (fun h0 => hs ((hmem s).2 h0)) hsx
  intro g hg
  obtain ⟨l, rfl⟩ := List.mem_ofFn.1 (List.mem_of_mem_take hg)
  obtain ⟨n, -, hn⟩ := hf l
  exact ⟨n, hn⟩

end B0169
