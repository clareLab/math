module

public import B0198.Arithmetic.LocalQuadraticSplitting
public import B0198.Moment.Local.ArchimedeanEmbedding
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

@[expose] public section

namespace B0198.Moment.Local

open B0198.Arithmetic NumberField IsDedekindDomain HeightOneSpectrum Polynomial
open InfinitePlace.Completion ComplexConjugate
open scoped Pointwise

theorem isIntegral_of_quadratic {L : Type} [Field L] {α b e : L} (hb : IsIntegral ℤ b)
    (he : IsIntegral ℤ e) (h : α ^ 2 = b * α + e) : IsIntegral ℤ α := by
  let A := integralClosure ℤ L
  let b' : A := ⟨b, hb⟩
  let e' : A := ⟨e, he⟩
  have hA : IsIntegral A α := by
    refine ⟨X ^ 2 - (C b' * X + C e'),
      monic_X_pow_sub (degree_linear_le.trans_lt (by exact_mod_cast (by norm_num : 1 < 2))), ?_⟩
    simp only [eval₂_sub, eval₂_X_pow, eval₂_add, eval₂_mul, eval₂_C, eval₂_X]
    change α ^ 2 - (b * α + e) = 0
    rw [h, sub_self]
  exact isIntegral_trans α hA

variable {F L : Type} [Field F] [Field L] [Algebra F L]

theorem root_fixed_of_isSquare (K : IntermediateField F L) [NumberField K] (w : PrimeIdeal K)
    (x : Kˣ) (hx : IsSquare (algebraMap K (w.adicCompletion K) x.val)) (Q : Ideal (𝓞 L))
    (prime : Q.IsPrime) (lies : Q.LiesOver w.asIdeal) (h : Gal(L/F))
    (hK : h ∈ K.fixingSubgroup) (hs : h • Q = Q) (y : L) (hy : y ^ 2 = algebraMap K L x.val) :
    h y = y := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let φ := algebraMap K L
  have hfix (k : K) : h (φ k) = φ k := (IntermediateField.mem_fixingSubgroup_iff K h).mp hK _ k.2
  have h2 : (h y) ^ 2 = y ^ 2 := by rw [← map_pow, hy]; exact hfix _
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with e | e
  · exact e
  exfalso
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero, eq_comm, map_eq_zero_iff φ φ.injective] at hy
    exact x.ne_zero hy
  obtain ⟨c, hc⟩ := (square_approximation w x).mp hx
  have h4 : (2 ^ 2 * x.val : K) ≠ 0 := mul_ne_zero (by norm_num) x.ne_zero
  let m : K := (x.val - c ^ 2) / (2 ^ 2 * x.val)
  have hm : m * (2 ^ 2 * x.val) = x.val - c ^ 2 := div_mul_cancel₀ _ h4
  have vm : w.valuation K m < 1 := by
    have hpos : 0 < w.valuation K (2 ^ 2 * x.val) :=
      zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h4)
    change w.valuation K ((x.val - c ^ 2) / (2 ^ 2 * x.val)) < 1
    rw [map_div₀, div_lt_one₀ hpos, Valuation.map_sub_swap]
    exact hc
  obtain ⟨n, d, hnd⟩ := w.exists_primeCompl_mul_eq_of_integer m vm.le
  have vd : w.valuation K (algebraMap (𝓞 K) K d.val) = 1 :=
    by rw [valuation_eq_one_iff_notMem]; exact d.property
  have hn : n ∈ w.asIdeal := by
    apply (valuation_lt_one_iff_mem (K := K) w n).mp
    change w.valuation K (algebraMap (𝓞 K) K n) < 1
    rw [← hnd, map_mul, vd, mul_one]
    exact vm
  let D : L := φ (algebraMap (𝓞 K) K d.val)
  let N : L := φ (algebraMap (𝓞 K) K n)
  let C' : L := φ c
  have hD : h D = D := hfix _
  have hC : h C' = C' := hfix _
  have hmL : φ m * (2 ^ 2 * φ x.val) = φ x.val - C' ^ 2 := by
    have := congrArg φ hm
    simpa only [map_mul, map_sub, map_pow, map_ofNat] using this
  have hnL : φ m * D = N := by
    have := congrArg φ hnd
    simpa only [map_mul] using this
  have h2y : (2 : L) * y ≠ 0 := mul_ne_zero two_ne_zero hy0
  let α : L := D * (C' + y) / (2 * y)
  let β : L := D * (y - C') / (2 * y)
  have sum : α + β = D := by
    change D * (C' + y) / (2 * y) + D * (y - C') / (2 * y) = D
    rw [← add_div, div_eq_iff h2y]
    ring
  have prod : α * β = D * N := by
    change D * (C' + y) / (2 * y) * (D * (y - C') / (2 * y)) = D * N
    rw [div_mul_div_comm, div_eq_iff (mul_ne_zero h2y h2y)]
    linear_combination D ^ 2 * (1 - 4 * φ m) * hy + 4 * D * y ^ 2 * hnL - D ^ 2 * hmL
  have swap : h α = β := by
    change h (D * (C' + y) / (2 * y)) = D * (y - C') / (2 * y)
    simp only [map_div₀, map_mul, map_add, e, hD, hC, map_ofNat]
    rw [div_eq_div_iff (mul_ne_zero two_ne_zero (neg_ne_zero.mpr hy0)) h2y]
    ring
  have iD : IsIntegral ℤ D := (RingOfIntegers.isIntegral_coe d.val).algebraMap
  have iN : IsIntegral ℤ N := (RingOfIntegers.isIntegral_coe n).algebraMap
  have quad : α ^ 2 = D * α + -(D * N) := by
    rw [← prod, ← sum]
    ring
  have iα : IsIntegral ℤ α := isIntegral_of_quadratic iD (iD.mul iN).neg quad
  have iβ : IsIntegral ℤ β := by
    have e' : β = D - α := by rw [← sum]; ring
    rw [e']
    exact iD.sub iα
  let A : 𝓞 L := ⟨α, iα⟩
  let B : 𝓞 L := ⟨β, iβ⟩
  have hAB : A * B = algebraMap (𝓞 K) (𝓞 L) (d.val * n) := by
    apply RingOfIntegers.ext
    change α * β = _
    rw [prod]
    rfl
  have hsum : A + B = algebraMap (𝓞 K) (𝓞 L) d.val := by
    apply RingOfIntegers.ext
    change α + β = _
    rw [sum]
    rfl
  have hhA : h • A = B := RingOfIntegers.ext swap
  have mem : A * B ∈ Q := by
    rw [hAB, ← Ideal.mem_of_liesOver Q w.asIdeal]
    exact w.asIdeal.mul_mem_left _ hn
  have hA : A ∈ Q := by
    rcases prime.mem_or_mem mem with hA | hB
    · exact hA
    · have := Ideal.smul_mem_pointwise_smul h⁻¹ B Q hB
      rwa [← hhA, inv_smul_smul, ← hs, inv_smul_smul] at this
  have hB : B ∈ Q := by
    have := Ideal.smul_mem_pointwise_smul h A Q hA
    rwa [hhA, hs] at this
  have hd : algebraMap (𝓞 K) (𝓞 L) d.val ∈ Q := hsum ▸ Q.add_mem hA hB
  exact d.property ((Ideal.mem_of_liesOver Q w.asIdeal d.val).mpr hd)

theorem root_fixed_of_isSquare_infinite (K : IntermediateField F L) [NumberField K]
    (ι : L →+* ℂ) (x : Kˣ)
    (hx : IsSquare (algebraMap K
      (InfinitePlace.mk (ι.comp (algebraMap K L))).Completion x.val))
    (h : Gal(L/F)) (hK : h ∈ K.fixingSubgroup) (hn : ∀ z, ‖ι (h z)‖ = ‖ι z‖) (y : L)
    (hy : y ^ 2 = algebraMap K L x.val) : h y = y := by
  let φ := algebraMap K L
  have hfix (k : K) : h (φ k) = φ k := (IntermediateField.mem_fixingSubgroup_iff K h).mp hK _ k.2
  have h2 : (h y) ^ 2 = y ^ 2 := by rw [← map_pow, hy]; exact hfix _
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with e | e
  · exact e
  exfalso
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero, eq_comm, map_eq_zero_iff φ φ.injective] at hy
    exact x.ne_zero hy
  have hY : ι y ≠ 0 := (map_ne_zero ι).mpr hy0
  have key (k : K) : (ι (φ k)).re * (ι y).re + (ι (φ k)).im * (ι y).im = 0 := by
    have hk := hn (φ k + y)
    simp only [map_add, hfix, e, map_neg] at hk
    have hsq := congrArg (fun r : ℝ => r ^ 2) hk
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
      Complex.add_im, Complex.neg_re, Complex.neg_im] at hsq
    linear_combination (-1 / 4 : ℝ) * hsq
  have hre : (ι y).re = 0 := by simpa [φ] using key 1
  have him : (ι y).im ≠ 0 := fun h0 => hY (Complex.ext hre h0)
  have hreal (k : K) : (ι (φ k)).im = 0 := by
    have hk := key k
    rw [hre, mul_zero, zero_add] at hk
    exact (mul_eq_zero.mp hk).resolve_right him
  let ψ := ι.comp φ
  have hψ : ComplexEmbedding.IsReal ψ := by
    refine ComplexEmbedding.isReal_iff.mpr (RingHom.ext fun k => ?_)
    change conj (ι (φ k)) = ι (φ k)
    exact Complex.conj_eq_iff_im.mpr (hreal k)
  have hv : (InfinitePlace.mk ψ).IsReal := InfinitePlace.isReal_mk_iff.mpr hψ
  obtain ⟨s, hs⟩ := hx
  have h1 := congrArg (extensionEmbedding (InfinitePlace.mk ψ)) hs
  rw [extensionEmbedding_algebraMap, map_mul, ← extensionEmbeddingOfIsReal_apply hv,
    InfinitePlace.embedding_mk_eq_of_isReal hψ] at h1
  have h3 : ψ x.val = ι y ^ 2 := by
    change ι (φ x.val) = ι y ^ 2
    rw [← hy, map_pow]
  have h4 := congrArg Complex.re (h3.symm.trans h1)
  simp only [sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hre] at h4
  nlinarith [mul_self_pos.mpr him, mul_self_nonneg (extensionEmbeddingOfIsReal hv s)]

end B0198.Moment.Local
