module

public import B0198.RamifiedCharacters.Defs
import B0198.RamifiedCharacters.Arithmetic.QuadraticKummer
import B0198.Arithmetic.Valuations

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField WithZero IsDedekindDomain.HeightOneSpectrum

variable {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]

theorem even_valuation_scaling (p : PrimeIdeal K) (a : Kˣ) (ha : (2 : ℤ) ∣ ord p a) :
    ∃ b : K, b ≠ 0 ∧ ∃ x : 𝓞 K, x ∉ p.asIdeal ∧
      a.val * b ^ 2 = algebraMap (𝓞 K) K x := by
  obtain ⟨m, hm⟩ := ha
  obtain ⟨u, hu⟩ := p.valuation_surjective K (exp m)
  have he : p.valuation K (a.val * u ^ 2) = 1 := by
    rw [map_mul, map_pow, hu, ord_valuation, hm, ← exp_nsmul, ← exp_add, exp_eq_one,
      Int.nsmul_eq_mul]
    norm_num
  obtain ⟨n, d, hd⟩ := p.exists_primeCompl_mul_eq_of_integer _ he.le
  let b := u * algebraMap (𝓞 K) K d.val
  have hb : a.val * b ^ 2 = algebraMap (𝓞 K) K (n * d.val) := by
    unfold b
    rw [mul_pow, map_mul, ← hd, sq (algebraMap (𝓞 K) K d.val), mul_assoc, mul_assoc]
  have hv : p.valuation K (algebraMap (𝓞 K) K (n * d.val)) = 1 := by
    rw [map_mul, ← hd, map_mul, map_mul, he,
      (valuation_eq_one_iff_notMem (K := K) p).mpr d.property, one_mul, one_mul]
  refine ⟨b, ?_, n * d.val, (valuation_eq_one_iff_notMem (K := K) p).mp hv, hb⟩
  intro h
  rw [← hb, h, zero_pow (by decide), mul_zero, map_zero] at hv
  exact zero_ne_one hv

theorem unramified_square_root : Statements.UnramifiedSquareRoot := by
  intro K L _ _ _ _ p P odd prime lies a ha z hz g hg
  obtain ⟨b, nb, x, nx, h⟩ := even_valuation_scaling p a ha
  let w := z * algebraMap K L b
  have hw : w ^ 2 = algebraMap K L (algebraMap (𝓞 K) K x) := by
    rw [← h, map_mul, map_pow, ← hz, mul_pow]
  have int : IsIntegral ℤ w := by
    apply IsIntegral.of_pow zero_lt_two
    rw [hw]
    exact (RingOfIntegers.isIntegral_coe x).algebraMap
  let y : 𝓞 L := ⟨w, int⟩
  have hy : y ^ 2 = algebraMap (𝓞 K) (𝓞 L) x := RingOfIntegers.ext hw
  have ny : y ∉ P := by
    intro hy'
    apply nx
    rw [Ideal.mem_of_liesOver P p.asIdeal, ← hy, sq]
    exact P.mul_mem_left y hy'
  have two : (2 : 𝓞 L) ∉ P := by
    rw [Ideal.mem_of_liesOver P p.asIdeal, map_ofNat] at odd
    exact odd
  have fixed : g w = w := by
    rcases root_sign hw g with e | e
    · exact e
    have neg : g • y = -y := RingOfIntegers.ext e
    have hi := (Ideal.mem_inertia.mp hg) y
    rw [neg, sub_eq_add_neg, ← neg_add, ← two_mul] at hi
    exact False.elim (ny ((prime.mem_or_mem (P.neg_mem_iff.mp hi)).resolve_left two))
  unfold w at fixed
  rw [map_mul, g.commutes] at fixed
  exact mul_right_cancel₀ ((map_ne_zero (algebraMap K L)).mpr nb) fixed

end B0198.RamifiedCharacters
