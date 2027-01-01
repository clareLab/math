module

public import B0198.RamifiedCharacters.Defs
import B0198.Arithmetic.Valuations
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

namespace B0199.Moment.Means

open B0198.Arithmetic NumberField WithZero IsDedekindDomain.HeightOneSpectrum

variable {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]

theorem divisible_valuation_scaling (n : ℕ) (q : PrimeIdeal K) (a : Kˣ) (ha : (n : ℤ) ∣ ord q a)
    (hn : n ≠ 0) : ∃ b : K, b ≠ 0 ∧ ∃ x : 𝓞 K, x ∉ q.asIdeal ∧
      a.val * b ^ n = algebraMap (𝓞 K) K x := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨u, hu⟩ := q.valuation_surjective K (exp k)
  have he : q.valuation K (a.val * u ^ n) = 1 := by
    rw [map_mul, map_pow, hu, ord_valuation, hk, ← exp_nsmul, ← exp_add, exp_eq_one,
      Int.nsmul_eq_mul]
    ring
  obtain ⟨x, e, he'⟩ := q.exists_primeCompl_mul_eq_of_integer _ he.le
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  simp only [Nat.succ_eq_add_one] at he he' hn ⊢
  let b := u * algebraMap (𝓞 K) K e.val
  have hb : a.val * b ^ (n' + 1) = algebraMap (𝓞 K) K (x * e.val ^ (n' + 1 - 1)) := by
    unfold b
    rw [Nat.add_sub_cancel, map_mul, map_pow, ← he']
    ring
  have hE : q.valuation K (algebraMap (𝓞 K) K e.val) = 1 :=
    (valuation_eq_one_iff_notMem (K := K) q).mpr e.property
  have hX : q.valuation K (algebraMap (𝓞 K) K x) = 1 := by
    rw [← he', map_mul, he, one_mul, hE]
  have hv : q.valuation K (algebraMap (𝓞 K) K (x * e.val ^ (n' + 1 - 1))) = 1 := by
    simp only [map_mul, map_pow, hX, hE, one_pow, one_mul]
  refine ⟨b, ?_, x * e.val ^ (n' + 1 - 1), (valuation_eq_one_iff_notMem (K := K) q).mp hv,
    hb⟩
  intro h
  rw [← hb, h, zero_pow hn, mul_zero, map_zero] at hv
  exact zero_ne_one hv

theorem mem_of_root_sub_one {P : Ideal (𝓞 L)} (p : ℕ) (w : 𝓞 L) (hw : w ^ p = 1) (hw1 : w ≠ 1)
    (hwP : w - 1 ∈ P) : (p : 𝓞 L) ∈ P := by
  have hgeom : ∑ i ∈ Finset.range p, w ^ i = 0 := by
    have h := geom_sum_mul w p
    rw [hw, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hw1)
  have hsub : ∀ i, w ^ i - 1 ∈ P := by
    intro i
    obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow w 1 i
    rw [one_pow] at hc
    rw [hc]
    exact P.mul_mem_right c hwP
  have hsum : ∑ i ∈ Finset.range p, (w ^ i - 1) ∈ P := P.sum_mem fun i _ => hsub i
  rw [Finset.sum_sub_distrib, hgeom, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, zero_sub] at hsum
  exact P.neg_mem_iff.mp hsum

theorem unramified_root (p : ℕ) (hp : 1 < p) (q : PrimeIdeal K) (P : Ideal (𝓞 L))
    (hpq : (p : 𝓞 K) ∉ q.asIdeal) (hP : P.IsPrime) (hlies : P.LiesOver q.asIdeal) (ζ : L)
    (hζ : IsPrimitiveRoot ζ p) (a : Kˣ) (ha : (p : ℤ) ∣ ord q a) (z : L)
    (hz : z ^ p = algebraMap K L a.val) : ∀ g ∈ P.inertia Gal(L/K), g z = z := by
  intro g hg
  have hp0 : p ≠ 0 := by omega
  obtain ⟨b, nb, x, nx, h⟩ := divisible_valuation_scaling p q a (by exact_mod_cast ha) hp0
  let w := z * algebraMap K L b
  have hw : w ^ p = algebraMap K L (algebraMap (𝓞 K) K x) := by
    rw [← h, map_mul, map_pow, ← hz, mul_pow]
  have int : IsIntegral ℤ w := by
    apply IsIntegral.of_pow (Nat.pos_of_ne_zero hp0)
    rw [hw]
    exact (RingOfIntegers.isIntegral_coe x).algebraMap
  let y : 𝓞 L := ⟨w, int⟩
  have hy : y ^ p = algebraMap (𝓞 K) (𝓞 L) x := RingOfIntegers.ext hw
  have ny : y ∉ P := by
    intro hy'
    apply nx
    rw [Ideal.mem_of_liesOver P q.asIdeal, ← hy, ← Nat.succ_pred_eq_of_ne_zero hp0, pow_succ]
    exact P.mul_mem_left _ hy'
  have hw0 : w ≠ 0 := by
    intro h0
    apply nx
    have h1 : algebraMap K L (algebraMap (𝓞 K) K x) = 0 := by rw [← hw, h0, zero_pow hp0]
    have h2 : algebraMap (𝓞 K) K x = 0 :=
      (map_eq_zero_iff _ (algebraMap K L).injective).mp h1
    have h3 : x = 0 := (map_eq_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mp h2
    rw [h3]
    exact q.asIdeal.zero_mem
  have : NeZero p := ⟨hp0⟩
  have hgw : (g w) ^ p = w ^ p := by
    rw [← map_pow, hw, g.commutes]
  have hratio : (g w / w) ^ p = 1 := by
    rw [div_pow, hgw, div_self (pow_ne_zero _ hw0)]
  obtain ⟨k, _, hk⟩ := hζ.eq_pow_of_pow_eq_one hratio
  have hgw' : g w = ζ ^ k * w := by
    rw [hk, div_mul_cancel₀ _ hw0]
  have hζint : IsIntegral ℤ (ζ ^ k) := by
    apply IsIntegral.of_pow (Nat.pos_of_ne_zero hp0)
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    exact isIntegral_one
  let u : 𝓞 L := ⟨ζ ^ k, hζint⟩
  have hu : u ^ p = 1 := RingOfIntegers.ext (by
    change (ζ ^ k) ^ p = 1
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow])
  have hgy : g • y = u * y := RingOfIntegers.ext hgw'
  have hi := (Ideal.mem_inertia.mp hg) y
  rw [hgy, ← sub_one_mul] at hi
  have huP : u - 1 ∈ P := (hP.mem_or_mem hi).resolve_right ny
  by_cases hu1 : u = 1
  · have hk1 : ζ ^ k = 1 := congrArg Subtype.val hu1
    rw [hk1, one_mul] at hgw'
    change g (z * algebraMap K L b) = z * algebraMap K L b at hgw'
    rw [map_mul, g.commutes] at hgw'
    exact mul_right_cancel₀ ((map_ne_zero (algebraMap K L)).mpr nb) hgw'
  · exfalso
    have hpP := mem_of_root_sub_one p u hu hu1 huP
    apply hpq
    rw [Ideal.mem_of_liesOver P q.asIdeal, map_natCast]
    exact hpP

end B0199.Moment.Means
