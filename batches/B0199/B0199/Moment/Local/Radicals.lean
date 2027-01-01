module

public import B0199.Moment.Local.TameCup
public import B0198.RamifiedCharacters.Arithmetic.RadicalKernel
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField

section Roots

variable {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]

theorem pos_of_not_mem (q : PrimeIdeal K) {n : ℕ} (hn : (n : 𝓞 K) ∉ q.asIdeal) : 0 < n :=
  Nat.pos_of_ne_zero (by rintro rfl; exact hn (by simp))

theorem root_of_unity_integral {n : ℕ} (hn : 0 < n) {c : L} (hc : c ^ n = 1) :
    IsIntegral ℤ c :=
  IsIntegral.of_pow hn (by rw [hc]; exact isIntegral_one)

theorem root_of_unity_eq_one (q : PrimeIdeal K) (P : Ideal (𝓞 L)) (lies : P.LiesOver q.asIdeal)
    {n : ℕ} (hn : (n : 𝓞 K) ∉ q.asIdeal) (c : 𝓞 L) (hc : c ^ n = 1) (h1 : c - 1 ∈ P) :
    c = 1 := by
  by_contra ne
  have n0 := pos_of_not_mem q hn
  have fin : IsOfFinOrder c := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, n0, hc⟩
  have d1 : 1 < orderOf c := by
    have := fin.orderOf_pos
    rcases Nat.lt_or_ge 1 (orderOf c) with h | h
    · exact h
    · exact absurd (orderOf_eq_one_iff.mp (by omega)) ne
  have prim := IsPrimitiveRoot.orderOf c
  have hc1 : Ideal.Quotient.mk P c = 1 := by
    rw [← map_one (Ideal.Quotient.mk P), Ideal.Quotient.eq]
    exact h1
  have hsum := congrArg (Ideal.Quotient.mk P) (prim.geom_sum_eq_zero d1)
  rw [map_sum, map_zero] at hsum
  simp only [map_pow, hc1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one] at hsum
  have hd : ((orderOf c : ℕ) : 𝓞 L) ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact hsum
  obtain ⟨e, he⟩ := orderOf_dvd_of_pow_eq_one hc
  apply hn
  rw [Ideal.mem_of_liesOver P q.asIdeal, map_natCast, he, Nat.cast_mul]
  exact P.mul_mem_right _ hd

theorem unramified_radical (q : PrimeIdeal K) (P : Ideal (𝓞 L)) (prime : P.IsPrime)
    (lies : P.LiesOver q.asIdeal) {n : ℕ} (hn : (n : 𝓞 K) ∉ q.asIdeal) (a : Kˣ)
    (ha : (n : ℤ) ∣ ord q a) (z : L) (hz : z ^ n = algebraMap K L a.val)
    (g : Gal(L/K)) (hg : g ∈ P.inertia Gal(L/K)) : g z = z := by
  have n0 := pos_of_not_mem q hn
  obtain ⟨b, nb, x, nx, h⟩ := valuation_scaling q n0 a ha
  set w := z * algebraMap K L b with hwdef
  have hw : w ^ n = algebraMap K L (algebraMap (𝓞 K) K x) := by
    rw [← h, map_mul, map_pow, ← hz, mul_pow]
  have int : IsIntegral ℤ w := by
    apply IsIntegral.of_pow n0
    rw [hw]
    exact (RingOfIntegers.isIntegral_coe x).algebraMap
  let y : 𝓞 L := ⟨w, int⟩
  have hy : y ^ n = algebraMap (𝓞 K) (𝓞 L) x := RingOfIntegers.ext hw
  have ny : y ∉ P := by
    intro hy'
    apply nx
    rw [Ideal.mem_of_liesOver P q.asIdeal, ← hy]
    exact P.pow_mem_of_mem hy' n n0
  have w0 : w ≠ 0 := by
    intro e
    apply ny
    have : y = 0 := RingOfIntegers.ext e
    rw [this]
    exact P.zero_mem
  have gw : (g w) ^ n = w ^ n := by
    rw [← map_pow, hw, g.commutes]
  set ξ := g w / w with hξ
  have ξn : ξ ^ n = 1 := by
    rw [hξ, div_pow, gw, div_self (pow_ne_zero n w0)]
  let η : 𝓞 L := ⟨ξ, root_of_unity_integral n0 ξn⟩
  have ηn : η ^ n = 1 := RingOfIntegers.ext ξn
  have hgy : g • y - y = (η - 1) * y := by
    apply RingOfIntegers.ext
    change g w - w = (ξ - 1) * w
    rw [hξ]
    field_simp
  have hmem : (η - 1) * y ∈ P := by
    rw [← hgy]
    exact (Ideal.mem_inertia.mp hg) y
  have hη : η - 1 ∈ P := (prime.mem_or_mem hmem).resolve_right ny
  have e1 : ξ = 1 := congrArg (fun t : 𝓞 L => (t : L)) (root_of_unity_eq_one q P lies hn η ηn hη)
  have fixed : g w = w := by
    rw [hξ, div_eq_one_iff_eq w0] at e1
    exact e1
  rw [hwdef, map_mul, g.commutes] at fixed
  exact mul_right_cancel₀ ((map_ne_zero (algebraMap K L)).mpr nb) fixed

theorem inertia_fixes_roots_of_unity (q : PrimeIdeal K) (P : Ideal (𝓞 L)) (prime : P.IsPrime)
    (lies : P.LiesOver q.asIdeal) {n : ℕ} (hn : (n : 𝓞 K) ∉ q.asIdeal) (ξ : L)
    (hξ : ξ ^ n = 1) (g : Gal(L/K)) (hg : g ∈ P.inertia Gal(L/K)) : g ξ = ξ :=
  unramified_radical q P prime lies hn 1 (by simp [ord]) ξ (by simpa using hξ) g hg

theorem frobenius_root_of_unity (q : PrimeIdeal K) (P : Ideal (𝓞 L))
    (lies : P.LiesOver q.asIdeal) {n : ℕ} (hn : (n : 𝓞 K) ∉ q.asIdeal) (φ : Gal(L/K))
    (hφ : ∀ x : 𝓞 L, φ • x - x ^ Nat.card (𝓞 K ⧸ q.asIdeal) ∈ P) (ξ : L) (hξ : ξ ^ n = 1) :
    φ ξ = ξ ^ Nat.card (𝓞 K ⧸ q.asIdeal) := by
  have n0 := pos_of_not_mem q hn
  set N := Nat.card (𝓞 K ⧸ q.asIdeal)
  let a : 𝓞 L := ⟨ξ, root_of_unity_integral n0 hξ⟩
  have ha : a ^ n = 1 := RingOfIntegers.ext hξ
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hinv : a ^ N * a ^ (m * N) = 1 := by
    rw [← pow_add, show N + m * N = n * N by rw [hm]; ring, pow_mul, ha, one_pow]
  set c := (φ • a) * a ^ (m * N) with hc
  have hcn : c ^ n = 1 := by
    rw [hc, mul_pow, ← smul_pow', ha, smul_one, one_mul, ← pow_mul, mul_comm, pow_mul, ha,
      one_pow]
  have hc1 : c - 1 ∈ P := by
    have e : c - 1 = (φ • a - a ^ N) * a ^ (m * N) := by
      rw [hc, sub_mul, hinv]
    rw [e]
    exact P.mul_mem_right _ (hφ a)
  have e1 := root_of_unity_eq_one q P lies hn c hcn hc1
  have : φ • a = a ^ N := by
    calc φ • a = φ • a * (a ^ N * a ^ (m * N)) := by rw [hinv, mul_one]
      _ = c * a ^ N := by rw [hc]; ring
      _ = a ^ N := by rw [e1, one_mul]
  exact congrArg (fun t : 𝓞 L => (t : L)) this

theorem card_eq_absNorm (q : PrimeIdeal K) :
    Nat.card (𝓞 K ⧸ q.asIdeal) = Ideal.absNorm q.asIdeal := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]

theorem prime_pow_not_mem (q : PrimeIdeal K) {p : ℕ} (hq : (p : 𝓞 K) ∉ q.asIdeal) (k : ℕ) :
    ((p ^ k : ℕ) : 𝓞 K) ∉ q.asIdeal := by
  rw [Nat.cast_pow]
  exact fun h => hq (q.isPrime.mem_of_pow_mem k h)

theorem card_pow_sub_one_not_mem (q : PrimeIdeal K) {k : ℕ} (hk : 0 < k) :
    ((Nat.card (𝓞 K ⧸ q.asIdeal) ^ k - 1 : ℕ) : 𝓞 K) ∉ q.asIdeal := by
  have : Finite (𝓞 K ⧸ q.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient q.ne_bot
  have : Fintype (𝓞 K ⧸ q.asIdeal) := Fintype.ofFinite _
  have : q.asIdeal.IsPrime := q.isPrime
  have hN : ((Nat.card (𝓞 K ⧸ q.asIdeal) : ℕ) : 𝓞 K ⧸ q.asIdeal) = 0 := by
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_card_eq_zero _
  have h1 : 1 ≤ Nat.card (𝓞 K ⧸ q.asIdeal) ^ k :=
    Nat.one_le_pow _ _ (Nat.card_pos (α := 𝓞 K ⧸ q.asIdeal))
  intro h
  have h' : Ideal.Quotient.mk q.asIdeal
      ((Nat.card (𝓞 K ⧸ q.asIdeal) ^ k - 1 : ℕ) : 𝓞 K) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr h
  rw [map_natCast, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one, hN, zero_pow hk.ne', zero_sub,
    neg_eq_zero] at h'
  exact one_ne_zero h'

end Roots

end B0199.Moment.Local
