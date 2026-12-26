module

public import B0055.PadicDegree
public import B0055.CubeExpansion
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.RingTheory.Int.Basic

@[expose] public section

namespace B0055

open Finset Function Statements

variable {p : ℕ} [hp : Fact p.Prime] {V : Type*} [AddCommGroup V]

theorem exists_pow_dvd_choose {s : ℕ} {R : V → ℤ} (hR : HasPadicDegree p s R) (hs : 1 ≤ s)
    {D : ℕ} (h : Fin D → V) (A : Finset (Fin D)) (x : V) {l : ℕ} (hl : 1 ≤ l)
    (hε : 2 ≤ s ∨ l < p) :
    ∃ k : ℕ, (p : ℤ) ^ k ∣ Ring.choose (mixedDiff R h A x) l ∧ A.card ≤ (p - 1) * k + l * s ∧
      (A.card = (p - 1) * k + l * s → l = 1 ∧ A.Nonempty) := by
  have hchoose_le : ∀ {q a b v w c : ℕ}, q * v + 1 ≤ a + 1 → c ≤ (b + 1) + (v + w) * q →
      c ≤ q * w + (a + 1) * (b + 1) ∧
        (c = q * w + (a + 1) * (b + 1) → a * b = 0 ∧ q * v = a) := by
    intro q a b v w c hv hc
    constructor
    · nlinarith
    · intro hceq
      constructor
      · nlinarith
      · nlinarith
  have hchoose_lt : ∀ {q a b v j c : ℕ}, 1 ≤ q → q * v + 1 ≤ a + 1 → j < v →
      c ≤ (b + 1) + j * q → c < (a + 1) * (b + 1) := by
    intro q a b v j c hq hv hjv hc
    have : j * q < v * q := Nat.mul_lt_mul_of_pos_right hjv hq
    nlinarith
  classical
  have hp2 := hp.out.two_le
  rcases A.eq_empty_or_nonempty with rfl | hA
  · refine ⟨0, by simp, by simp, fun h0 => ?_⟩
    simp only [card_empty, mul_zero, zero_add] at h0
    nlinarith
  have hex : ∃ j : ℕ, A.card ≤ s + j * (p - 1) :=
    ⟨A.card, by have : 1 ≤ p - 1 := by omega
                nlinarith⟩
  obtain ⟨j₀, hj₀, hdvd⟩ : ∃ j₀, A.card ≤ s + j₀ * (p - 1) ∧
      (p : ℤ) ^ j₀ ∣ mixedDiff R h A x := by
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · rw [h0, pow_zero]
      exact one_dvd _
    · have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      rw [not_le] at hmin
      have := hR (Nat.find hex - 1) A.card (h ∘ (A.orderEmbOfFin rfl)) x hmin
      rwa [Nat.sub_add_cancel h0, cubeDiff_eq_mixedDiff,
        show h ∘ (A.orderEmbOfFin rfl) = h ∘ (A.orderEmbOfFin rfl).toEmbedding from rfl,
        mixedDiff_map, map_orderEmbOfFin_univ] at this
  obtain ⟨v, u, hu, hlu⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (show l ≠ 0 by omega) p hp.out.one_lt.ne'
  have hu1 : 1 ≤ u := Nat.pos_of_ne_zero (by rintro rfl; simp at hlu; omega)
  have hbern : (p - 1) * v + 1 ≤ p ^ v := by
    have hb : 1 + v * (p - 1) ≤ (1 + (p - 1)) ^ v :=
      one_add_le_pow_of_two_add_nonneg (Nat.zero_le _) v
    rw [show 1 + (p - 1) = p by omega] at hb
    linarith
  have hpv : p ^ v ≤ l := hlu ▸ Nat.le_mul_of_pos_right _ hu1
  have hmul : (l : ℤ) * Ring.choose (mixedDiff R h A x) l =
      mixedDiff R h A x * Ring.choose (mixedDiff R h A x - 1) (l - 1) := by
    have := Ring.choose_smul_choose (mixedDiff R h A x) hl
    rw [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right] at this
    rw [this]
    norm_num
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  obtain ⟨a, rfl⟩ : ∃ a, l = a + 1 := ⟨l - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, s = b + 1 := ⟨s - 1, by omega⟩
  have hqv : q * v + 1 ≤ a + 1 := by
    have : (p - 1) * v + 1 ≤ a + 1 := hbern.trans hpv
    rwa [hq, Nat.add_sub_cancel] at this
  rw [hq, Nat.add_sub_cancel] at hj₀ ⊢
  by_cases hvj : v ≤ j₀
  · obtain ⟨w, hw⟩ : ∃ w, j₀ = v + w := ⟨j₀ - v, by omega⟩
    rw [hw] at hj₀
    obtain ⟨hle, heq⟩ := hchoose_le hqv hj₀
    refine ⟨w, ?_, hle, fun hc => ?_⟩
    · have hdl : (p : ℤ) ^ (v + w) ∣
          ((a + 1 : ℕ) : ℤ) * Ring.choose (mixedDiff R h A x) (a + 1) := by
        rw [hmul, ← hw]
        exact Dvd.dvd.mul_right hdvd _
      have hl' : ((a + 1 : ℕ) : ℤ) = (p : ℤ) ^ v * u := by rw [hlu]; push_cast; ring
      rw [hl', mul_assoc, pow_add] at hdl
      have hdl' := (mul_dvd_mul_iff_left (pow_ne_zero v (by exact_mod_cast hp.out.ne_zero :
        (p : ℤ) ≠ 0))).1 hdl
      rw [← hq]
      exact (Nat.prime_iff_prime_int.mp hp.out).pow_dvd_of_dvd_mul_left w
        (by exact_mod_cast hu) hdl'
    · obtain ⟨hab, hqva⟩ := heq hc
      refine ⟨?_, hA⟩
      rcases Nat.mul_eq_zero.1 hab with h0 | h0
      · rw [h0]
      · rcases hε with h2 | hlp
        · omega
        · have hv0 : v = 0 := by
            by_contra hv0
            have : p ≤ p ^ v := Nat.le_self_pow hv0 p
            omega
          rw [hv0, mul_zero] at hqva
          omega
  · rw [not_le] at hvj
    have hlt := hchoose_lt (show 1 ≤ q by omega) hqv hvj hj₀
    refine ⟨0, by simp, by simpa using hlt.le, fun hc => ?_⟩
    simp only [mul_zero, zero_add] at hc
    omega

variable {L : ℕ}

theorem exists_pow_dvd_binomialProduct {D : ℕ} {R : Fin L → V → ℤ} {s m : Fin L → ℕ}
    (hR : ∀ i, HasPadicDegree p (s i) (R i)) (hs : ∀ i, 1 ≤ s i)
    (hε : ∀ i, 2 ≤ s i ∨ m i < p) (h : Fin D → V) (x : V) {l : Fin L → Finset (Fin D) → ℕ}
    (hl : l ∈ multiIndices L D m) (hcov : supportUnion l = univ) :
    ∃ K : ℕ, (p : ℤ) ^ K ∣ binomialProduct R h x l ∧ D ≤ (p - 1) * K + ∑ i, m i * s i ∧
      (D = (p - 1) * K + ∑ i, m i * s i →
        (∀ i A, l i A ≠ 0 → l i A = 1 ∧ A.Nonempty ∧ ∃ k, A.card = (p - 1) * k + s i) ∧
        ∑ i, ∑ A, (if l i A ≠ 0 then A.card else 0) = D) := by
  classical
  have hlm := mem_multiIndices.1 hl
  have hfac : ∀ i A, ∃ k : ℕ, (l i A = 0 → k = 0) ∧ (l i A ≠ 0 →
      (p : ℤ) ^ k ∣ Ring.choose (mixedDiff (R i) h A x) (l i A) ∧
      A.card ≤ (p - 1) * k + l i A * s i ∧
      (A.card = (p - 1) * k + l i A * s i → l i A = 1 ∧ A.Nonempty)) := by
    intro i A
    by_cases h0 : l i A = 0
    · exact ⟨0, fun _ => rfl, fun h' => absurd h0 h'⟩
    · have hle : l i A ≤ m i := by
        rw [← hlm i]
        exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ A)
      obtain ⟨k, hk⟩ := exists_pow_dvd_choose (hR i) (hs i) h A x (Nat.one_le_iff_ne_zero.2 h0)
        ((hε i).imp_right fun hm => lt_of_le_of_lt hle hm)
      exact ⟨k, fun h' => absurd h' h0, fun _ => hk⟩
  choose k hk0 hk using hfac
  refine ⟨∑ i, ∑ A, k i A, ?_, ?_⟩
  · rw [binomialProduct, ← prod_pow_eq_pow_sum]
    refine prod_dvd_prod_of_dvd _ _ fun i _ => ?_
    rw [← prod_pow_eq_pow_sum]
    refine prod_dvd_prod_of_dvd _ _ fun A _ => ?_
    by_cases h0 : l i A = 0
    · simp [h0, hk0 i A h0]
    · exact (hk i A h0).1
  have hterm : ∀ i A, (if l i A ≠ 0 then A.card else 0) ≤ (p - 1) * k i A + l i A * s i := by
    intro i A
    by_cases h0 : l i A = 0
    · simp [h0]
    · simp only [ne_eq, h0, not_false_eq_true, ↓reduceIte]
      exact (hk i A h0).2.1
  have hsumR : ∑ i, ∑ A, ((p - 1) * k i A + l i A * s i) = (p - 1) * ∑ i, ∑ A, k i A +
      ∑ i, m i * s i := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_add_distrib, mul_sum, ← sum_mul, hlm i]
  have hcover : D ≤ ∑ i, ∑ A, (if l i A ≠ 0 then A.card else 0) := by
    let Q := (univ : Finset (Fin L × Finset (Fin D))).filter fun q => l q.1 q.2 ≠ 0
    have hU : Q.biUnion Prod.snd = univ := by
      rw [eq_univ_iff_forall]
      intro j
      have hj : j ∈ supportUnion l := by rw [hcov]; exact mem_univ j
      obtain ⟨-, i, A, hjA, hA⟩ := mem_filter.1 hj
      exact mem_biUnion.2 ⟨(i, A), mem_filter.2 ⟨mem_univ _, hA⟩, hjA⟩
    have h1 := card_biUnion_le (s := Q) (t := Prod.snd)
    rw [hU, card_univ, Fintype.card_fin, sum_filter, ← univ_product_univ, sum_product] at h1
    exact h1
  have hle : ∑ i, ∑ A, (if l i A ≠ 0 then A.card else 0) ≤
      (p - 1) * ∑ i, ∑ A, k i A + ∑ i, m i * s i := by
    rw [← hsumR]
    exact sum_le_sum fun i _ => sum_le_sum fun A _ => hterm i A
  refine ⟨hcover.trans hle, fun hD => ?_⟩
  have heq : ∑ i, ∑ A, (if l i A ≠ 0 then A.card else 0) =
      ∑ i, ∑ A, ((p - 1) * k i A + l i A * s i) := by
    rw [hsumR]
    omega
  have hall := (sum_eq_sum_iff_of_le fun i _ => sum_le_sum fun A _ => hterm i A).1 heq
  refine ⟨fun i A h0 => ?_, by omega⟩
  have hiA := (sum_eq_sum_iff_of_le fun A _ => hterm i A).1 (hall i (mem_univ i)) A (mem_univ A)
  simp only [ne_eq, h0, not_false_eq_true, ↓reduceIte] at hiA
  obtain ⟨h1, h2⟩ := (hk i A h0).2.2 hiA
  refine ⟨h1, h2, k i A, ?_⟩
  rw [hiA, h1, one_mul]

theorem hasPadicDegree_prod_choose {R : Fin L → V → ℤ} {s m : Fin L → ℕ}
    (hR : ∀ i, HasPadicDegree p (s i) (R i)) (hs : ∀ i, 1 ≤ s i)
    (hε : ∀ i, 2 ≤ s i ∨ m i < p) :
    HasPadicDegree p (∑ i, m i * s i) (fun y => ∏ i, Ring.choose (R i y) (m i)) := by
  intro j t h x ht
  rw [cubeDiff_prod_choose]
  refine dvd_sum fun l hl => ?_
  obtain ⟨hl, hcov⟩ := mem_filter.1 hl
  obtain ⟨K, hK, hKt, -⟩ := exists_pow_dvd_binomialProduct hR hs hε h x hl hcov
  have hp2 := hp.out.two_le
  have hjK : j + 1 ≤ K := by
    by_contra hlt
    rw [not_le] at hlt
    have : (p - 1) * K ≤ (p - 1) * j := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  exact (pow_dvd_pow _ hjK).trans hK

end B0055
