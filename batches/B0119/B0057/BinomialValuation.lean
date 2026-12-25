module

public import B0057.PadicDegree
public import B0057.CubeExpansion
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.RingTheory.Int.Basic

@[expose] public section

namespace B0057

open Finset Function Statements

theorem sub_one_mul_add_one_le_pow {p : ℕ} (hp : 1 ≤ p) (v : ℕ) : (p - 1) * v + 1 ≤ p ^ v := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction v with
  | zero => simp
  | succ v ih =>
    rw [pow_succ]
    have h1 : 1 ≤ (q + 1) ^ v := Nat.one_le_pow _ _ (by omega)
    nlinarith

theorem choose_bound_of_le {q a b v w c : ℕ} (hv : q * v + 1 ≤ a + 1)
    (hc : c ≤ (b + 1) + (v + w) * q) : c ≤ q * w + (a + 1) * (b + 1) := by
  nlinarith

theorem choose_bound_of_lt {q a b v j c : ℕ} (hq : 1 ≤ q) (hv : q * v + 1 ≤ a + 1)
    (hjv : j < v) (hc : c ≤ (b + 1) + j * q) : c < (a + 1) * (b + 1) := by
  have : j * q < v * q := Nat.mul_lt_mul_of_pos_right hjv hq
  nlinarith

variable {p : ℕ} [hp : Fact p.Prime] {V : Type*} [AddCommGroup V]

theorem exists_pow_dvd_choose {s : ℕ} {R : V → ℤ} (hR : HasPadicDegree p s R) (hs : 1 ≤ s)
    {D : ℕ} (h : Fin D → V) (A : Finset (Fin D)) (x : V) {l : ℕ} (hl : 1 ≤ l) :
    ∃ k : ℕ, (p : ℤ) ^ k ∣ Ring.choose (mixedDiff R h A x) l ∧
      A.card ≤ (p - 1) * k + l * s := by
  classical
  have hp2 := hp.out.two_le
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
  have hbern := sub_one_mul_add_one_le_pow (show 1 ≤ p by omega) v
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
    refine ⟨w, ?_, choose_bound_of_le hqv hj₀⟩
    have hdl : (p : ℤ) ^ (v + w) ∣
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
  · rw [not_le] at hvj
    exact ⟨0, by simp, by simpa using (choose_bound_of_lt (show 1 ≤ q by omega) hqv hvj hj₀).le⟩

variable {L : ℕ}

theorem exists_pow_dvd_binomialProduct {D : ℕ} {R : Fin L → V → ℤ} {s m : Fin L → ℕ}
    (hR : ∀ i, HasPadicDegree p (s i) (R i)) (hs : ∀ i, 1 ≤ s i) (h : Fin D → V) (x : V)
    {l : Fin L → Finset (Fin D) → ℕ} (hl : l ∈ multiIndices L D m)
    (hcov : supportUnion l = univ) :
    ∃ K : ℕ, (p : ℤ) ^ K ∣ binomialProduct R h x l ∧ D ≤ (p - 1) * K + ∑ i, m i * s i := by
  classical
  have hlm := mem_multiIndices.1 hl
  have hfac : ∀ i A, ∃ k : ℕ, (l i A = 0 → k = 0) ∧ (l i A ≠ 0 →
      (p : ℤ) ^ k ∣ Ring.choose (mixedDiff (R i) h A x) (l i A) ∧
      A.card ≤ (p - 1) * k + l i A * s i) := by
    intro i A
    by_cases h0 : l i A = 0
    · exact ⟨0, fun _ => rfl, fun h' => absurd h0 h'⟩
    · obtain ⟨k, hk⟩ := exists_pow_dvd_choose (hR i) (hs i) h A x (Nat.one_le_iff_ne_zero.2 h0)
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
      exact (hk i A h0).2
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
  refine hcover.trans ?_
  rw [← hsumR]
  exact sum_le_sum fun i _ => sum_le_sum fun A _ => hterm i A

theorem hasPadicDegree_prod_choose {R : Fin L → V → ℤ} {s m : Fin L → ℕ}
    (hR : ∀ i, HasPadicDegree p (s i) (R i)) (hs : ∀ i, 1 ≤ s i) :
    HasPadicDegree p (∑ i, m i * s i) (fun y => ∏ i, Ring.choose (R i y) (m i)) := by
  intro j t h x ht
  rw [cubeDiff_prod_choose]
  refine dvd_sum fun l hl => ?_
  obtain ⟨hl, hcov⟩ := mem_filter.1 hl
  obtain ⟨K, hK, hKt⟩ := exists_pow_dvd_binomialProduct hR hs h x hl hcov
  have hp2 := hp.out.two_le
  have hjK : j + 1 ≤ K := by
    by_contra hlt
    rw [not_le] at hlt
    have : (p - 1) * K ≤ (p - 1) * j := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  exact (pow_dvd_pow _ hjK).trans hK

end B0057
