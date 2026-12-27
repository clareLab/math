module

public import B0156.Comparison.EndpointTransposition
public import B0156.Reduction.BoundedRatio
public import B0156.Reduction.PathComparison

@[expose] public section

namespace B0156

open Matrix Finset

variable {n : ℕ}

noncomputable def connectedPairs (G F : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) := by
  classical
  exact F.filter fun T => (underlyingGraph G).Reachable T.1 T.2

noncomputable def crossingPairs (G F : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  F \ connectedPairs G F

lemma mem_connectedPairs {G F : Finset (Fin n × Fin n)} {T : Fin n × Fin n} :
    T ∈ connectedPairs G F ↔ T ∈ F ∧ (underlyingGraph G).Reachable T.1 T.2 := by
  classical
  unfold connectedPairs
  exact mem_filter

lemma mem_crossingPairs {G F : Finset (Fin n × Fin n)} {T : Fin n × Fin n} :
    T ∈ crossingPairs G F ↔ T ∈ F ∧ ¬ (underlyingGraph G).Reachable T.1 T.2 := by
  unfold crossingPairs
  rw [mem_sdiff, mem_connectedPairs]
  tauto

lemma connectedPairs_subset (G F : Finset (Fin n × Fin n)) : connectedPairs G F ⊆ F :=
  fun _ hT => (mem_connectedPairs.mp hT).1

lemma crossingPairs_subset (G F : Finset (Fin n × Fin n)) : crossingPairs G F ⊆ F :=
  sdiff_subset

lemma sum_connectedPairs_add_sum_crossingPairs (G F : Finset (Fin n × Fin n))
    (f : Fin n × Fin n → ℝ) :
    ∑ T ∈ connectedPairs G F, f T + ∑ T ∈ crossingPairs G F, f T = ∑ T ∈ F, f T := by
  unfold crossingPairs
  rw [add_comm]
  exact sum_sdiff (connectedPairs_subset G F)

def singletonIndicator (x : Fin n) : Config n → ℂ := fun U => if U = {x} then 1 else 0

lemma insert_eq_singleton_iff_of_notMem {i x : Fin n} {U : Config n} (hi : i ∉ U) :
    insert i U = {x} ↔ i = x ∧ U = ∅ := by
  constructor
  · intro h
    have h1 : i ∈ insert i U := mem_insert_self i U
    rw [h, mem_singleton] at h1
    refine ⟨h1, eq_empty_of_forall_notMem fun y hy => ?_⟩
    have h2 : y ∈ insert i U := mem_insert_of_mem hy
    rw [h, mem_singleton] at h2
    apply hi
    rw [h1, ← h2]
    exact hy
  · rintro ⟨rfl, rfl⟩
    rfl

lemma exchangeEnergy_singletonIndicator (s : Fin n → ℝ) {i j x : Fin n} (hj : j ≠ x) :
    exchangeEnergy s (singletonIndicator x) i j = if i = x then s i ^ 2 else 0 := by
  unfold exchangeEnergy
  have h : ∀ U : Config n, (if i ∉ U ∧ j ∉ U then Complex.normSq ((s i : ℂ) *
      singletonIndicator x (insert i U) - (s j : ℂ) * singletonIndicator x (insert j U))
        else 0) = if U = ∅ then (if i = x then s i ^ 2 else 0) else 0 := by
    intro U
    by_cases hU : i ∉ U ∧ j ∉ U
    · rw [ite_eq_left hU]
      unfold singletonIndicator
      simp only [insert_eq_singleton_iff_of_notMem hU.1, insert_eq_singleton_iff_of_notMem hU.2]
      have hjx : ¬ (j = x ∧ U = ∅) := fun h => hj h.1
      rw [ite_eq_right hjx, mul_zero, sub_zero]
      by_cases hU0 : U = ∅
      · rw [ite_eq_left hU0]
        by_cases hix : i = x
        · rw [ite_eq_left ⟨hix, hU0⟩, ite_eq_left hix, mul_one, Complex.normSq_ofReal]
          ring
        · rw [ite_eq_right fun h => hix h.1, ite_eq_right hix, mul_zero, map_zero]
      · rw [ite_eq_right hU0, ite_eq_right fun h => hU0 h.2, mul_zero, map_zero]
    · rw [ite_eq_right hU, ite_eq_right]
      rintro rfl
      exact hU ⟨by simp, by simp⟩
  rw [sum_congr rfl fun U _ => h U]
  simp

lemma sum_exchangeForm_singletonIndicator {L : Finset (Fin n)} (a b : ℝ)
    {E : Finset (Fin n × Fin n)} (hE : ∀ T ∈ E, T.1 ∈ L ∧ T.2 ∉ L) (u : Fin n × Fin n → ℝ) :
    ∑ x ∈ L, exchangeForm (twoValued L a b) E u (singletonIndicator x) =
      a ^ 2 * ∑ T ∈ E, u T := by
  unfold exchangeForm
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun T hT => ?_
  rw [← mul_sum]
  have h : ∀ x ∈ L, exchangeEnergy (twoValued L a b) (singletonIndicator x) T.1 T.2 =
      if T.1 = x then a ^ 2 else 0 := fun x hx => by
    have hne : T.2 ≠ x := fun h => (hE T hT).2 (by rw [h]; exact hx)
    rw [exchangeEnergy_singletonIndicator _ hne]
    unfold twoValued
    rw [ite_eq_left (hE T hT).1]
  rw [sum_congr rfl h, sum_ite_eq, ite_eq_left (hE T hT).1]
  ring

lemma sum_le_of_simultaneousSparsifier {k : ℕ} {L : Finset (Fin n)} {α β : Fin k → ℝ}
    {E : Finset (Fin n × Fin n)} (hE : ∀ T ∈ E, T.1 ∈ L ∧ T.2 ∉ L) {u w : Fin n × Fin n → ℝ}
    {ε : ℝ} (h : IsSimultaneousSparsifier (fun ν => twoValued L (α ν) (β ν)) E u w ε)
    (ν : Fin k) (hα : 0 < α ν) : ∑ T ∈ E, w T ≤ (1 + ε) * ∑ T ∈ E, u T := by
  have h1 := sum_exchangeForm_singletonIndicator (α ν) (β ν) hE w
  have h2 := sum_exchangeForm_singletonIndicator (α ν) (β ν) hE u
  have h3 : ∑ x ∈ L, exchangeForm (twoValued L (α ν) (β ν)) E w (singletonIndicator x) ≤
      ∑ x ∈ L, (1 + ε) * exchangeForm (twoValued L (α ν) (β ν)) E u (singletonIndicator x) :=
    sum_le_sum fun x _ => (h.2.2 ν (singletonIndicator x)).2
  rw [← mul_sum, h1, h2] at h3
  have ha : 0 < α ν ^ 2 := by positivity
  nlinarith

lemma one_add_pow_four_le {ζ : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ ≤ 1 / 16) :
    ((1 + ζ) ^ 2) ^ 2 ≤ 1 + 5 * ζ := by
  have a : ζ * ζ ≤ ζ * (1 / 16) := mul_le_mul_of_nonneg_left h1 h0
  have b : ζ * ζ * ζ ≤ ζ * ζ * (1 / 16) := mul_le_mul_of_nonneg_left h1 (by positivity)
  have c : ζ * ζ * ζ * ζ ≤ ζ * ζ * ζ * (1 / 16) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  nlinarith

lemma band_upper_bound {ε A Ain Ac B B' A' R X : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hA : A = Ain + Ac) (hAin : 0 ≤ Ain) (hAc : 0 ≤ Ac) (hR : 0 ≤ R) (hX : 0 ≤ X)
    (h1 : A' ≤ (1 + ε / 16) ^ 2 * B' + R * (2 * X)) (h2 : B' ≤ (1 + ε / 8) * B)
    (h3 : B ≤ (1 + ε / 16) ^ 2 * Ac + R * X) :
    A' ≤ (1 + ε / 2) * A + 5 * (R * X) := by
  set γ := (1 + ε / 16) ^ 2 with hγ
  have hγ0 : 0 ≤ γ := by positivity
  have hγ2 : γ ^ 2 ≤ 1 + 5 * (ε / 16) := one_add_pow_four_le (by positivity) (by linarith)
  have hγ1 : γ ≤ 2 := by nlinarith
  have hb : 0 ≤ 1 + ε / 8 := by linarith
  have s1 : γ * B' ≤ γ * ((1 + ε / 8) * B) := mul_le_mul_of_nonneg_left h2 hγ0
  have s2 : γ * (1 + ε / 8) * B ≤ γ * (1 + ε / 8) * (γ * Ac + R * X) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have s3 : γ * (1 + ε / 8) * (γ * Ac) ≤ (1 + ε / 2) * Ac := by
    have e : γ * (1 + ε / 8) * (γ * Ac) = γ ^ 2 * (1 + ε / 8) * Ac := by ring
    rw [e]
    have : γ ^ 2 * (1 + ε / 8) ≤ 1 + ε / 2 := by
      have := mul_le_mul_of_nonneg_right hγ2 hb
      nlinarith
    exact mul_le_mul_of_nonneg_right this hAc
  have s4 : γ * (1 + ε / 8) * (R * X) ≤ 3 * (R * X) := by
    have : γ * (1 + ε / 8) ≤ 3 := by nlinarith
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have s5 : (1 + ε / 2) * Ac ≤ (1 + ε / 2) * A := by
    rw [hA]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith

lemma band_lower_bound {ε A Ain Ac B B' A' R X Y : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hA : A = Ain + Ac) (hAin : Ain ≤ Y) (hAc : 0 ≤ Ac) (hR : 0 ≤ R) (hX : 0 ≤ X)
    (h1 : B' ≤ (1 + ε / 16) ^ 2 * A' + R * (2 * X)) (h2 : (1 - ε / 8) * B ≤ B')
    (h3 : Ac ≤ (1 + ε / 16) ^ 2 * B + R * X) (hAin0 : 0 ≤ Ain) :
    (1 - ε / 2) * A ≤ A' + Y + 3 * (R * X) := by
  set γ := (1 + ε / 16) ^ 2 with hγ
  have hγ1 : 1 ≤ γ := one_le_pow₀ (by linarith)
  have hγ2 : γ ^ 2 ≤ 1 + 5 * (ε / 16) := one_add_pow_four_le (by positivity) (by linarith)
  have hγ0 : 0 < γ := by linarith
  have hb : 0 ≤ 1 - ε / 8 := by linarith
  have s1 : (1 - ε / 8) * Ac ≤ (1 - ε / 8) * (γ * B + R * X) :=
    mul_le_mul_of_nonneg_left h3 hb
  have s2 : (1 - ε / 8) * (γ * B) ≤ γ * B' := by
    have := mul_le_mul_of_nonneg_left h2 hγ0.le
    nlinarith
  have s3 : γ * B' ≤ γ * (γ * A' + R * (2 * X)) := mul_le_mul_of_nonneg_left h1 hγ0.le
  have s4 : (1 - ε / 2) * γ ^ 2 ≤ 1 - ε / 8 := by
    nlinarith [mul_le_mul_of_nonneg_left hγ2 (by linarith : (0 : ℝ) ≤ 1 - ε / 2)]
  have s5 : γ ^ 2 * ((1 - ε / 2) * Ac) ≤ γ ^ 2 * (A' + 3 * (R * X)) := by
    have hRX : 0 ≤ R * X := mul_nonneg hR hX
    have t1 : γ ^ 2 * ((1 - ε / 2) * Ac) ≤ (1 - ε / 8) * Ac := by
      have := mul_le_mul_of_nonneg_right s4 hAc
      nlinarith
    have t2 : (1 - ε / 8) * (R * X) ≤ γ ^ 2 * (R * X) := by
      have : 1 - ε / 8 ≤ γ ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this hRX
    have t3 : γ * (R * (2 * X)) ≤ γ ^ 2 * (2 * (R * X)) := by
      have : γ ≤ γ ^ 2 := by nlinarith
      have e : γ * (R * (2 * X)) = γ * (2 * (R * X)) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right this (by positivity)
    nlinarith
  have s6 : (1 - ε / 2) * Ac ≤ A' + 3 * (R * X) :=
    le_of_mul_le_mul_left s5 (by positivity)
  have s7 : (1 - ε / 2) * Ain ≤ Y := by nlinarith
  rw [hA]
  nlinarith

end B0156
