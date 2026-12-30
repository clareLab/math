module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

@[expose] public noncomputable section

namespace B0194

open Polynomial

variable {D : Type*} [DivisionRing D]

def evaluationAtOne : D[X] →+* D :=
  eval₂RingHom' (RingHom.id _) 1 (fun _ => Commute.one_right _)

theorem evaluationAtOne_X : evaluationAtOne (X : D[X]) = 1 :=
  eval₂_X _ _

theorem evaluationAtOne_C (x : D) : evaluationAtOne (C x) = x :=
  eval₂_C _ _

theorem polynomial_common_multiple (p q : D[X]) (hp : p ≠ 0) :
    ∃ a b : D[X], b ≠ 0 ∧ p * a = q * b := by
  let s := C p.leadingCoeff⁻¹
  let t := q /ₘ (p * s)
  let r := q %ₘ (p * s)
  have he : r + p * (s * t) = q := by
    rw [← mul_assoc]
    exact modByMonic_add_div _ _
  by_cases hr : r = 0
  · rw [hr, zero_add] at he
    exact ⟨s * t, 1, one_ne_zero, he.trans (mul_one q).symm⟩
  have hd : r.natDegree < p.natDegree :=
    (natDegree_lt_natDegree hr (degree_modByMonic_lt q (monic_mul_leadingCoeff_inv hp))).trans_le
      (natDegree_mul_C_le p _)
  obtain ⟨a, b, hb, ha⟩ := polynomial_common_multiple r p hr
  have hz : a ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at ha
    exact mul_ne_zero hp hb ha.symm
  refine ⟨b + s * t * a, a, hz, ?_⟩
  rw [← he, add_mul, ha, mul_assoc p, mul_add]
termination_by p.natDegree

theorem factor_at_one (p : D[X]) (h : evaluationAtOne p = 0) :
    ∃ q : D[X], p = q * (X - 1) := by
  let d : D[X] := X - C 1
  let r := p %ₘ d
  have he : r + d * (p /ₘ d) = p := modByMonic_add_div _ _
  have hr : r.degree < 1 := by
    rw [← degree_X_sub_C (1 : D)]
    exact degree_modByMonic_lt p (monic_X_sub_C (1 : D))
  have hz : evaluationAtOne r = 0 := by
    have hh := congrArg evaluationAtOne he
    rw [map_add, map_mul, h] at hh
    simpa [d, evaluationAtOne_X, evaluationAtOne_C] using hh
  have hc : r.degree ≤ 0 := by
    cases hh : r.degree with
    | bot => exact bot_le
    | coe n =>
      rw [hh] at hr
      have : n < 1 := WithBot.coe_lt_coe.mp hr
      simp [show n = 0 by omega]
  have h0 := eq_C_of_degree_le_zero hc
  rw [h0, evaluationAtOne_C] at hz
  rw [h0, hz, map_zero, zero_add] at he
  refine ⟨p /ₘ d, he.symm.trans ?_⟩
  rw [show d = X - 1 from by simp [d], sub_mul, mul_sub, one_mul, mul_one, X_mul]

theorem regular_common_multiple (p q : D[X]) (hp : evaluationAtOne p ≠ 0) :
    ∃ a b : D[X], evaluationAtOne b ≠ 0 ∧ p * a = q * b := by
  let rec hr (a b : D[X]) (hb : b ≠ 0) (he : p * a = q * b) :
      ∃ c d : D[X], evaluationAtOne d ≠ 0 ∧ p * c = q * d := by
    by_cases hz : evaluationAtOne b = 0
    · have ha : evaluationAtOne a = 0 := by
        have h := congrArg evaluationAtOne he
        rw [map_mul, map_mul, hz, mul_zero] at h
        exact (mul_eq_zero.mp h).resolve_left hp
      obtain ⟨c, hc⟩ := factor_at_one a ha
      obtain ⟨d, hd⟩ := factor_at_one b hz
      have hn : (X - 1 : D[X]) ≠ 0 := right_ne_zero_of_mul (hd ▸ hb : d * (X - 1) ≠ 0)
      have hd' : d ≠ 0 := left_ne_zero_of_mul (hd ▸ hb : d * (X - 1) ≠ 0)
      have hlt : d.natDegree < b.natDegree := by
        rw [hd, natDegree_mul hd' hn, show (X - 1 : D[X]).natDegree = 1 by
          simpa using natDegree_X_sub_C (1 : D)]
        omega
      rw [hc, hd, ← mul_assoc, ← mul_assoc] at he
      exact hr c d hd' (mul_right_cancel₀ hn he)
    exact ⟨a, b, hz, he⟩
  termination_by b.natDegree
  obtain ⟨a, b, hb, he⟩ := polynomial_common_multiple p q (fun h => hp (by rw [h, map_zero]))
  exact hr a b hb he

end B0194
