module

public import B0127.Complexity.FinDimTest
public import B0127.Complexity.Realification

@[expose] public section

namespace B0127

open Polynomial

theorem cast_eval_map_int (q : ℤ[X]) (z : ℚ) :
    (((q.map (Int.castRingHom ℚ)).eval z : ℚ) : ℝ) = q.eval₂ (Int.castRingHom ℝ) (z : ℝ) := by
  rw [eval_map, ← Rat.coe_castHom, hom_eval₂, Rat.coe_castHom]
  congr 1

theorem signed_natAbs (n : ℤ) : (-1 : ℝ) ^ (if n < 0 then 1 else 0) * (n.natAbs : ℝ) = n := by
  by_cases h : n < 0
  · rw [ite_eq_left h, pow_one, Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast h)]
    ring
  · rw [ite_eq_right h, pow_zero, one_mul, Nat.cast_natAbs, Int.cast_abs,
      abs_of_nonneg (by exact_mod_cast not_lt.mp h)]

theorem rat_eq_signed (q : ℚ) (k : ℕ) (hk : 0 < k) :
    (-1 : ℝ) ^ (if q.num * k < 0 then 1 else 0) * ((q.num * k).natAbs : ℝ) / ((q.den * k : ℕ) : ℝ) =
      (q : ℝ) := by
  rw [signed_natAbs, Rat.cast_def]
  push_cast
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp

theorem exists_signCheck {m : ℚ[X]} {l r : ℚ} (hlr : m.eval l * m.eval r < 0) :
    ∃ (mZ : ℤ[X]) (cm : ℕ) (mc : PolyCode) (a b : ℕ × ℕ) (d : ℕ), 0 < cm ∧
      mZ.map (Int.castRingHom ℚ) = (cm : ℚ[X]) * m ∧ PolyCode.sval (X : ℤ[X]) mc = mZ ∧
        1 ≤ d ∧ PolyCode.signCheck mc a b d = true := by
  obtain ⟨cm, hcm, hlift⟩ := exists_nat_mul_lifts {()} fun _ => m
  obtain ⟨mZ, hmZ⟩ := hlift () (Finset.mem_singleton_self _)
  obtain ⟨mc, hmc⟩ := PolyCode.exists_sval mZ
  have hR : ∀ z : ℚ, PolyCode.sval (z : ℝ) mc = (cm : ℝ) * ((m.eval z : ℚ) : ℝ) := fun z => by
    have h1 := PolyCode.map_sval (eval₂RingHom (Int.castRingHom ℝ) (z : ℝ)) (z := (X : ℤ[X])) mc
    rw [coe_eval₂RingHom, eval₂_X, hmc] at h1
    rw [← h1, ← cast_eval_map_int, hmZ, eval_mul, eval_natCast]
    push_cast
    rfl
  let d := l.den * r.den
  let a : ℕ × ℕ := (if l.num * r.den < 0 then 1 else 0, (l.num * r.den).natAbs)
  let b : ℕ × ℕ := (if r.num * l.den < 0 then 1 else 0, (r.num * l.den).natAbs)
  have hd : 0 < d := Nat.mul_pos l.den_pos r.den_pos
  have hla : (-1 : ℝ) ^ a.1 * a.2 / d = l := by
    show (-1 : ℝ) ^ (if l.num * r.den < 0 then 1 else 0) * ((l.num * r.den).natAbs : ℝ) /
      ((l.den * r.den : ℕ) : ℝ) = l
    exact rat_eq_signed l r.den r.den_pos
  have hlb : (-1 : ℝ) ^ b.1 * b.2 / d = r := by
    show (-1 : ℝ) ^ (if r.num * l.den < 0 then 1 else 0) * ((r.num * l.den).natAbs : ℝ) /
      ((l.den * r.den : ℕ) : ℝ) = r
    rw [mul_comm l.den r.den]
    exact rat_eq_signed r l.den l.den_pos
  have hA := PolyCode.sval_eq_sgnPart mc (fun t ht => PolyCode.le_expBound ht) a.1 a.2 d hd
  have hB := PolyCode.sval_eq_sgnPart mc (fun t ht => PolyCode.le_expBound ht) b.1 b.2 d hd
  rw [hla, hR] at hA
  rw [hlb, hR] at hB
  refine ⟨mZ, cm, mc, a, b, d, hcm, hmZ, hmc, hd, ?_⟩
  have hpos : (0 : ℝ) < (d : ℝ) ^ PolyCode.expBound mc * cm := by positivity
  have hlr' : ((m.eval l : ℚ) : ℝ) * ((m.eval r : ℚ) : ℝ) < 0 := by exact_mod_cast hlr
  have hprod : ((PolyCode.sgnPart mc (PolyCode.expBound mc) a.1 a.2 d 0 : ℝ) -
      PolyCode.sgnPart mc (PolyCode.expBound mc) a.1 a.2 d 1) *
      ((PolyCode.sgnPart mc (PolyCode.expBound mc) b.1 b.2 d 0 : ℝ) -
        PolyCode.sgnPart mc (PolyCode.expBound mc) b.1 b.2 d 1) < 0 := by
    rw [← hA, ← hB]
    have e : (d : ℝ) ^ PolyCode.expBound mc * (cm * ((m.eval l : ℚ) : ℝ)) *
        ((d : ℝ) ^ PolyCode.expBound mc * (cm * ((m.eval r : ℚ) : ℝ))) =
          ((d : ℝ) ^ PolyCode.expBound mc * cm) ^ 2 *
            (((m.eval l : ℚ) : ℝ) * ((m.eval r : ℚ) : ℝ)) := by
      ring
    rw [e]
    exact mul_neg_of_pos_of_neg (by positivity) hlr'
  simp only [PolyCode.signCheck, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rcases mul_neg_iff.mp hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · right
    constructor
    · exact_mod_cast sub_pos.mp h1
    · exact_mod_cast sub_neg.mp h2
  · left
    constructor
    · exact_mod_cast sub_neg.mp h1
    · exact_mod_cast sub_pos.mp h2

end B0127
