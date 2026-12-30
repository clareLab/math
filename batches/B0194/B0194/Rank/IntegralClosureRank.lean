module

public import B0194.Rank.DivisionGraph
public import Mathlib.Algebra.Field.Basic

@[expose] public noncomputable section

namespace B0194.SylvesterRank

variable {R : Type*} [Ring R] (r : SylvesterRank R) (T : Subring R)

theorem integral_divisionClosure
    (hi : ∀ m n (A : Mat R m n), (∀ i j, A i j ∈ T) → ∃ z : ℤ, r.rank A = z)
    (m n : ℕ) (A : Mat R m n) (ha : ∀ i j, A i j ∈ divisionClosure T) :
    ∃ z : ℤ, r.rank A = z := by
  obtain ⟨i, j, k, B, hb, he⟩ := divisionClosure_linearization T m n A ha
  obtain ⟨z, hz⟩ := hi i j B hb
  refine ⟨z - k, ?_⟩
  rw [Int.cast_sub, Int.cast_natCast, ← hz, he, add_sub_cancel_right]

theorem isUnit_of_integral (hz : ∀ x, r.scalarRank x = 0 → x = 0)
    (hu : ∀ x, r.scalarRank x = 1 → IsUnit x) {x : R} (hx : x ≠ 0)
    (hi : ∃ z : ℤ, r.scalarRank x = z) : IsUnit x := by
  obtain ⟨z, he⟩ := hi
  have hp : 0 < r.scalarRank x := (r.rank_nonneg _).lt_of_ne (fun h => hx (hz x h.symm))
  have hl : r.scalarRank x ≤ 1 := by
    have h := r.rank_le_width (Matrix.of fun (_ _ : Fin 1) => x)
    rwa [Nat.cast_one] at h
  rw [he] at hp hl
  have hp' : 0 < z := by exact_mod_cast hp
  have hl' : z ≤ 1 := by exact_mod_cast hl
  apply hu
  rw [he, show z = 1 by omega, Int.cast_one]

theorem integral_iff_isUnit (hz : ∀ x, r.scalarRank x = 0 → x = 0)
    (hu : ∀ x, r.scalarRank x = 1 → IsUnit x) :
    (∀ m n (A : Mat R m n), (∀ i j, A i j ∈ T) → ∃ z : ℤ, r.rank A = z) ↔
      ∀ x : divisionClosure T, x ≠ 0 → IsUnit x := by
  constructor
  · intro hi x hx
    have h : IsUnit x.val := r.isUnit_of_integral hz hu
      (fun he => hx (Subtype.ext he))
      (r.integral_divisionClosure T hi 1 1 (Matrix.of fun _ _ => x.val) fun _ _ => x.property)
    obtain ⟨y, hxy, hyx⟩ := isUnit_iff_exists.mp h
    exact isUnit_iff_exists.mpr ⟨⟨y, inv_mem_divisionClosure T x.property hxy hyx⟩,
      Subtype.ext hxy, Subtype.ext hyx⟩
  · intro hi m n A ha
    let D := divisionClosure T
    have : Nontrivial R := ⟨0, 1, fun h =>
      zero_ne_one (r.scalarRank_zero.symm.trans ((congrArg r.scalarRank h).trans
        r.scalarRank_one))⟩
    let : DivisionRing D := DivisionRing.ofIsUnitOrEqZero fun x =>
      or_iff_not_imp_right.mpr (hi x)
    let B : Mat D m n := fun i j => ⟨A i j, le_divisionClosure T (ha i j)⟩
    refine ⟨rowRank B, ?_⟩
    rw [Int.cast_natCast]
    exact (r.comap D.subtype).rank_eq_rowRank B

end B0194.SylvesterRank
