module

public import B0187.Rank.Entry
public import Mathlib.RingTheory.SimpleRing.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

@[expose] public section

namespace B0187

noncomputable section

open Statements

variable {R : Type*} [Ring R] {r : RankFunction R}

theorem mul_eq_one_reverse (hr : IsSylvesterRank r) (hf : r.IsFaithful)
    {a b : R} (h : a * b = 1) : b * a = 1 := by
  let c := 1 - b * a
  let u : Matrix (Fin 2) (Fin 1) R := Matrix.of fun i _ => ![a, c] i
  let v : Matrix (Fin 1) (Fin 2) R := Matrix.of fun _ j => ![b, 1] j
  let C : Matrix (Fin 1) (Fin 1) R := Matrix.of fun _ _ => c
  have hc : c * b = 0 := by simp [c, sub_mul, mul_assoc, h]
  have he : upperTriangular (1 : Matrix (Fin 1) (Fin 1) R)
      (Matrix.of fun _ _ => a) C = u * v := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [upperTriangular, u, v, C, Matrix.mul_apply, h, hc, finSumFinEquiv] <;> rfl
  have hl := hr.le_rank_upperTriangular 1 1 1 1 1 (Matrix.of fun _ _ => a) C
  rw [hr.one, he] at hl
  have hz : r 1 1 C = 0 := by linarith [hr.rank_mul_rankOne_le u v, hr.nonneg 1 1 C]
  exact (sub_eq_zero.mp (hf c hz)).symm

theorem exists_left_relation (hr : IsSylvesterRank r) (hf : r.IsFaithful)
    (hv : IsVonNeumannRegular R) (a b : R) (hb : b ≠ 0) :
    ∃ x y : R, x ≠ 0 ∧ x * a + y * b = 0 := by
  obtain ⟨d, hd⟩ := hv b
  let c := a * (1 - d * b)
  obtain ⟨e, he⟩ := hv c
  let x := 1 - c * e
  have hx : x ≠ 0 := by
    intro h
    have hc := mul_eq_one_reverse hr hf (sub_eq_zero.mp h).symm
    have h0 : c * d * b = 0 := by
      rw [mul_assoc, show c = a * (1 - d * b) from rfl, mul_assoc, sub_mul, one_mul,
        mul_assoc d b (d * b), ← mul_assoc b d b, hd, sub_self, mul_zero]
    have hdb : d * b = 0 := by
      have hh := congrArg (e * ·) h0
      rwa [← mul_assoc, ← mul_assoc, hc, one_mul, mul_zero] at hh
    exact hb (by rw [← hd, mul_assoc, hdb, mul_zero])
  refine ⟨x, -(x * a * d), hx, ?_⟩
  have hxc : x * c = 0 := by rw [show x = 1 - c * e from rfl, sub_mul, one_mul, he, sub_self]
  rw [neg_mul, ← sub_eq_add_neg]
  simpa [c, mul_sub, mul_assoc] using hxc

theorem exists_right_relation [Nontrivial R] (hr : IsSylvesterRank r) (hf : r.IsFaithful)
    (hv : IsVonNeumannRegular R) (a b : R) :
    ∃ x y : R, (x ≠ 0 ∨ y ≠ 0) ∧ a * x + b * y = 0 := by
  obtain ⟨d, hd⟩ := hv a
  by_cases h : d * a = 1
  · have he := mul_eq_one_reverse hr hf h
    exact ⟨-(d * b), 1, Or.inr one_ne_zero, by rw [mul_neg, ← mul_assoc, he]; simp⟩
  · exact ⟨1 - d * a, 0, Or.inl (sub_ne_zero.mpr (Ne.symm h)), by
      rw [mul_sub, ← mul_assoc, hd]; simp⟩

theorem exists_mul_middle [IsSimpleRing R] {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ u : R, a * u * b ≠ 0 := by
  by_contra! h
  let I := TwoSidedIdeal.mk' {x : R | ∀ u, x * u * b = 0}
    (fun _ => by simp)
    (fun {x y} hx hy u => by rw [add_mul, add_mul, hx u, hy u, add_zero])
    (fun {x} hx u => by rw [neg_mul, neg_mul, hx u, neg_zero])
    (fun {x y} hy u => by rw [mul_assoc x y u, mul_assoc x (y * u) b, hy u, mul_zero])
    (fun {x y} hx u => by rw [mul_assoc x y u]; exact hx _)
  have he (x : R) : x ∈ I ↔ ∀ u, x * u * b = 0 := TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x
  have hh := IsSimpleRing.one_mem_of_ne_zero_mem I ha ((he a).mpr h)
  exact hb (by simpa using (he 1).mp hh 1)

end

end B0187
