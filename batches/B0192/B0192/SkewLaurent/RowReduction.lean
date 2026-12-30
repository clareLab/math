module

public import B0192.SkewLaurent.EuclideanDivision
public import B0192.Sylvester.UnitPivot

@[expose] public section

namespace B0192.SkewLaurentPolynomial

open Matrix

variable {E : Type*} [DivisionRing E] {σ : RingAut E} {κ : Type*}
  [Fintype κ] [DecidableEq κ]

theorem exists_column_operation {R : Type*} [Ring R] (i : κ) (q : κ → R) (hq : q i = 0)
    (b : Matrix Unit κ R) :
    ∃ U : (Matrix κ κ R)ˣ, ∀ j, (b * U.val) () j = b () j - b () i * q j := by
  let v : Matrix κ Unit R := Matrix.of fun k _ => if k = i then 1 else 0
  let w : Matrix Unit κ R := Matrix.of fun _ j => q j
  have he : w * v = 0 := by
    ext x y
    simp [w, v, Matrix.mul_apply, mul_ite, hq]
  let M := v * w
  have hm : M * M = 0 := by
    unfold M
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc w, he, Matrix.zero_mul, Matrix.mul_zero]
  let U : (Matrix κ κ R)ˣ :=
    ⟨1 - M, 1 + M, by rw [sub_mul, one_mul, mul_add, mul_one, hm, add_zero, add_sub_cancel_right],
      by rw [add_mul, one_mul, mul_sub, mul_one, hm, sub_zero, sub_add_cancel]⟩
  refine ⟨U, fun j => ?_⟩
  change (b * ((1 : Matrix κ κ R) - v * w)) () j = _
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.sub_apply]
  simp [Matrix.mul_apply, w, v, mul_ite]

theorem exists_row_reduction (c : Matrix Unit κ (SkewLaurentPolynomial E σ)) (hc : c ≠ 0) :
    ∃ (U : (Matrix κ κ (SkewLaurentPolynomial E σ))ˣ) (i : κ),
      (c * U.val) () i ≠ 0 ∧ ∀ j, j ≠ i → (c * U.val) () j = 0 := by
  classical
  let P (n : ℕ) :=
    ∃ (U : (Matrix κ κ (SkewLaurentPolynomial E σ))ˣ) (i : κ),
    (c * U.val) () i ≠ 0 ∧ HasWidth ((c * U.val) () i) n
  have hex : ∃ n, P n := by
    have hh : ∃ i, c () i ≠ 0 := by
      by_contra! h
      exact hc (by ext a j; exact h j)
    obtain ⟨i, hi⟩ := hh
    obtain ⟨n, hn⟩ := exists_width (c () i)
    exact ⟨n, 1, i, by simpa using hi, by simpa using hn⟩
  obtain ⟨U, i, hi, hw⟩ := Nat.find_spec hex
  have hh (j : κ) (hj : j ≠ i) : ∃ q, (c * U.val) () j - (c * U.val) () i * q = 0 := by
    obtain ⟨q, hq⟩ := exists_right_remainder hw
      (fun m hm he => Nat.find_min hex hm ⟨U, i, hi, he⟩) hi ((c * U.val) () j)
    refine ⟨q, ?_⟩
    rcases hq with h | ⟨m, hm, h⟩
    · exact h
    by_contra hn
    obtain ⟨V, hv⟩ := exists_column_operation i (fun k => if k = j then q else 0)
      (by simp [Ne.symm hj]) (c * U.val)
    have he : (c * (U * V).val) () j = (c * U.val) () j - (c * U.val) () i * q := by
      rw [Units.val_mul, ← Matrix.mul_assoc, hv, ite_eq_left rfl]
    exact Nat.find_min hex hm ⟨U * V, j, he.symm ▸ hn, by rwa [he]⟩
  have hq (j : κ) : ∃ q, (j = i → q = 0) ∧
      (j ≠ i → (c * U.val) () j - (c * U.val) () i * q = 0) := by
    by_cases h : j = i
    · exact ⟨0, fun _ => rfl, fun hn => (hn h).elim⟩
    obtain ⟨q, he⟩ := hh j h
    exact ⟨q, fun he => (h he).elim, fun _ => he⟩
  choose q hqi hqj using hq
  obtain ⟨V, hv⟩ := exists_column_operation i q (hqi i rfl) (c * U.val)
  refine ⟨U * V, i, ?_, fun j hj => ?_⟩
  · rw [Units.val_mul, ← Matrix.mul_assoc, hv, hqi i rfl, mul_zero, sub_zero]
    exact hi
  rw [Units.val_mul, ← Matrix.mul_assoc, hv]
  exact hqj j hj

end B0192.SkewLaurentPolynomial
