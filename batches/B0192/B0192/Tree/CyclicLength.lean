module

public import B0192.Tree.FreeFactor

public section

namespace B0192

open FreeGroup (mk mk_eq_inv_of mk_eq_of mul_mk IsCyclicallyReduced toWord_mul_sublist
  toWord_pow mk_toWord)

universe u

variable {ι : Type u} [DecidableEq ι]

theorem length_toWord_mul_le (x y : FreeGroup ι) :
    (x * y).toWord.length ≤ x.toWord.length + y.toWord.length := by
  simpa only [List.length_append] using (toWord_mul_sublist x y).length_le

theorem length_omitGenerator_lt (a : ι) (L : List (ι × Bool))
    (h : ∃ t, (a, t) ∈ L) : (omitGenerator a (mk L)).toWord.length < L.length := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨U, V, rfl⟩ := List.append_of_mem ht
  have he : omitGenerator a (mk [(a, t)]) = 1 := by
    cases t <;> simp [mk_eq_inv_of, mk_eq_of, omitGenerator_of]
  rw [← mul_mk, show mk ((a, t) :: V) = mk [(a, t)] * mk V from rfl, map_mul, map_mul, he,
    one_mul, List.length_append, List.length_cons]
  exact lt_of_le_of_lt (length_toWord_mul_le _ _)
    (Nat.add_lt_add_of_le_of_lt (length_omitGenerator a U)
      (Nat.lt_succ_of_le (length_omitGenerator a V)))

theorem length_le_of_cyclicallyReduced {x y : FreeGroup ι}
    (hx : IsCyclicallyReduced x.toWord) (h : IsConj x y) :
    x.toWord.length ≤ y.toWord.length := by
  obtain ⟨g, hg⟩ := isConj_iff.mp h.symm
  have hl (n : ℕ) : (x ^ n).toWord.length = n * x.toWord.length := by
    rw [toWord_pow, (hx.flatten_replicate n).isReduced.reduce_eq]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul, add_comm]
  have hu (n : ℕ) : (y ^ n).toWord.length ≤ n * y.toWord.length := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.succ_mul]
      exact (length_toWord_mul_le _ _).trans (Nat.add_le_add_right ih _)
  let n := g.toWord.length + g⁻¹.toWord.length + 1
  have he : x ^ n = g * y ^ n * g⁻¹ := by rw [← hg, conj_pow]
  have ht := hl n
  rw [he] at ht
  have h₁ := length_toWord_mul_le (g * y ^ n) g⁻¹
  have h₂ := length_toWord_mul_le g (y ^ n)
  by_contra! hlt
  have hh := Nat.mul_le_mul_left n (show y.toWord.length + 1 ≤ x.toWord.length from hlt)
  rw [Nat.mul_add, Nat.mul_one] at hh
  have := hu n
  omega

theorem not_isConj_of_occurs {x y : FreeGroup ι} (hx : IsCyclicallyReduced x.toWord)
    (a : ι) (ha : ∃ t, (a, t) ∈ x.toWord) (hy : omitGenerator a y = y) :
    ¬ IsConj x y := by
  intro hc
  have h := (omitGenerator a).map_isConj hc
  rw [hy] at h
  have hl := length_omitGenerator_lt a _ ha
  rw [mk_toWord] at hl
  exact hl.not_ge (length_le_of_cyclicallyReduced hx (hc.trans h.symm))

end B0192
