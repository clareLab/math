module

public import B0198.Arithmetic.Defs

public section

namespace B0198.Arithmetic

section Field

variable {k : Type*} [Field k] {a b c : k}

theorem quadraticNorm_of_square (a x : k) : quadraticNorm a (x ^ 2) :=
  ⟨x, 0, by ring⟩

theorem quadraticNorm_split [CharZero k] (b : k) (x : k) (hx : x ≠ 0) :
    quadraticNorm (x ^ 2) b := by
  refine ⟨(b + 1) / 2, (b - 1) / (2 * x), ?_⟩
  field_simp
  ring

theorem quadraticNorm_mul (hb : quadraticNorm a b) (hc : quadraticNorm a c) :
    quadraticNorm a (b * c) := by
  obtain ⟨x, y, rfl⟩ := hb
  obtain ⟨z, t, rfl⟩ := hc
  exact ⟨x * z + a * y * t, x * t + y * z, by ring⟩

theorem quadraticNorm_inv (hb : quadraticNorm a b) (h : b ≠ 0) :
    quadraticNorm a b⁻¹ := by
  obtain ⟨x, y, he⟩ := hb
  refine ⟨x / b, y / b, ?_⟩
  field_simp
  linear_combination he

theorem quadraticNorm_symm [CharZero k] (hb : b ≠ 0) (h : quadraticNorm a b) :
    quadraticNorm b a := by
  obtain ⟨x, y, he⟩ := h
  by_cases hy : y = 0
  · rw [hy, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at he
    rw [he]
    exact quadraticNorm_split a x (fun hx => hb (by rw [he, hx]; ring))
  · refine ⟨x / y, 1 / y, ?_⟩
    rw [he]
    field_simp
    ring

theorem quadraticNorm_map {L : Type*} [Field L] (f : k →+* L)
    (h : quadraticNorm a b) : quadraticNorm (f a) (f b) := by
  obtain ⟨x, y, rfl⟩ := h
  exact ⟨f x, f y, by rw [map_sub, map_pow, map_mul, map_pow]⟩

theorem quadraticNorm_square_mul_iff {x : k} (hx : x ≠ 0) :
    quadraticNorm a (x ^ 2 * b) ↔ quadraticNorm a b := by
  refine ⟨fun h => ?_, quadraticNorm_mul (quadraticNorm_of_square a x)⟩
  have he := quadraticNorm_mul (quadraticNorm_of_square a x⁻¹) h
  rwa [inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ hx)] at he

end Field

variable {K : Type*} [Field K] [NumberField K] (a b : Kˣ)

theorem localNorm_of_quadraticNorm (h : quadraticNorm a.val b.val) (v : Place K) :
    localNorm a b v := by
  cases v with
  | inl p => exact quadraticNorm_map (algebraMap K (p.adicCompletion K)) h
  | inr w => exact quadraticNorm_map (algebraMap K w.Completion) h

theorem localNorm_symm (v : Place K) (h : localNorm a b v) : localNorm b a v := by
  cases v with
  | inl p =>
    have := charZero_of_injective_algebraMap (algebraMap K (p.adicCompletion K)).injective
    exact quadraticNorm_symm ((map_ne_zero (algebraMap K (p.adicCompletion K))).mpr b.ne_zero) h
  | inr w =>
    have := charZero_of_injective_algebraMap (algebraMap K w.Completion).injective
    exact quadraticNorm_symm ((map_ne_zero (algebraMap K w.Completion)).mpr b.ne_zero) h

theorem hilbertSymbol_symm (v : Place K) :
    hilbertSymbol a b v = hilbertSymbol b a v := by
  have h : localNorm a b v ↔ localNorm b a v :=
    ⟨localNorm_symm a b v, localNorm_symm b a v⟩
  unfold hilbertSymbol
  split <;> split <;> tauto

theorem hilbertSymbol_of_norm (h : quadraticNorm a.val b.val) (v : Place K) :
    hilbertSymbol a b v = 0 := by
  exact ite_eq_left (localNorm_of_quadraticNorm a b h v)

end B0198.Arithmetic
