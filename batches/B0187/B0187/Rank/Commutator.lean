module

public import B0187.Rank.Compression
public import Mathlib.LinearAlgebra.Center
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace B0187

noncomputable section

open Module LinearMap

universe u v

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]

theorem exists_coordinate_of_independent {x y : V} (h : LinearIndependent k ![x, y]) :
    ∃ c : V →ₗ[k] k, c x = 0 ∧ c y = 1 := by
  let L := Fintype.linearCombination k ![x, y]
  obtain ⟨r, hr⟩ := L.exists_leftInverse_of_injective
    (ker_eq_bot.mpr h.fintypeLinearCombination_injective)
  have he (i : Fin 2) : r (![x, y] i) = Pi.single i 1 := by
    have hh := DFunLike.congr_fun hr (Pi.single i 1)
    simpa [L, Fintype.linearCombination_apply_single] using hh
  refine ⟨(LinearMap.proj 1).comp r, ?_, ?_⟩
  · have hx : r x = Pi.single 0 1 := he 0
    simp [hx]
  · have hy : r y = Pi.single 1 1 := he 1
    simp [hy]

theorem exists_commutator_bound_aux (k : Type u) [Field k] (n : ℕ) :
    ∀ (V : Type v) [AddCommGroup V] [Module k V] [FiniteDimensional k V],
      finrank k V ≤ n → ∀ A : V →ₗ[k] V, ∃ (a : k) (B : V →ₗ[k] V),
        finrank k (range (A - a • LinearMap.id)) ≤ 4 * finrank k (range (B.comp A - A.comp B)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ hn A
    by_cases h : ∀ x, ¬ LinearIndependent k ![x, A x]
    · obtain ⟨a, ha⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent h
      refine ⟨a, 0, ?_⟩
      change A = a • LinearMap.id at ha
      rw [ha, sub_self]
      rw [LinearMap.range_zero, finrank_bot]
      exact Nat.zero_le _
    push Not at h
    obtain ⟨x, hx⟩ := h
    have hne : A x ≠ 0 := hx.ne_zero 1
    let L := Submodule.span k (Set.range ![x, A x])
    have hd : finrank k L = 2 := by
      simpa [L] using finrank_span_eq_card hx
    obtain ⟨U, hu⟩ := L.exists_isCompl
    have hd' := Submodule.finrank_add_eq_of_isCompl hu
    let p := U.projectionOnto L hu.symm
    have hp (z : U) : p z = z := Submodule.projectionOnto_apply_left hu.symm z
    have px : p x = 0 := Submodule.projectionOnto_apply_of_mem_right hu.symm
      (Submodule.subset_span ⟨0, rfl⟩)
    have py : p (A x) = 0 := Submodule.projectionOnto_apply_of_mem_right hu.symm
      (Submodule.subset_span ⟨1, rfl⟩)
    let T := (p.comp A).comp U.subtype
    obtain ⟨a, C, hC⟩ := ih (finrank k U) (by omega) U le_rfl T
    obtain ⟨c, cx, cy⟩ := exists_coordinate_of_independent hx
    let D := LinearMap.id - U.subtype.comp p
    let B := U.subtype.comp (C.comp p) + (c.comp D).smulRight (A x)
    have hB (z : V) : B z = (C (p z) : V) + c (z - (p z : V)) • A x := rfl
    have hB₁ (z : U) : B z = (C z : V) := by simp [hB, hp]
    have hB₂ (z : V) : p (B z) = C (p z) := by rw [hB, map_add, hp, map_smul, py]; simp
    have hBx : (B.comp A - A.comp B) x = A x := by
      simp [hB, px, py, cx, cy]
    have hcomp : (p.comp (B.comp A - A.comp B)).comp U.subtype = C.comp T - T.comp C := by
      apply LinearMap.ext
      intro z
      change p (B (A z) - A (B z)) = C (p (A z)) - p (A (C z))
      rw [map_sub, hB₂, hB₁]
    have he : (p.comp (A - a • LinearMap.id)).comp U.subtype = T - a • LinearMap.id := by
      ext z
      simp [T, hp]
    have h₁ := finrank_compression_lower_bound U p hp (A - a • LinearMap.id)
    have h₂ := finrank_compression_lt U p (B.comp A - A.comp B) x
      (by rwa [hBx]) (by rwa [hBx])
    rw [he] at h₁
    rw [hcomp] at h₂
    exact ⟨a, B, by omega⟩

theorem exists_matrix_commutator_bound {m : ℕ} (X : Matrix (Fin m) (Fin m) k) :
    ∃ (a : k) (B : Matrix (Fin m) (Fin m) k),
      (X - a • (1 : Matrix (Fin m) (Fin m) k)).rank ≤ 4 * (B * X - X * B).rank := by
  obtain ⟨a, B, h⟩ := exists_commutator_bound_aux k _ (Fin m → k) le_rfl (Matrix.toLin' X)
  refine ⟨a, LinearMap.toMatrix' B, ?_⟩
  have he (M : Matrix (Fin m) (Fin m) k) : M.rank = finrank k (range (Matrix.toLin' M)) := rfl
  rw [he, he, map_sub, map_smul, Matrix.toLin'_one, map_sub, Matrix.toLin'_mul,
    Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  exact h

end

end B0187
