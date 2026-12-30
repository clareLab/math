module

public import B0194.Lemmas
public import B0194.Rank.ProjectiveSchur

@[expose] public noncomputable section

namespace B0194

open Matrix

universe u v w

theorem localizationInjectivity : Statements.LocalizationInjectivity.{u,v,w} := by
  intro R D L _ _ _ φ i h f hf ρ hρ
  subst φ
  let r := ρ.comap f
  constructor
  · intro hi m n γ _ _ A B C U hu ht
    have hu' := (h.isUnit_iff (f := f) rfl (U.map i)).mp hu
    obtain ⟨V, hv, hv'⟩ := isUnit_iff_exists.mp hu'
    have hh : r.rankOf ((fromBlocks A B C U).map i) = Fintype.card γ := ht
    rw [fromBlocks_map, r.rankOf_schur _ _ _ _ V hv hv', add_eq_right] at hh
    have hz : (A.map i - B.map i * V * C.map i).map f = 0 := ρ.eq_zero_of_rankOf hρ _ hh
    have ha : A.map i = B.map i * V * C.map i := by
      apply sub_eq_zero.mp
      exact Matrix.ext fun x y => hi ((congrArg (fun M => M x y) hz).trans (map_zero f).symm)
    let X := fromRows (B.map i) (U.map i)
    let Y := fromCols (V * C.map i) (1 : Matrix γ γ L)
    have hxy : X * Y = (fromBlocks A B C U).map i := by
      unfold X Y
      rw [fromRows_mul, Matrix.mul_fromCols, Matrix.mul_fromCols, Matrix.mul_one,
        Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hv, Matrix.one_mul,
        fromRows_fromCols_eq_fromBlocks, fromBlocks_map, ha]
    let J := (1 : Mat L 0 0)
    refine ⟨0, γ ⊕ Fin 0, inferInstance, inferInstance, 1, fromBlocks X 0 0 J,
      fromBlocks Y 0 0 J, Matrix.one_mul _, Matrix.mul_one _, Matrix.one_mul _, ?_, ?_⟩
    · simp [fromBlocks_multiply, J, hxy]
    change ρ.rankOf ((1 : Matrix (γ ⊕ Fin 0) (γ ⊕ Fin 0) L).map f) ≤ _
    rw [Matrix.map_one _ (map_zero _) (map_one _), ρ.rankOf_one]
    simp
  intro hp
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  let M := Matrix.of fun (_ _ : Fin 1) => x
  obtain ⟨γ, _, _, B, U, C, V, hu, hv, hm⟩ := h.fraction M
  have ht : r.rankOf ((fromBlocks (0 : Mat R 1 1) B C U).map i) = Fintype.card γ := by
    rw [fromBlocks_map, Matrix.map_zero _ (map_zero i), r.rankOf_schur _ _ _ _ V hu hv, ← hm]
    have hz : (0 - M).map f = 0 := by
      ext a b
      simp [M, hx]
    rw [r.rankOf_fin, SylvesterRank.comap_rank, hz, ρ.rank_zero, zero_add]
  have hu' : IsUnit (U.map (f.comp i)) :=
    (h.isUnit_iff (f := f) rfl (U.map i)).mpr (isUnit_iff_exists.mpr ⟨V, hu, hv⟩)
  obtain ⟨d, δ, _, _, E, X, Y, he, hX, hY, hM, hr⟩ := hp 1 1 γ 0 B C U hu' ht
  rw [fromBlocks_map, Matrix.map_zero _ (map_zero i)] at hM
  have hh := h.stable_schur (f := f) rfl ρ hρ 0 (B.map i) (C.map i) (U.map i) V hu hv
    E X Y he hX hY hM hr
  exact congrArg (fun N => N 0 0) (hm.trans hh.symm)

end B0194
