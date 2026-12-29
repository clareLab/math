module

public import B0186.Matching
public import B0174.Rational.Far

public section

namespace B0186

open Statements

universe u

open Matrix

theorem rank_scalar_extension {K F : Type*} [Field K] [Field F] (f : K →+* F)
    {n : ℕ} (D : Mat K n) : (D.map f).rank = D.rank := by
  let d := D.mulVecLin
  let W := LinearMap.range d
  let e := (Module.finBasisOfFinrankEq K W (show Module.finrank K W = D.rank from rfl)).equivFun
  obtain ⟨p, hp⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  obtain ⟨q, hq⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
  let P := e.toLinearMap.comp p
  let Q := q.comp e.symm.toLinearMap
  have he : P.comp (d.comp Q) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change e ((p.comp W.subtype) ((d.rangeRestrict.comp q) (e.symm x))) = x
    rw [hp, hq]
    exact e.apply_symm_apply x
  have idm : LinearMap.toMatrix' P * (D * LinearMap.toMatrix' Q) = 1 := by
    have h := congrArg LinearMap.toMatrix' he
    rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id] at h
    change LinearMap.toMatrix' P * (LinearMap.toMatrix' (toLin' D) *
      LinearMap.toMatrix' Q) = 1 at h
    simpa using h
  have h := congrArg (fun A : Mat K D.rank => f.mapMatrix A) idm
  rw [map_one] at h
  change (LinearMap.toMatrix' P * (D * LinearMap.toMatrix' Q)).map f = 1 at h
  rw [Matrix.map_mul, Matrix.map_mul] at h
  apply le_antisymm (B0174.rank_map_le f D)
  have hl := (rank_mul_le_right ((LinearMap.toMatrix' P).map f)
    (D.map f * (LinearMap.toMatrix' Q).map f)).trans (rank_mul_le_left _ _)
  rwa [h, rank_one, Fintype.card_fin] at hl

theorem incident_edges : IncidentEdges.{u} := by
  classical
  intro V G v a b ha hb hab p hp hp2
  obtain ⟨T, X, Y, ht₁, ht₂, ht₃, hT, hX, hY, hx, hy, hxy, hty, hr, hf⟩ :=
    B0174.rationalTriplesFar.{u} p hp hp2
  let n := 11 * (p - 1) * (p ^ 2 + p)
  let A : V → UnitMat ℚ n := fun i =>
    if i = v then hT.unit else if i = a then hX.unit else if i = b then hY.unit else 1
  refine ⟨A, fun i h₁ h₂ h₃ => by simp [A, h₁, h₂, h₃], ?_⟩
  have av : (A v).val = T := by simp [A]
  have aa : (A a).val = X := by simp [A, ha.ne.symm]
  have ab : (A b).val = Y := by simp [A, hb.ne.symm, hab.symm]
  rw [av, aa, ab]
  refine ⟨ht₁, ht₂, ht₃, hx, hy, ?_⟩
  intro F _ _
  let f := algebraMap ℚ F
  let C := mapped f A
  have ev : (C v).val = T.map f := by simp [C, mapped, A, f]
  have ea : (C a).val = X.map f := by simp [C, mapped, A, ha.ne.symm, f]
  have eb : (C b).val = Y.map f := by simp [C, mapped, A, hb.ne.symm, hab.symm, f]
  constructor
  · intro i j
    have ht : (T.map f * X.map f - X.map f * T.map f).rank = 2 * (p ^ 2 + p) := by
      have e : (T * X - X * T).map f = T.map f * X.map f - X.map f * T.map f := by
        change f.mapMatrix (T * X - X * T) =
          f.mapMatrix T * f.mapMatrix X - f.mapMatrix X * f.mapMatrix T
        rw [map_sub, map_mul, map_mul]
      rw [← e, rank_scalar_extension, hr]
    have h₁ : T.map f * Y.map f = Y.map f * T.map f := by
      rw [← Matrix.map_mul, ← Matrix.map_mul, hty]
    have h₂ : X.map f * Y.map f = Y.map f * X.map f := by
      rw [← Matrix.map_mul, ← Matrix.map_mul, hxy]
    have outside (z : V) (x : z ≠ v) (y : z ≠ a) (w : z ≠ b) : (C z).val = 1 := by
      simp [C, mapped, A, x, y, w]
    change ((C i).val * (C j).val - (C j).val * (C i).val).rank = _
    by_cases iv : i = v
    · subst i
      by_cases ja : j = a
      · subst j
        simpa [ev, ea] using ht
      rcases eq_or_ne j v with rfl | jv
      · simp [ha.ne]
      rcases eq_or_ne j b with rfl | jb
      · simp [ev, eb, h₁, hab.symm, ha.ne]
      simp [outside j jv ja jb, ja, ha.ne]
    by_cases jv : j = v
    · subst j
      by_cases ia : i = a
      · subst i
        rw [ea, ev, B0174.rank_sub_comm]
        simpa using ht
      rcases eq_or_ne i b with rfl | ib
      · simp [eb, ev, h₁, hab.symm, ha.ne]
      simp [outside i iv ia ib, ia, ha.ne]
    rw [ite_eq_right (by tauto)]
    by_cases ia : i = a
    · rw [ia, ea]
      by_cases ja : j = a
      · simp [ja, ea]
      by_cases jb : j = b
      · simp [jb, eb, h₂]
      simp [outside j jv ja jb]
    by_cases ib : i = b
    · rw [ib, eb]
      by_cases ja : j = a
      · simp [ja, ea, h₂]
      by_cases jb : j = b
      · simp [jb, eb]
      simp [outside j jv ja jb]
    simp [outside i iv ia ib]
  · intro m P Q R hq hr'
    have h := hf F m P Q R hq hr'
    have hs : (n : ℝ) = 11 * ((p : ℝ) - 1) * ((p : ℝ) ^ 2 + p) := by
      unfold n
      push_cast [Nat.cast_sub hp.one_le]
      ring
    change rankGap * (n : ℝ) ≤
      ((max (Statements.dist (C v).val P)
        (max (Statements.dist (C a).val Q) (Statements.dist (C b).val R)) : ℕ) : ℝ)
    rw [ev, ea, eb, rankGap, one_div, inv_mul_eq_div, hs]
    simpa only [Statements.dist, f, Nat.cast_max] using h

end B0186
