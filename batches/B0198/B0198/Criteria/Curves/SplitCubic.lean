module

public import B0198.Corollaries
public import B0198.Criteria.Curves.TwoTorsion

@[expose] public section

noncomputable section

namespace B0198.Criteria

open B0198.Twists WeierstrassCurve.Affine
open scoped Classical

section Equivalence

variable {K : Type*} [Field K] {W₁ W₂ : WeierstrassCurve K}

def pointEquiv (h : W₁ = W₂) : W₁.toAffine.Point ≃+ W₂.toAffine.Point := by
  subst h
  exact AddEquiv.refl _

theorem pointEquiv_some (h : W₁ = W₂) {x y : K} (hxy : W₁.toAffine.Nonsingular x y)
    (hxy' : W₂.toAffine.Nonsingular x y) : pointEquiv h (.some _ _ hxy) = .some _ _ hxy' := by
  subst h
  rfl

theorem pointEquiv_symm_some (h : W₁ = W₂) {x y : K} (hxy : W₁.toAffine.Nonsingular x y)
    (hxy' : W₂.toAffine.Nonsingular x y) :
    (pointEquiv h).symm (.some _ _ hxy') = .some _ _ hxy := by
  subst h
  rfl

end Equivalence

section Curve

variable {F : Type} [Field F] (L : Type) [Field L] [Algebra F L] (a b : ℚ)

theorem hasCubicRoots_splitCubic [CharZero L] :
    HasCubicRoots ((splitCubic F a b).baseChange L) 0 (a : L) (b : L) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [splitCubic, map_ratCast]

theorem isElliptic_splitCubic [CharZero F] (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    (splitCubic F a b).IsElliptic := ⟨by
  rw [isUnit_iff_ne_zero]
  have e : (splitCubic F a b).Δ = ((16 * a ^ 2 * b ^ 2 * (a - b) ^ 2 : ℚ) : F) := by
    simp only [splitCubic, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    push_cast
    ring
  rw [e, Rat.cast_ne_zero]
  have : a - b ≠ 0 := sub_ne_zero.mpr hab
  positivity⟩

variable [Algebra ℚ L] [CharZero L]

theorem baseChange_splitCubic :
    (splitCubic F a b).baseChange L = (splitCubic ℚ a b).baseChange L := by
  ext <;> simp [splitCubic, map_ratCast]

theorem nonsingular_conjugate (τ : Gal(L/ℚ)) {x y : L}
    (h : ((splitCubic F a b).baseChange L).toAffine.Nonsingular x y) :
    ((splitCubic F a b).baseChange L).toAffine.Nonsingular (τ x) (τ y) := by
  rw [baseChange_splitCubic] at h ⊢
  exact ((splitCubic ℚ a b).toAffine.baseChange_nonsingular (S := ℚ) (A := L) (B := L)
    (f := τ.toAlgHom)
    τ.toAlgHom.injective x y).mpr h

def conjugation (τ : Gal(L/ℚ)) :
    geometricPoints L (splitCubic F a b) →+ geometricPoints L (splitCubic F a b) :=
  (pointEquiv (baseChange_splitCubic L a b)).symm.toAddMonoidHom.comp
    ((Point.map (W' := splitCubic ℚ a b) (S := ℚ) (F := L) (K := L) τ.toAlgHom).comp
      (pointEquiv (baseChange_splitCubic L a b)).toAddMonoidHom)

variable {L a b}

theorem conjugation_some (τ : Gal(L/ℚ)) {x y : L}
    (h : ((splitCubic F a b).baseChange L).toAffine.Nonsingular x y)
    (h' : ((splitCubic F a b).baseChange L).toAffine.Nonsingular (τ x) (τ y)) :
    conjugation L a b τ (.some _ _ h) = .some _ _ h' := by
  have h1 : ((splitCubic ℚ a b).baseChange L).toAffine.Nonsingular x y :=
    baseChange_splitCubic (F := F) L a b ▸ h
  show (pointEquiv (baseChange_splitCubic (F := F) L a b)).symm
    (Point.map (W' := splitCubic ℚ a b) (S := ℚ) (F := L) (K := L) τ.toAlgHom
      (pointEquiv (baseChange_splitCubic (F := F) L a b) (.some _ _ h))) = _
  rw [pointEquiv_some _ h h1, Point.map_some]
  exact pointEquiv_symm_some _ h' _

theorem conjugation_one (P : geometricPoints L (splitCubic F a b)) :
    conjugation L a b 1 P = P := by
  rcases P with _ | ⟨x, y, h⟩
  · exact map_zero _
  · rw [conjugation_some 1 h (nonsingular_conjugate L a b 1 h)]
    rfl

theorem conjugation_mul (τ₁ τ₂ : Gal(L/ℚ)) (P : geometricPoints L (splitCubic F a b)) :
    conjugation L a b (τ₁ * τ₂) P = conjugation L a b τ₁ (conjugation L a b τ₂ P) := by
  rcases P with _ | ⟨x, y, h⟩
  · change conjugation L a b (τ₁ * τ₂) 0 = conjugation L a b τ₁ (conjugation L a b τ₂ 0)
    simp only [map_zero]
  · rw [conjugation_some τ₂ h (nonsingular_conjugate L a b τ₂ h),
      conjugation_some τ₁ _ (nonsingular_conjugate L a b τ₁ (nonsingular_conjugate L a b τ₂ h)),
      conjugation_some (τ₁ * τ₂) h (nonsingular_conjugate L a b _ h)]
    rfl

theorem conjugation_root (τ : Gal(L/ℚ)) (r : ℚ)
    (h : ((splitCubic F a b).baseChange L).toAffine.Nonsingular (r : L) 0) :
    conjugation L a b τ (.some _ _ h) = .some _ _ h := by
  rw [conjugation_some τ h (nonsingular_conjugate L a b τ h), Point.some.injEq]
  exact ⟨map_ratCast τ r, map_zero τ⟩

theorem galoisAction_eq_conjugation [CharZero F] [IsScalarTower ℚ F L] (σ : Gal(L/F))
    (P : geometricPoints L (splitCubic F a b)) :
    galoisAction L (splitCubic F a b) σ P = conjugation L a b (σ.restrictScalars ℚ) P := by
  rcases P with _ | ⟨x, y, h⟩
  · change galoisAction L (splitCubic F a b) σ 0 = conjugation L a b (σ.restrictScalars ℚ) 0
    simp only [map_zero]
  · rw [conjugation_some _ h (nonsingular_conjugate L a b _ h)]
    rfl

variable (L a b)

def conjugationAt (k : ℕ) : Gal(L/ℚ) →* AddMonoid.End (torsion L (splitCubic F a b) k) where
  toFun τ :=
    { toFun := fun P => ⟨conjugation L a b τ P.1, by
        have h : 2 ^ k • P.1 = 0 := P.2
        change 2 ^ k • conjugation L a b τ P.1 = 0
        rw [← map_nsmul, h, map_zero]⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun P Q => Subtype.ext (map_add _ _ _) }
  map_one' := by
    refine AddMonoidHom.ext fun P => Subtype.ext ?_
    exact conjugation_one P.1
  map_mul' τ₁ τ₂ := by
    refine AddMonoidHom.ext fun P => Subtype.ext ?_
    exact conjugation_mul τ₁ τ₂ P.1

theorem conjugationAt_apply (k : ℕ) (τ : Gal(L/ℚ)) (P : torsion L (splitCubic F a b) k) :
    (conjugationAt L a b k τ P).1 = conjugation L a b τ P.1 :=
  rfl

end Curve

section Action

variable {F : Type} [Field F] (L : Type) [Field L] [Algebra F L] (E : WeierstrassCurve F)

theorem galoisAction_mul (σ τ : Gal(L/F)) (P : geometricPoints L E) :
    galoisAction L E (σ * τ) P = galoisAction L E σ (galoisAction L E τ P) := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · rfl

def torsionHom (k : ℕ) : Gal(L/F) →* AddMonoid.End (torsion L E k) where
  toFun σ := torsionAction L E k σ
  map_one' := by
    refine AddMonoidHom.ext fun P => Subtype.ext ?_
    rcases P with ⟨_ | ⟨_, _, _⟩, _⟩
    · rfl
    · rfl
  map_mul' σ τ := by
    refine AddMonoidHom.ext fun P => Subtype.ext ?_
    exact galoisAction_mul L E σ τ P.1

end Action

end B0198.Criteria
