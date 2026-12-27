module

public import B0166.Cone.PowerMaps
public import B0166.Multipliers.Open
public import B0166.Multipliers.Diagonal

@[expose] public section

noncomputable section

namespace B0166

open MvPolynomial Finset Module

variable {F A : Type*} [Field F] [AddCommGroup A] [Module F A] (μ : BilinearProduct F A)
  (V : Submodule F A) [FiniteDimensional F V]

def basisVec (y : Fin (finrank F V) → F) : A := ∑ k, y k • ((Module.finBasis F V) k : A)

theorem basisVec_eq (y : Fin (finrank F V) → F) :
    basisVec V y = (((Module.finBasis F V).equivFun.symm y : V) : A) := by
  rw [Basis.equivFun_symm_apply, Submodule.coe_sum]
  simp [basisVec]

theorem basisVec_mem (y : Fin (finrank F V) → F) : basisVec V y ∈ V := by
  rw [basisVec_eq]
  exact Submodule.coe_mem _

theorem basisVec_equivFun (u : V) : basisVec V ((Module.finBasis F V).equivFun u) = u := by
  rw [basisVec_eq, LinearEquiv.symm_apply_apply]

theorem basisVec_eq_zero {y : Fin (finrank F V) → F} (h : basisVec V y = 0) : y = 0 := by
  rw [basisVec_eq, Submodule.coe_eq_zero] at h
  have := congrArg (Module.finBasis F V).equivFun h
  rwa [LinearEquiv.apply_symm_apply, map_zero] at this

theorem basisVec_smul (t : F) (y : Fin (finrank F V) → F) :
    basisVec V (t • y) = t • basisVec V y := by
  simp [basisVec, smul_sum, smul_smul]

abbrev basisWord (a : ℕ) (w : Fin (a + 1) → Fin (finrank F V)) : A :=
  wordProductOf μ (fun k => ((Module.finBasis F V) k : A)) w

variable (a b : ℕ)

def mixedSpace : Submodule F A :=
  Submodule.span F (Set.range fun ww : (Fin (a + 1) → Fin (finrank F V)) ×
    (Fin (b + 1) → Fin (finrank F V)) => μ (basisWord μ V a ww.1) (basisWord μ V b ww.2))

instance : FiniteDimensional F (mixedSpace μ V a b) :=
  FiniteDimensional.span_of_finite F (Set.finite_range _)

theorem mixed_expansion (z y : Fin (finrank F V) → F) :
    μ (power μ (a + 1) (basisVec V z)) (power μ (b + 1) (basisVec V y)) =
      ∑ w, ∑ w', ((∏ l, z (w l)) * ∏ l, y (w' l)) • μ (basisWord μ V a w) (basisWord μ V b w') := by
  rw [basisVec, basisVec, power_sum_expansion, power_sum_expansion]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro w' _
  rw [mul_comm]

theorem mixed_mem (z y : Fin (finrank F V) → F) :
    μ (power μ (a + 1) (basisVec V z)) (power μ (b + 1) (basisVec V y)) ∈ mixedSpace μ V a b := by
  rw [mixed_expansion]
  exact Submodule.sum_mem _ fun w _ => Submodule.sum_mem _ fun w' _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(w, w'), rfl⟩)

def mixedProjection : A →ₗ[F] mixedSpace μ V a b :=
  (LinearMap.exists_extend (LinearMap.id : mixedSpace μ V a b →ₗ[F] mixedSpace μ V a b)).choose

theorem mixedProjection_apply {m : A} (hm : m ∈ mixedSpace μ V a b) :
    mixedProjection μ V a b m = ⟨m, hm⟩ := by
  have := congrArg (fun g => g ⟨m, hm⟩)
    (LinearMap.exists_extend
      (LinearMap.id : mixedSpace μ V a b →ₗ[F] mixedSpace μ V a b)).choose_spec
  simp at this
  exact this

def mixedCoord (j : Fin (finrank F (mixedSpace μ V a b))) : A →ₗ[F] F :=
  ((Module.finBasis F (mixedSpace μ V a b)).coord j).comp (mixedProjection μ V a b)

theorem mixedCoord_eq_zero {m : A} (hm : m ∈ mixedSpace μ V a b) :
    (∀ j, mixedCoord μ V a b j m = 0) ↔ m = 0 := by
  constructor
  · intro h
    have h' : (⟨m, hm⟩ : mixedSpace μ V a b) = 0 := by
      apply (Module.finBasis F (mixedSpace μ V a b)).ext_elem
      intro j
      have := h j
      simp only [mixedCoord, LinearMap.comp_apply, mixedProjection_apply μ V a b hm,
        Basis.coord_apply] at this
      simpa using this
    exact congrArg Subtype.val h'
  · rintro rfl j
    simp

def mixedGamma (j : Fin (finrank F (mixedSpace μ V a b))) (w : Fin (a + 1) → Fin (finrank F V))
    (w' : Fin (b + 1) → Fin (finrank F V)) : F :=
  mixedCoord μ V a b j (μ (basisWord μ V a w) (basisWord μ V b w'))

theorem mixedCoord_expansion (j : Fin (finrank F (mixedSpace μ V a b)))
    (z y : Fin (finrank F V) → F) :
    mixedCoord μ V a b j (μ (power μ (a + 1) (basisVec V z)) (power μ (b + 1) (basisVec V y))) =
      ∑ w, ∑ w', (∏ l, z (w l)) * (∏ l, y (w' l)) * mixedGamma μ V a b j w w' := by
  rw [mixed_expansion, map_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun w' _ => ?_
  rw [map_smul, smul_eq_mul]
  rfl

def outerForm (j : Fin (finrank F (mixedSpace μ V a b))) :
    MvPolynomial (Fin (finrank F V)) (MvPolynomial (Fin (finrank F V)) F) :=
  ∑ w : Fin (a + 1) → Fin (finrank F V), ∑ w' : Fin (b + 1) → Fin (finrank F V),
    C (C (mixedGamma μ V a b j w w') * ∏ l, X (w l)) * ∏ l, X (w' l)

theorem outerForm_eval (j : Fin (finrank F (mixedSpace μ V a b)))
    (z y : Fin (finrank F V) → F) :
    eval y (map (eval z) (outerForm μ V a b j)) =
      mixedCoord μ V a b j
        (μ (power μ (a + 1) (basisVec V z)) (power μ (b + 1) (basisVec V y))) := by
  rw [mixedCoord_expansion]
  simp only [outerForm, map_sum]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro w' _
  rw [map_mul, map_C, map_prod, eval_mul, eval_C, eval_prod, eval_mul, eval_C, eval_prod]
  simp only [map_X, eval_X]
  ring

theorem isHomogeneous_wordMonomial_ring {R : Type*} [CommSemiring R] {d m : ℕ}
    (w : Fin m → Fin d) (c : R) :
    (C c * ∏ j, X (w j) : MvPolynomial (Fin d) R).IsHomogeneous m := by
  have h := IsHomogeneous.prod (univ : Finset (Fin m))
    (fun j => (X (w j) : MvPolynomial (Fin d) R))
    (fun _ => 1) (fun j _ => isHomogeneous_X R (w j))
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  exact h.C_mul c

theorem outerForm_homogeneous (j : Fin (finrank F (mixedSpace μ V a b))) :
    (outerForm μ V a b j).IsHomogeneous (b + 1) := by
  refine IsHomogeneous.sum _ _ _ fun w _ => IsHomogeneous.sum _ _ _ fun w' _ => ?_
  exact isHomogeneous_wordMonomial_ring w' _

def jointForm (j : Fin (finrank F (mixedSpace μ V a b))) :
    MvPolynomial (Fin (finrank F V + finrank F V)) F :=
  ∑ w : Fin (a + 1) → Fin (finrank F V), ∑ w' : Fin (b + 1) → Fin (finrank F V),
    C (mixedGamma μ V a b j w w') * (∏ l, X (Fin.castAdd (finrank F V) (w l))) *
      ∏ l, X (Fin.natAdd (finrank F V) (w' l))

theorem jointForm_eval (j : Fin (finrank F (mixedSpace μ V a b)))
    (z y : Fin (finrank F V) → F) :
    eval (Fin.append z y) (jointForm μ V a b j) =
      mixedCoord μ V a b j
        (μ (power μ (a + 1) (basisVec V z)) (power μ (b + 1) (basisVec V y))) := by
  rw [mixedCoord_expansion]
  simp only [jointForm, map_sum, eval_mul, eval_C, eval_prod, eval_X, Fin.append_left,
    Fin.append_right]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro w' _
  ring

theorem jointForm_homogeneous (j : Fin (finrank F (mixedSpace μ V a b))) :
    (jointForm μ V a b j).IsHomogeneous ((a + 1) + (b + 1)) := by
  refine IsHomogeneous.sum _ _ _ fun w _ => IsHomogeneous.sum _ _ _ fun w' _ => ?_
  have h1 := isHomogeneous_wordMonomial (F := F) (d := finrank F V + finrank F V)
    (fun l => Fin.castAdd (finrank F V) (w l)) (mixedGamma μ V a b j w w')
  have h2 := isHomogeneous_wordMonomial (F := F) (d := finrank F V + finrank F V)
    (fun l => Fin.natAdd (finrank F V) (w' l)) 1
  simp only [C_1, one_mul] at h2
  exact h1.mul h2

end B0166
