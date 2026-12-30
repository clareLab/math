module

public import B0194.Analysis.Dimension

@[expose] public noncomputable section

namespace B0194

open scoped InnerProductSpace InnerProduct Classical

section Coordinates

variable {ι ι' κ G : Type*} [Group G]

omit [Group G] in
theorem coordinateExtend_apply_self (e : ι → ι') (he : Function.Injective e) (y : L2 (ι × G))
    (i : ι) (g : G) : (coordinateExtend e he y : ι' × G → ℂ) (e i, g) = (y : ι × G → ℂ) (i, g) :=
  l2Extend_apply_self _ _ y (i, g)

omit [Group G] in
theorem coordinateExtend_apply_of_not_mem (e : ι → ι') (he : Function.Injective e)
    (y : L2 (ι × G)) (i' : ι') (hi : ∀ i, e i ≠ i') (g : G) :
    (coordinateExtend e he y : ι' × G → ℂ) (i', g) = 0 :=
  l2Extend_apply_of_not_mem _ _ y (i', g) fun b hb => hi b.1 (Prod.ext_iff.1 hb).1

omit [Group G] in
theorem coordinateRestrict_apply (e : ι → ι') (he : Function.Injective e) (x : L2 (ι' × G))
    (i : ι) (g : G) : (coordinateRestrict e he x : ι × G → ℂ) (i, g) = (x : ι' × G → ℂ) (e i, g) :=
  rfl

omit [Group G] in
theorem coordinateRestrict_coordinateExtend (e : ι → ι') (he : Function.Injective e)
    (y : L2 (ι × G)) : coordinateRestrict e he (coordinateExtend e he y) = y :=
  l2Restrict_l2Extend _ _ y

omit [Group G] in
theorem coordinateRestrict_coordinateExtend_of_ne (e : ι → ι') (he : Function.Injective e)
    (f : κ → ι') (hf : Function.Injective f) (hef : ∀ i j, e i ≠ f j) (y : L2 (ι × G)) :
    coordinateRestrict f hf (coordinateExtend e he y) = 0 :=
  lp.ext (funext fun p => by
    rw [coordinateRestrict_apply, coordinateExtend_apply_of_not_mem e he y _ fun i => hef i p.1]
    rfl)

theorem coordinateRestrict_commutes (e : ι → ι') (he : Function.Injective e) :
    CommutesWithRightTranslations (coordinateRestrict (G := G) e he) :=
  fun _ _ => rfl

theorem coordinateExtend_commutes (e : ι → ι') (he : Function.Injective e) :
    CommutesWithRightTranslations (coordinateExtend (G := G) e he) :=
  (coordinateRestrict_commutes e he).adjoint

omit [Group G] in
theorem inner_coordinateExtend_right (e : ι → ι') (he : Function.Injective e)
    (v : L2 (ι' × G)) (u : L2 (ι × G)) :
    ⟪v, coordinateExtend e he u⟫_ℂ = ⟪coordinateRestrict e he v, u⟫_ℂ :=
  inner_l2Extend_right _ _ v u

end Coordinates

section Invariant

variable {ι κ G : Type*} [Group G]

theorem mem_closure_of_invariant {V : Submodule ℂ (L2 (ι × G))}
    (hV : ∀ (h : G) (v : L2 (ι × G)), v ∈ V → rightTranslate h v ∈ V) (h : G)
    {v : L2 (ι × G)} (hv : v ∈ V.topologicalClosure) :
    rightTranslate h v ∈ V.topologicalClosure := by
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hv ⊢
  exact map_mem_closure (rightTranslate h).continuous hv fun u hu => hV h u hu

theorem range_invariant {T : L2 (κ × G) →L[ℂ] L2 (ι × G)} (hT : CommutesWithRightTranslations T)
    (h : G) (v : L2 (ι × G)) (hv : v ∈ T.range) : rightTranslate h v ∈ T.range := by
  obtain ⟨x, rfl⟩ := hv
  exact ⟨rightTranslate h x, hT h x⟩

theorem starProjection_commutes (V : Submodule ℂ (L2 (ι × G))) [V.HasOrthogonalProjection]
    (hV : ∀ (h : G) (v : L2 (ι × G)), v ∈ V → rightTranslate h v ∈ V) :
    CommutesWithRightTranslations V.starProjection := by
  intro h x
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact hV h _ (V.starProjection_apply_mem x)
  · intro w hw
    rw [← map_sub, inner_rightTranslate_left]
    exact V.starProjection_inner_eq_zero x _ (hV h⁻¹ w hw)

end Invariant

section Fin

theorem castAdd_ne_natAdd {m s : ℕ} (i : Fin m) (j : Fin s) : Fin.castAdd s i ≠ Fin.natAdd m j := by
  intro h
  have h1 := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at h1
  have := i.isLt
  omega

variable {G : Type*} [Group G] {R : Type*} [Zero R]

theorem upperTriangular_apply_castAdd_castAdd {m n s t : ℕ} (A : Mat R m n) (C : Mat R m t)
    (B : Mat R s t) (i : Fin m) (j : Fin n) :
    upperTriangular A C B (Fin.castAdd s i) (Fin.castAdd t j) = A i j := by
  simp [upperTriangular]

theorem upperTriangular_apply_castAdd_natAdd {m n s t : ℕ} (A : Mat R m n) (C : Mat R m t)
    (B : Mat R s t) (i : Fin m) (k : Fin t) :
    upperTriangular A C B (Fin.castAdd s i) (Fin.natAdd n k) = C i k := by
  simp [upperTriangular]

theorem upperTriangular_apply_natAdd_castAdd {m n s t : ℕ} (A : Mat R m n) (C : Mat R m t)
    (B : Mat R s t) (j' : Fin s) (j : Fin n) :
    upperTriangular A C B (Fin.natAdd m j') (Fin.castAdd t j) = 0 := by
  simp [upperTriangular]

theorem upperTriangular_apply_natAdd_natAdd {m n s t : ℕ} (A : Mat R m n) (C : Mat R m t)
    (B : Mat R s t) (j' : Fin s) (k : Fin t) :
    upperTriangular A C B (Fin.natAdd m j') (Fin.natAdd n k) = B j' k := by
  simp [upperTriangular]

end Fin

section BlockOperators

variable {G : Type*} [Group G]

def extendLeft (m s : ℕ) : L2 (Fin m × G) →L[ℂ] L2 (Fin (m + s) × G) :=
  coordinateExtend (Fin.castAdd s) (Fin.castAdd_injective m s)

def extendRight (m s : ℕ) : L2 (Fin s × G) →L[ℂ] L2 (Fin (m + s) × G) :=
  coordinateExtend (Fin.natAdd m) (Fin.natAdd_injective s m)

def restrictLeft (m s : ℕ) : L2 (Fin (m + s) × G) →L[ℂ] L2 (Fin m × G) :=
  coordinateRestrict (Fin.castAdd s) (Fin.castAdd_injective m s)

def restrictRight (m s : ℕ) : L2 (Fin (m + s) × G) →L[ℂ] L2 (Fin s × G) :=
  coordinateRestrict (Fin.natAdd m) (Fin.natAdd_injective s m)

omit [Group G] in
theorem restrictLeft_extendLeft (m s : ℕ) (y : L2 (Fin m × G)) :
    restrictLeft m s (extendLeft m s y) = y :=
  coordinateRestrict_coordinateExtend _ _ y

omit [Group G] in
theorem restrictRight_extendRight (m s : ℕ) (y : L2 (Fin s × G)) :
    restrictRight m s (extendRight m s y) = y :=
  coordinateRestrict_coordinateExtend _ _ y

omit [Group G] in
theorem restrictRight_extendLeft (m s : ℕ) (y : L2 (Fin m × G)) :
    restrictRight m s (extendLeft m s y) = 0 :=
  coordinateRestrict_coordinateExtend_of_ne _ _ _ _ castAdd_ne_natAdd y

omit [Group G] in
theorem restrictLeft_extendRight (m s : ℕ) (y : L2 (Fin s × G)) :
    restrictLeft m s (extendRight m s y) = 0 :=
  coordinateRestrict_coordinateExtend_of_ne _ _ _ _ (fun j i h => castAdd_ne_natAdd i j h.symm) y

theorem convolveCLM_upperTriangular {m n s t : ℕ} (A : Mat (MonoidAlgebra ℂ G) m n)
    (C : Mat (MonoidAlgebra ℂ G) m t) (B : Mat (MonoidAlgebra ℂ G) s t) (x : L2 (Fin (n + t) × G)) :
    convolveCLM (upperTriangular A C B) x =
      extendLeft m s (convolveCLM A (restrictLeft n t x)) +
        extendLeft m s (convolveCLM C (restrictRight n t x)) +
          extendRight m s (convolveCLM B (restrictRight n t x)) := by
  refine lp.ext (funext fun p => ?_)
  obtain ⟨p, g⟩ := p
  simp only [lp.coeFn_add, Pi.add_apply]
  rw [convolveCLM_apply, convolve_eq_sum_lmul, Fin.sum_univ_add]
  induction p using Fin.addCases with
  | left i =>
    rw [extendLeft, extendRight, coordinateExtend_apply_self,
      coordinateExtend_apply_self,
      coordinateExtend_apply_of_not_mem _ _ _ _ fun j h => castAdd_ne_natAdd i j h.symm,
      add_zero, convolveCLM_apply, convolveCLM_apply, convolve_eq_sum_lmul, convolve_eq_sum_lmul]
    simp only [upperTriangular_apply_castAdd_castAdd, upperTriangular_apply_castAdd_natAdd]
    rfl
  | right j' =>
    rw [extendLeft, extendRight,
      coordinateExtend_apply_of_not_mem _ _ _ _ fun i => castAdd_ne_natAdd i j',
      coordinateExtend_apply_of_not_mem _ _ _ _ fun i => castAdd_ne_natAdd i j',
      coordinateExtend_apply_self, zero_add, zero_add, convolveCLM_apply, convolve_eq_sum_lmul]
    simp only [upperTriangular_apply_natAdd_castAdd, upperTriangular_apply_natAdd_natAdd,
      lmul_zero_left, Pi.zero_apply, Finset.sum_const_zero, zero_add]
    rfl

end BlockOperators

end B0194
