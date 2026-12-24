module

public import B0096.Construction.Acyclicity
public import B0096.Construction.Finiteness
public import B0096.Homology.Descent

@[expose] public section

namespace B0096

noncomputable section

open Finsupp PrecubicalSet Pointwise

variable {r : ℕ} {V : Type} [DecidableEq V] [MulAction (FreeGroup (Fin r)) V]
  {L : AbstractSimplicialComplex V} (R : ℕ)

local notation "𝒴" => salvettiComplex (subdivisionGraph L) (subdivisionGraph_adj_iff L)

local notation "𝒵" => cubeComplex r L R

variable (k : Type) [Field k] (hL : IsInvariant (FreeGroup (Fin r)) L)
  (Γ' : Subgroup (FreeGroup (Fin r)))

theorem strictAnti_faceSmul {m : ℕ} {σ : Fin m → L.faces} (hσ : StrictAnti σ)
    (γ : FreeGroup (Fin r)) : StrictAnti fun j => faceSmul hL γ (σ j) := fun i j hij => by
  change γ • (σ j).1 < γ • (σ i).1
  rw [smul_finset_lt_smul_finset_iff]
  exact hσ hij

variable [hf : Fact (∀ (g : FreeGroup (Fin r)) (v : V), g • v = v → g = 1)]

theorem isTreeVertex_smul {m : ℕ} {σ : Fin m → L.faces} {t : FreeGroup (Fin r)}
    (ht : IsTreeVertex R σ t) (γ : FreeGroup (Fin r)) :
    IsTreeVertex R (fun j => faceSmul hL γ (σ j)) (γ * t) :=
  fun j => (mul_mem_treeSet_iff hf.out γ t (σ j).1).2 (ht j)

theorem isTreeEdge_smul_iff {m : ℕ} {σ : Fin m → L.faces} {e : FreeGroup (Fin r) × Fin r}
    (γ : FreeGroup (Fin r)) :
    IsTreeEdge R (fun j => faceSmul hL γ (σ j)) (γ * e.1, e.2) ↔ IsTreeEdge R σ e := by
  refine forall_congr' fun j => ?_
  change γ * e.1 ∈ treeSet R (γ • (σ j).1) ∧ γ * e.1 * FreeGroup.of e.2 ∈ treeSet R (γ • (σ j).1) ↔
    e.1 ∈ treeSet R (σ j).1 ∧ e.1 * FreeGroup.of e.2 ∈ treeSet R (σ j).1
  rw [mul_assoc, mul_mem_treeSet_iff hf.out, mul_mem_treeSet_iff hf.out]

theorem smul_horizontalCube (g : SemidirectGroup hL Γ') {m : ℕ} (σ : Fin m → L.faces)
    (a : RightAngledArtinGroup (subdivisionGraph L)) (hσ : StrictAnti σ) (t : FreeGroup (Fin r))
    (ht : IsTreeVertex R σ t) :
    g • horizontalCube R σ a hσ t ht = horizontalCube R (fun j => faceSmul hL g.right (σ j))
      (g.left * artinAction L hL g.right a) (strictAnti_faceSmul hL hσ _)
      ((g.right : FreeGroup (Fin r)) * t)
      (isTreeVertex_smul R hL ht _) :=
  rfl

theorem smul_verticalCube (g : SemidirectGroup hL Γ') {m : ℕ} (σ : Fin m → L.faces)
    (a : RightAngledArtinGroup (subdivisionGraph L)) (hσ : StrictAnti σ)
    (e : FreeGroup (Fin r) × Fin r) (he : IsTreeEdge R σ e) :
    g • verticalCube R σ a hσ e he = verticalCube R (fun j => faceSmul hL g.right (σ j))
      (g.left * artinAction L hL g.right a) (strictAnti_faceSmul hL hσ _)
      ((g.right : FreeGroup (Fin r)) * e.1, e.2)
      ((isTreeEdge_smul_iff R hL _).2 he) := by
  apply Subtype.ext
  refine Prod.ext rfl (funext fun j => ?_)
  change labelSmul hL g.right (verticalLabels σ e.2 j) =
    verticalLabels (fun j => faceSmul hL g.right (σ j)) e.2 j
  induction j using Fin.lastCases with
  | last => rw [verticalLabels_last, verticalLabels_last]; rfl
  | cast j => rw [verticalLabels_castSucc, verticalLabels_castSucc]; rfl

theorem edgeLift_leftTranslation (g : SemidirectGroup hL Γ') {m : ℕ} (σ : Fin m → L.faces)
    (a : RightAngledArtinGroup (subdivisionGraph L)) (hσ : StrictAnti σ)
    (w : FreeGroup (Fin r) × Fin r →₀ k) :
    actionMap g (edgeLift R k σ a hσ w) = edgeLift R k (fun j => faceSmul hL g.right (σ j))
      (g.left * artinAction L hL g.right a) (strictAnti_faceSmul hL hσ _)
      (leftTranslation k (g.right : FreeGroup (Fin r)) w) := by
  have e : (actionMap g).comp (edgeLift R k σ a hσ) =
      (edgeLift R k (fun j => faceSmul hL g.right (σ j)) (g.left * artinAction L hL g.right a)
        (strictAnti_faceSmul hL hσ _)).comp
        (leftTranslation k (g.right : FreeGroup (Fin r))).toLinearMap :=
    linearMap_ext_single fun (e : FreeGroup (Fin r) × Fin r) => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, leftTranslation_single]
      by_cases he : IsTreeEdge R σ e
      · rw [edgeLift_single R k σ a hσ he, actionMap_single, smul_verticalCube,
          edgeLift_single R k _ _ _ ((isTreeEdge_smul_iff R hL _).2 he)]
      · rw [edgeLift_single_of_not R k σ a hσ he, map_zero,
          edgeLift_single_of_not R k _ _ _ (mt (isTreeEdge_smul_iff R hL _).1 he)]
  exact DFunLike.congr_fun e w

theorem isEquivariant_horizontalProjection (n : ℕ) :
    IsEquivariant (H := SemidirectGroup hL Γ') (horizontalProjection (r := r) (L := L) R k n) := by
  classical
  refine isEquivariant_of_single fun g x => ?_
  by_cases h : IsHorizontal R x
  · rw [horizontalProjection_single_of_isHorizontal R k ((isHorizontal_smul R hL Γ' g x).2 h),
      horizontalProjection_single_of_isHorizontal R k h, actionMap_single]
  · rw [horizontalProjection_single_of_not_isHorizontal R k
      (mt (isHorizontal_smul R hL Γ' g x).1 h),
      horizontalProjection_single_of_not_isHorizontal R k h, map_zero]

theorem isEquivariant_verticalMap (n : ℕ) :
    IsEquivariant (H := SemidirectGroup hL Γ') (verticalMap R k hL (n + 1)) := by
  classical
  refine isEquivariant_of_single fun g x => ?_
  by_cases h : IsHorizontal R x
  · obtain ⟨σ, a, hσ, t, ht, rfl⟩ := eq_horizontalCube R x h
    have e : foxDerivative k ((g.right : FreeGroup (Fin r)) * t) -
        foxDerivative k ((g.right : FreeGroup (Fin r)) * chainBase hL σ) =
        leftTranslation k (g.right : FreeGroup (Fin r))
          (foxDerivative k t - foxDerivative k (chainBase hL σ)) := by
      rw [foxDerivative_mul, foxDerivative_mul, map_sub, add_sub_add_left_eq_sub]
    rw [smul_horizontalCube, verticalMap_horizontalCube, verticalMap_horizontalCube, map_smul,
      edgeLift_leftTranslation, chainBase_faceSmul hL hf.out, e]
  · rw [verticalMap_single_of_not_isHorizontal R k hL (mt (isHorizontal_smul R hL Γ' g x).1 h),
      verticalMap_single_of_not_isHorizontal R k hL h, map_zero]

theorem cube_free {n : ℕ} (g : SemidirectGroup hL Γ') (x : (𝒵).cube n) (h : g • x = x) :
    g = 1 := by
  have h1 : vertexSmul hL Γ' g x.1.1 = x.1.1 := congrArg (fun y => y.1.1) h
  have hr : g.right = 1 := Subtype.ext (by
    have := congrArg Prod.snd h1
    simpa [vertexSmul] using this)
  have hl : g.left = 1 := by
    have := congrArg Prod.fst h1
    simpa [vertexSmul, hr] using this
  exact SemidirectProduct.ext hl hr

def baseCube : (𝒵).cube 0 :=
  ⟨((1, 1), Fin.elim0), fun j => j.elim0, fun j => j.elim0⟩

variable {R₀ : ℕ} (hR₀ : ∀ s ∈ L.faces, ∀ u ∈ s, ∀ w ∈ s,
    ((orbitCoordinate (Γ := FreeGroup (Fin r)) u)⁻¹ * orbitCoordinate w).norm ≤ R₀)
  (hR : R₀ ≤ R)

include hR₀ hR in
theorem groupBetti_eq_betti (Λ : Subgroup (SemidirectGroup hL Γ')) (q : ℕ) :
    groupBetti k Λ q =
      betti (C := fun n => MulAction.orbitRel.Quotient Λ ((𝒵).cube n) →₀ k)
        (fun n => descend Λ (cubicalBoundary k 𝒵 n)) q :=
  finrank_groupHomology_eq_betti (Ξ := fun n => (𝒵).cube n)
    (fun _ g x h => cube_free R hL Γ' g x h) (isEquivariant_cubeBoundary R k hL Γ')
    (isComplex_cubicalBoundary (k := k) (X := 𝒵)) (fun v => augmentation_cubicalBoundary_zero v)
    ⟨baseCube R⟩ (fun z hz => cube_exists_boundary_zero R k hL hR₀ hR z hz)
    (fun n z hz => cube_exists_boundary R k hL hR₀ hR n z hz) Λ q

omit hf in
theorem liftCube_injective {n : ℕ} : Function.Injective (liftCube (n := n) R hL) := by
  intro y y' h
  apply Subtype.ext
  exact Prod.ext (congrArg (fun x => x.1.1.1) h)
    (funext fun j => Sum.inl_injective (congrFun (congrArg (fun x => x.1.2) h) j))

omit hf in
theorem finite_salvetti_orbits_zero :
    Finite (MulAction.orbitRel.Quotient (SemidirectGroup hL Γ') ((𝒴).cube 0)) := by
  refine @Finite.of_subsingleton _ ⟨fun o o' => ?_⟩
  induction o using Quotient.inductionOn with
  | h y =>
  induction o' using Quotient.inductionOn with
  | h y' =>
  refine Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2
    ⟨SemidirectProduct.inl (y.1.1 * y'.1.1⁻¹),
      Subtype.ext (Prod.ext ?_ (funext fun j => j.elim0))⟩))
  change y.1.1 * y'.1.1⁻¹ * artinAction L hL ((1 : Γ') : FreeGroup (Fin r)) y'.1.1 = y.1.1
  simp

theorem finite_salvetti_orbits (horb : Finite (MulAction.orbitRel.Quotient (FreeGroup (Fin r)) V))
    (hloc : ∀ v : V, {s | s ∈ L.faces ∧ v ∈ s}.Finite) [Γ'.FiniteIndex] (n : ℕ) :
    Finite (MulAction.orbitRel.Quotient (SemidirectGroup hL Γ') ((𝒴).cube n)) := by
  cases n with
  | zero => exact finite_salvetti_orbits_zero hL Γ'
  | succ n =>
    have := finite_orbits hL hf.out horb hloc Γ' 0 (n + 1)
    refine Finite.of_injective (β := MulAction.orbitRel.Quotient (SemidirectGroup hL Γ')
      ((cubeComplex r L 0).cube (n + 1))) (Quotient.map (liftCube 0 hL) fun y y' h => ?_) ?_
    · obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 h)
      exact MulAction.orbitRel_apply.2
        (MulAction.mem_orbit_iff.2 ⟨g, (liftCube_smul 0 hL Γ' g y').symm⟩)
    · intro o o' h
      induction o using Quotient.inductionOn with
      | h y =>
      induction o' using Quotient.inductionOn with
      | h y' =>
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact h))
      rw [← liftCube_smul] at hg
      refine Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2 ⟨g, ?_⟩))
      exact liftCube_injective 0 hL hg

theorem finite_cube_orbits (horb : Finite (MulAction.orbitRel.Quotient (FreeGroup (Fin r)) V))
    (hloc : ∀ v : V, {s | s ∈ L.faces ∧ v ∈ s}.Finite) [Γ'.FiniteIndex] (n : ℕ) :
    Finite (MulAction.orbitRel.Quotient (SemidirectGroup hL Γ') ((𝒵).cube n)) :=
  finite_orbits hL hf.out horb hloc Γ' R n

include hR₀ hR in
theorem isExactOnKernelAt_descend (Λ : Subgroup (SemidirectGroup hL Γ')) (m : ℕ) :
    IsExactOnKernelAt (C := fun n => MulAction.orbitRel.Quotient Λ ((𝒵).cube n) →₀ k)
      (fun n => descend Λ (cubicalBoundary k 𝒵 n)) (fun n => descend Λ (collapse R k n))
      (m + 2) := by
  have hP := isEquivariant_horizontalProjection R k hL Γ'
  have hd := isEquivariant_cubeBoundary R k hL Γ'
  refine isExactOnKernelAt_succ (fun n => descend Λ (horizontalProjection R k n))
    (fun n => descend Λ (liftMap R k hL n)) (fun n => descend Λ (verticalMap R k hL n))
    (isComplex_descend Λ hd (isComplex_cubicalBoundary (k := k) (X := 𝒵))) (m + 1) ?_ ?_ ?_
  · have := congrArg (descend Λ) (horizontalProjection_boundary_verticalMap R k hL hR₀ hR (m + 2))
    rwa [descend_comp Λ (hP _), descend_comp Λ (hd _), descend_sub,
      descend_comp Λ (isEquivariant_liftMap R k hL Γ' (m + 1))] at this
  · have := congrArg (descend Λ) (verticalMap_horizontalProjection_boundary R k hL (m + 1))
    rwa [descend_comp Λ (isEquivariant_verticalMap R k hL Γ' m), descend_comp Λ (hP _),
      descend_comp Λ (hd _), descend_sub, descend_id] at this
  · have := congrArg (descend Λ) (collapse_verticalMap R k hL (m + 2))
    rwa [descend_comp Λ (isEquivariant_collapse R k hL Γ' _), descend_zero] at this

include hR₀ hR in
theorem betti_descend_collapse (horb : Finite (MulAction.orbitRel.Quotient (FreeGroup (Fin r)) V))
    (hloc : ∀ v : V, {s | s ∈ L.faces ∧ v ∈ s}.Finite) [Γ'.FiniteIndex]
    (Λ : Subgroup (SemidirectGroup hL Γ')) [Λ.Normal] [Λ.FiniteIndex] (n : ℕ) :
    betti (C := fun n => MulAction.orbitRel.Quotient Λ ((𝒵).cube n) →₀ k)
        (fun n => descend Λ (cubicalBoundary k 𝒵 n)) (n + 3) =
      betti (C := fun n => MulAction.orbitRel.Quotient Λ ((𝒴).cube n) →₀ k)
        (fun n => descend Λ (cubicalBoundary k 𝒴 n)) (n + 3) := by
  have hZ : ∀ m, Finite (MulAction.orbitRel.Quotient Λ ((𝒵).cube m)) := fun m => by
    have := finite_cube_orbits R hL Γ' horb hloc m
    exact finite_orbitRel_subgroup Λ
  have hY : ∀ m, Finite (MulAction.orbitRel.Quotient Λ ((𝒴).cube m)) := fun m => by
    have := finite_salvetti_orbits hL Γ' horb hloc m
    exact finite_orbitRel_subgroup Λ
  exact IsChainMap.betti_eq
    (isComplex_descend Λ (isEquivariant_cubeBoundary R k hL Γ')
      (isComplex_cubicalBoundary (k := k) (X := 𝒵)))
    (isChainMap_descend Λ (isEquivariant_cubeBoundary R k hL Γ')
      (isEquivariant_salvettiBoundary k hL Γ') (isEquivariant_collapse R k hL Γ')
      (fun n => collapse_comp_cubicalBoundary R k n))
    (fun n => descend_surjective Λ (isEquivariant_collapse R k hL Γ' n)
      (collapse_surjective R k hL n)) (n + 2)
    (isExactOnKernelAt_descend R k hL Γ' hR₀ hR Λ n)
    (isExactOnKernelAt_descend R k hL Γ' hR₀ hR Λ (n + 1))

end

end B0096
