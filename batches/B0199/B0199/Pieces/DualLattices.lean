module

public import B0199.Pieces.Projections
public import B0199.Cohomology.Transport
public import B0199.Realizations.Scaling
public import B0199.Realizations.Forms
public import B0199.Realizations.Hypotheses

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
  {A : CyclicRealization p F L}
  (D : Decomposition (actionFamily p (fun g => tensorD p A.rep g) (zetaOp p (2 * A.dimension))))

section Basic

theorem partOp_pow_prime (k : Fin D.length) : partOp A D k ^ p = 1 := by
  refine LinearMap.ext fun y => partInclusion_injective A D k ?_
  rw [pow_intertwine p (partInclusion_op A D k), zetaOp_pow_prime, one_apply_eq_self,
    one_apply_eq_self]

theorem partInclusion_twistP (k : Fin D.length) (χ : Gal(L/F) → Multiplicative (ZMod p))
    (g : Gal(L/F)) (y : SpaceP p (Module.finrank ℚ_[p] (D.part k))) :
    partInclusion A D k (twistP p (partRep A D k) (partOp A D k) χ g y) =
      twistP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) χ g (partInclusion A D k y) :=
  twistP_intertwine p (fun g y => partInclusion_rep A D k g y) (partInclusion_op A D k) χ g y

theorem weilD_zetaOp_pow (n : ℕ) (a b : SpaceP p (2 * A.dimension * (p - 1))) :
    weilD p A.weil ((zetaOp p _ ^ n) a) ((zetaOp p _ ^ n) b) = weilD p A.weil a b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => rw [pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih, weilD_zetaOp]

theorem weilD_twistP (hP : PolarisationP A) (χ : Gal(L/F) → Multiplicative (ZMod p))
    (g : Gal(L/F)) (x y : SpaceP p (2 * A.dimension * (p - 1))) :
    weilD p A.weil (twistP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) χ g x)
        (twistP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) χ g y) =
      (cyclotomicP p L g : ℚ_[p]) * weilD p A.weil x y := by
  simp only [twistP, mul_apply_eq_comp]
  rw [weilD_zetaOp_pow]
  exact weilD_tensorD hP g x y

theorem mem_of_pow_stable {n : ℕ} {T : Set (SpaceP p n)} {f : Module.End ℚ_[p] (SpaceP p n)}
    (hf : ∀ x ∈ T, f x ∈ T) (k : ℕ) {x : SpaceP p n} (hx : x ∈ T) : (f ^ k) x ∈ T := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact hf _ ih

def partBilin (i j : Fin D.length) :
    SpaceP p (Module.finrank ℚ_[p] (D.part i)) →ₗ[ℚ_[p]]
      SpaceP p (Module.finrank ℚ_[p] (D.part j)) →ₗ[ℚ_[p]] ℚ_[p] :=
  (weilD p A.weil).compl₁₂ (partInclusion A D i) (partInclusion A D j)

theorem partBilin_apply (i j : Fin D.length) (x : SpaceP p (Module.finrank ℚ_[p] (D.part i)))
    (y : SpaceP p (Module.finrank ℚ_[p] (D.part j))) :
    partBilin D i j x y = weilD p A.weil (partInclusion A D i x) (partInclusion A D j y) := rfl

end Basic

variable (hP : PolarisationP A) {i j : Fin D.length}
  (hxy : ∃ x ∈ D.part i, ∃ y ∈ D.part j, weilD p A.weil x y ≠ 0) (hT : TorsionP A)

include hP hxy

def leftLattice : Set (SpaceP p (Module.finrank ℚ_[p] (D.part i))) :=
  partRetraction A D i '' (leftProjection D hP hxy '' A.latticeO)

theorem partInclusion_partRetraction_left (x : SpaceP p (2 * A.dimension * (p - 1))) :
    partInclusion A D i (partRetraction A D i (leftProjection D hP hxy x)) =
      leftProjection D hP hxy x := by
  rw [partInclusion_retraction, D.proj_self i _ (leftProjection_mem D hP hxy x)]

theorem partInclusion_partRetraction_right (x : SpaceP p (2 * A.dimension * (p - 1))) :
    partInclusion A D j (partRetraction A D j (rightProjection D hP hxy x)) =
      rightProjection D hP hxy x := by
  rw [partInclusion_retraction, D.proj_self j _ (rightProjection_mem D hP hxy x)]

include hT in
theorem isStableLatticeP_leftLattice :
    IsStableLatticeP p (partRep A D i) (partOp A D i) (leftLattice D hP hxy) := by
  obtain ⟨M, hM⟩ := latticeO_eq hT
  have hsurj : Function.Surjective (partRetraction A D i ∘ₗ leftProjection D hP hxy) := fun y =>
    ⟨partInclusion A D i y, by
      rw [LinearMap.comp_apply,
        leftProjection_self D hP hxy (x := partInclusion A D i y) (inclusionP_mem p y),
        partRetraction_inclusion]⟩
  obtain ⟨M', hM'⟩ := image_integralCube p M _ hsurj
  have he := (isEquivariantP_leftProjection D hP hxy)
  refine ⟨⟨M', ?_⟩, ?_, ?_⟩
  · rw [leftLattice, hM, Set.image_image]
    exact hM'
  · rintro g _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨_, ⟨_, tensorMap_rep_mem hT g hx, rfl⟩, ?_⟩
    rw [← tensorD_apply, he.1, partRetraction_rep]
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨_, ⟨_, zetaOp_mem hT hx, rfl⟩, ?_⟩
    rw [he.2, partRetraction_op]

theorem partBilin_right_nondegenerate :
    ∀ y, (∀ x, partBilin D i j x y = 0) → y = 0 := by
  intro y h
  apply partInclusion_injective A D j
  rw [map_zero]
  refine right_nondegenerate D hP hxy _ (inclusionP_mem p y) fun x hx => ?_
  obtain ⟨x₀, rfl⟩ := exists_inclusionP_eq p hx
  exact h x₀

def leftCoordinates :
    SpaceP p (Module.finrank ℚ_[p] (D.part i)) ≃ₗ[ℚ_[p]]
      SpaceP p (Module.finrank ℚ_[p] (D.part i)) :=
  Classical.choose (isStableLatticeP_leftLattice D hP hxy hT).1

theorem leftLattice_eq : leftLattice D hP hxy = leftCoordinates D hP hxy hT '' integralCube p _ :=
  Classical.choose_spec (isStableLatticeP_leftLattice D hP hxy hT).1

def rightCoordinates :
    SpaceP p (Module.finrank ℚ_[p] (D.part i)) ≃ₗ[ℚ_[p]]
      SpaceP p (Module.finrank ℚ_[p] (D.part j)) :=
  Classical.choose (exists_dual_basis p (finrank_part_eq_of_pairing D hP hxy)
    (leftCoordinates D hP hxy hT) (partBilin D i j) (partBilin_right_nondegenerate D hP hxy))

theorem partBilin_coordinates (x y : SpaceP p (Module.finrank ℚ_[p] (D.part i))) :
    partBilin D i j (leftCoordinates D hP hxy hT x) (rightCoordinates D hP hxy hT y) =
      ∑ k, x k * y k :=
  Classical.choose_spec (exists_dual_basis p (finrank_part_eq_of_pairing D hP hxy)
    (leftCoordinates D hP hxy hT) (partBilin D i j) (partBilin_right_nondegenerate D hP hxy)) x y

def rightLattice : Set (SpaceP p (Module.finrank ℚ_[p] (D.part j))) :=
  rightCoordinates D hP hxy hT '' integralCube p _

theorem rightLattice_eq : rightLattice D hP hxy hT =
    {y | ∀ x ∈ leftLattice D hP hxy, ‖partBilin D i j x y‖ ≤ 1} := by
  rw [leftLattice_eq D hP hxy hT, rightLattice]
  exact (dual_lattice_eq p _ _ _ (partBilin_coordinates D hP hxy hT)).symm

theorem isStableLatticeP_rightLattice :
    (∀ g, ∀ y ∈ rightLattice D hP hxy hT, partRep A D j g y ∈ rightLattice D hP hxy hT) ∧
      ∀ y ∈ rightLattice D hP hxy hT, partOp A D j y ∈ rightLattice D hP hxy hT := by
  obtain ⟨-, hrep, hop⟩ := isStableLatticeP_leftLattice D hP hxy hT
  rw [rightLattice_eq]
  refine ⟨fun g y hy x hx => ?_, fun y hy x hx => ?_⟩
  · have hx' := hrep g⁻¹ x hx
    have e : partInclusion A D i x =
        tensorD p A.rep g (partInclusion A D i (partRep A D i g⁻¹ x)) := by
      rw [partInclusion_rep, tensorD_inv_apply]
    rw [partBilin_apply, e, partInclusion_rep A D j g y, weilD_tensorD hP, norm_mul,
      norm_cyclotomicP, one_mul]
    exact hy _ hx'
  · have hx' := mem_of_pow_stable hop (p - 1) hx
    have e : partInclusion A D i x =
        zetaOp p (2 * A.dimension) (partInclusion A D i ((partOp A D i ^ (p - 1)) x)) := by
      rw [pow_intertwine p (partInclusion_op A D i), zetaOp_pow_apply]
    rw [partBilin_apply, e, partInclusion_op, weilD_zetaOp]
    exact hy _ hx'

theorem partInclusion_rightLattice {y : SpaceP p (Module.finrank ℚ_[p] (D.part j))}
    (hy : y ∈ rightLattice D hP hxy hT) : partInclusion A D j y ∈ A.dualLatticeO := by
  rw [rightLattice_eq] at hy
  intro x hx
  rw [← weilD_leftProjection D hP hxy x (y := partInclusion A D j y) (inclusionP_mem p y),
    ← partInclusion_partRetraction_left D hP hxy x]
  exact hy _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩

theorem exists_lattice_bound : ∃ a : ℕ,
    (∀ y ∈ leftLattice D hP hxy, (p : ℚ_[p]) ^ a • partInclusion A D i y ∈ A.latticeO) ∧
    ∀ y ∈ A.dualLatticeO, (p : ℚ_[p]) ^ a • partRetraction A D j (rightProjection D hP hxy y) ∈
      rightLattice D hP hxy hT := by
  obtain ⟨M, hM⟩ := latticeO_eq hT
  obtain ⟨a, ha⟩ := exists_pow_smul_mem_image M M (leftProjection D hP hxy)
  rw [← hM] at ha
  refine ⟨a, ?_, fun y hy => ?_⟩
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [partInclusion_partRetraction_left]
    exact ha x hx
  · rw [rightLattice_eq]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [map_smul, partBilin_apply, partInclusion_partRetraction_left,
      partInclusion_partRetraction_right,
      weilD_rightProjection D hP hxy (leftProjection_mem D hP hxy x), ← LinearMap.smul_apply,
      ← map_smul]
    exact hy _ (ha x hx)

end B0199.Cyclic
