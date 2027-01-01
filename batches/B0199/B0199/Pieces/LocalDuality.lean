module

public import B0199.Pieces.KummerParts

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField IntegralRepresentation FiniteGaloisModule

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
  {A : CyclicRealization p F L}
  (D : Decomposition (actionFamily p (fun g => tensorD p A.rep g) (zetaOp p (2 * A.dimension))))
  (hP : PolarisationP A) {i j : Fin D.length}
  (hxy : ∃ x ∈ D.part i, ∃ y ∈ D.part j, weilD p A.weil x y ≠ 0) (hT : TorsionP A)
  (χ : PChar p F L)

theorem inclusion_leftRep (g : Gal(L/F)) (x : SpaceP p (Module.finrank ℚ_[p] (D.part i))) :
    partInclusion A D i (leftCoordinates D hP hxy hT ((leftRep D hP hxy hT χ).toFun g x)) =
      twistP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) χ.1 g
        (partInclusion A D i (leftCoordinates D hP hxy hT x)) := by
  unfold leftRep
  rw [latticeRep_intertwine_inv, partInclusion_twistP]

theorem inclusion_rightRep (g : Gal(L/F)) (x : SpaceP p (Module.finrank ℚ_[p] (D.part i))) :
    partInclusion A D j (rightCoordinates D hP hxy hT ((rightRep D hP hxy hT χ).toFun g x)) =
      twistP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) χ.1 g
        (partInclusion A D j (rightCoordinates D hP hxy hT x)) := by
  unfold rightRep
  rw [latticeRep_intertwine_inv, partInclusion_twistP]

theorem dotForm_eq_weilD (x y : SpaceP p (Module.finrank ℚ_[p] (D.part i))) :
    dotForm _ x y = weilD p A.weil (partInclusion A D i (leftCoordinates D hP hxy hT x))
      (partInclusion A D j (rightCoordinates D hP hxy hT y)) := by
  rw [dotForm_apply, ← partBilin_coordinates D hP hxy hT, partBilin_apply]

theorem leftCoordinates_mem {x : SpaceP p (Module.finrank ℚ_[p] (D.part i))}
    (hx : x ∈ integralCube p _) : leftCoordinates D hP hxy hT x ∈ leftLattice D hP hxy := by
  rw [leftLattice_eq D hP hxy hT]
  exact ⟨x, hx, rfl⟩

theorem rightCoordinates_mem {x : SpaceP p (Module.finrank ℚ_[p] (D.part i))}
    (hx : x ∈ integralCube p _) : rightCoordinates D hP hxy hT x ∈ rightLattice D hP hxy hT :=
  ⟨x, hx, rfl⟩

theorem mem_partConditions_of_left [IsAlgClosure F L] {q : PrimeIdeal F} (hq : q ∈ A.badPrimes)
    (z : cocyclesP p ((leftRep D hP hxy hT χ).restrictTo (decomposition L (.inl q))))
    (hz : Submodule.Quotient.mk z ∈ leftConditions D hP hxy hT χ (.inl q))
    (y : cocyclesP p (localTwistP p L (partRep A D i) (partOp A D i) (.inl q)
      (χ.1.comp (decomposition L (.inl q)).subtype)))
    (hy : ∀ d, y.1 d = leftCoordinates D hP hxy hT (z.1 d)) :
    Submodule.Quotient.mk y ∈ partConditions A D i (.inl q)
      (χ.1.comp (decomposition L (.inl q)).subtype) := by
  exact mem_conditions_of_transport _ _ _ _ _ _ _ _ _ hq z hz y hy

theorem mem_partConditions_of_right [IsAlgClosure F L] {q : PrimeIdeal F} (hq : q ∈ A.badPrimes)
    (z : cocyclesP p ((rightRep D hP hxy hT χ).restrictTo (decomposition L (.inl q))))
    (hz : Submodule.Quotient.mk z ∈ rightConditions D hP hxy hT χ (.inl q))
    (y : cocyclesP p (localTwistP p L (partRep A D j) (partOp A D j) (.inl q)
      (χ.1.comp (decomposition L (.inl q)).subtype)))
    (hy : ∀ d, y.1 d = rightCoordinates D hP hxy hT (z.1 d)) :
    Submodule.Quotient.mk y ∈ partConditions A D j (.inl q)
      (χ.1.comp (decomposition L (.inl q)).subtype) := by
  exact mem_conditions_of_transport _ _ _ _ _ _ _ _ _ hq z hz y hy

end B0199.Cyclic
