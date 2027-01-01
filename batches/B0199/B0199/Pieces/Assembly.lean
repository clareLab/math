module

public import B0199.Realizations.LocalLevels
public import B0199.Pieces.LocalDuality

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField IntegralRepresentation FiniteGaloisModule

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]

omit [NumberField F] in
theorem subsingleton_levelH1_zero {m : ℕ} {σ : IntegralRepresentation p Gal(L/F) m}
    (hσ : ContinuousIntegral σ) (H : Subgroup Gal(L/F)) :
    Subsingleton ((levelModule σ hσ 0).H1 H) := by
  have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
  have : Subsingleton (levelModule σ hσ 0).M :=
    inferInstanceAs (Subsingleton (Fin m → ZMod (p ^ 0)))
  have : Subsingleton ((levelModule σ hσ 0).cocycles H) :=
    ⟨fun a b => Subtype.ext (funext fun _ => Subsingleton.elim _ _)⟩
  exact Quotient.instSubsingletonQuotient _

variable {A : CyclicRealization p F L}
  (D : Decomposition (actionFamily p (fun g => tensorD p A.rep g) (zetaOp p (2 * A.dimension))))
  (hP : PolarisationP A) {i j : Fin D.length}
  (hxy : ∃ x ∈ D.part i, ∃ y ∈ D.part j, weilD p A.weil x y ≠ 0) (hT : TorsionP A)
  (χ : PChar p F L)

def leftEmbedding : SpaceP p (Module.finrank ℚ_[p] (D.part i)) →ₗ[ℚ_[p]]
    SpaceP p (2 * A.dimension * (p - 1)) :=
  partInclusion A D i ∘ₗ (leftCoordinates D hP hxy hT).toLinearMap

def rightEmbedding : SpaceP p (Module.finrank ℚ_[p] (D.part i)) →ₗ[ℚ_[p]]
    SpaceP p (2 * A.dimension * (p - 1)) :=
  partInclusion A D j ∘ₗ (rightCoordinates D hP hxy hT).toLinearMap

def leftRestriction : SpaceP p (2 * A.dimension * (p - 1)) →ₗ[ℚ_[p]]
    SpaceP p (Module.finrank ℚ_[p] (D.part i)) :=
  (leftCoordinates D hP hxy hT).symm.toLinearMap ∘ₗ partRetraction A D i ∘ₗ
    leftProjection D hP hxy

def rightRestriction : SpaceP p (2 * A.dimension * (p - 1)) →ₗ[ℚ_[p]]
    SpaceP p (Module.finrank ℚ_[p] (D.part i)) :=
  (rightCoordinates D hP hxy hT).symm.toLinearMap ∘ₗ partRetraction A D j ∘ₗ
    rightProjection D hP hxy

variable (q : PrimeIdeal F)

theorem leftEmbedding_rep (d : decomposition L (.inl q))
    (x : SpaceP p (Module.finrank ℚ_[p] (D.part i))) :
    leftEmbedding D hP hxy hT ((leftRep D hP hxy hT χ).toFun d x) =
      A.twistAt (.inl q) (χ.1.comp (decomposition L (.inl q)).subtype) d
        (leftEmbedding D hP hxy hT x) :=
  inclusion_leftRep D hP hxy hT χ d x

theorem rightEmbedding_rep (d : decomposition L (.inl q))
    (x : SpaceP p (Module.finrank ℚ_[p] (D.part i))) :
    rightEmbedding D hP hxy hT ((rightRep D hP hxy hT χ).toFun d x) =
      A.twistAt (.inl q) (χ.1.comp (decomposition L (.inl q)).subtype) d
        (rightEmbedding D hP hxy hT x) :=
  inclusion_rightRep D hP hxy hT χ d x

theorem leftRestriction_twist (d : decomposition L (.inl q))
    (w : SpaceP p (2 * A.dimension * (p - 1))) :
    leftRestriction D hP hxy hT (A.twistAt (.inl q) (χ.1.comp (decomposition L (.inl q)).subtype)
      d w) = (leftRep D hP hxy hT χ).toFun d (leftRestriction D hP hxy hT w) := by
  have he := isEquivariantP_leftProjection D hP hxy
  change (leftCoordinates D hP hxy hT).symm (partRetraction A D i (leftProjection D hP hxy
    (twistP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) χ.1 d w))) = _
  rw [twistP_intertwine p (fun g x => he.1 g x) he.2]
  change (leftCoordinates D hP hxy hT).symm (partRetraction A D i (localTwistP p L (tensorD p A.rep)
    (zetaOp p (2 * A.dimension)) (.inl q) (χ.1.comp (decomposition L (.inl q)).subtype) d
      (leftProjection D hP hxy w))) = _
  rw [partRetraction_twist]
  unfold leftRep
  exact latticeRep_intertwine _ _ _ _ _ _ _ d.1 _

theorem rightRestriction_twist (d : decomposition L (.inl q))
    (w : SpaceP p (2 * A.dimension * (p - 1))) :
    rightRestriction D hP hxy hT (A.twistAt (.inl q) (χ.1.comp (decomposition L (.inl q)).subtype)
      d w) = (rightRep D hP hxy hT χ).toFun d (rightRestriction D hP hxy hT w) := by
  have he := isEquivariantP_rightProjection D hP hxy
  change (rightCoordinates D hP hxy hT).symm (partRetraction A D j (rightProjection D hP hxy
    (twistP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) χ.1 d w))) = _
  rw [twistP_intertwine p (fun g x => he.1 g x) he.2]
  change (rightCoordinates D hP hxy hT).symm (partRetraction A D j (localTwistP p L
    (tensorD p A.rep) (zetaOp p (2 * A.dimension)) (.inl q)
      (χ.1.comp (decomposition L (.inl q)).subtype) d (rightProjection D hP hxy w))) = _
  rw [partRetraction_twist]
  unfold rightRep
  exact latticeRep_intertwine _ _ _ _ _ _ _ d.1 _

theorem weilD_rightEmbedding (w : SpaceP p (2 * A.dimension * (p - 1)))
    (y : SpaceP p (Module.finrank ℚ_[p] (D.part i))) :
    weilD p A.weil w (rightEmbedding D hP hxy hT y) =
      weilD p A.weil (leftEmbedding D hP hxy hT (leftRestriction D hP hxy hT w))
        (rightEmbedding D hP hxy hT y) := by
  change weilD p A.weil w (partInclusion A D j (rightCoordinates D hP hxy hT y)) =
    weilD p A.weil (partInclusion A D i (leftCoordinates D hP hxy hT
    ((leftCoordinates D hP hxy hT).symm (partRetraction A D i (leftProjection D hP hxy w)))))
      (partInclusion A D j (rightCoordinates D hP hxy hT y))
  rw [LinearEquiv.apply_symm_apply, partInclusion_partRetraction_left,
    weilD_leftProjection D hP hxy w (y := partInclusion A D j (rightCoordinates D hP hxy hT y))
      (inclusionP_mem p _)]

theorem rightRestriction_embedding (y : SpaceP p (Module.finrank ℚ_[p] (D.part i))) :
    rightRestriction D hP hxy hT (rightEmbedding D hP hxy hT y) = y := by
  change (rightCoordinates D hP hxy hT).symm (partRetraction A D j (rightProjection D hP hxy
    (partInclusion A D j (rightCoordinates D hP hxy hT y)))) = y
  rw [rightProjection_self D hP hxy (x := partInclusion A D j (rightCoordinates D hP hxy hT y))
    (inclusionP_mem p _), partRetraction_inclusion,
    LinearEquiv.symm_apply_apply]

theorem leftRestriction_mem {w : SpaceP p (2 * A.dimension * (p - 1))} (hw : w ∈ A.latticeO) :
    leftRestriction D hP hxy hT w ∈ integralCube p _ := by
  have h : partRetraction A D i (leftProjection D hP hxy w) ∈ leftLattice D hP hxy :=
    ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  rw [leftLattice_eq D hP hxy hT] at h
  obtain ⟨x, hx, hxe⟩ := h
  change (leftCoordinates D hP hxy hT).symm (partRetraction A D i (leftProjection D hP hxy w)) ∈ _
  rw [← hxe, LinearEquiv.symm_apply_apply]
  exact hx

theorem rightEmbedding_mem {y : SpaceP p (Module.finrank ℚ_[p] (D.part i))}
    (hy : y ∈ integralCube p _) : rightEmbedding D hP hxy hT y ∈ A.dualLatticeO :=
  partInclusion_rightLattice D hP hxy hT (rightCoordinates_mem D hP hxy hT hy)

theorem exists_embedding_bound : ∃ a : ℕ,
    (∀ x ∈ integralCube p (Module.finrank ℚ_[p] (D.part i)),
      (p : ℚ_[p]) ^ a • leftEmbedding D hP hxy hT x ∈ A.latticeO) ∧
    ∀ w ∈ A.dualLatticeO, (p : ℚ_[p]) ^ a • rightRestriction D hP hxy hT w ∈ integralCube p _ := by
  obtain ⟨a, ha₁, ha₂⟩ := exists_lattice_bound D hP hxy hT
  refine ⟨a, fun x hx => ha₁ _ (leftCoordinates_mem D hP hxy hT hx), fun w hw => ?_⟩
  obtain ⟨y, hy, hye⟩ := ha₂ w hw
  change (p : ℚ_[p]) ^ a • (rightCoordinates D hP hxy hT).symm
    (partRetraction A D j (rightProjection D hP hxy w)) ∈ _
  rw [← map_smul, ← hye, LinearEquiv.symm_apply_apply]
  exact hy

set_option maxHeartbeats 4000000 in
theorem exists_dual_badPrimes [IsAlgClosure F L] (hEq : EquivarianceP A) (hF : FaltingsP A)
    (hK : TwistKummerEndP A) (hD : TateDualityP A) (hKL : KummerLevelsP A)
    (hσ : ContinuousIntegral (leftRep D hP hxy hT χ))
    (hτ : ContinuousIntegral (rightRep D hP hxy hT χ)) :
    ∃ κ : ℕ, ∀ n, ∀ q ∈ A.badPrimes,
      (∀ c ∈ (levelModule _ hσ n).orthogonalClasses p n (levelModule _ hτ n)
          (levelPairing hσ hτ (isPerfectIntegralPairing_dot D hP hxy hT χ) n) (.inl q)
          (propagated hσ n _ (leftConditions D hP hxy hT χ (.inl q))),
        p ^ κ • c ∈ propagated hτ n _ (rightConditions D hP hxy hT χ (.inl q))) ∧
      ∀ c ∈ propagated hτ n _ (rightConditions D hP hxy hT χ (.inl q)),
        p ^ κ • c ∈ (levelModule _ hσ n).orthogonalClasses p n (levelModule _ hτ n)
          (levelPairing hσ hτ (isPerfectIntegralPairing_dot D hP hxy hT χ) n) (.inl q)
          (propagated hσ n _ (leftConditions D hP hxy hT χ (.inl q))) := by
  obtain ⟨a, ha₁, ha₂⟩ := exists_embedding_bound D hP hxy hT
  obtain ⟨N, hN⟩ := cup_vanishes_of_kummer hT hP hD hKL
  refine ⟨a + 2 * N, fun n q hq => ?_⟩
  set ψ := χ.1.comp (decomposition L (.inl q)).subtype
  have hψ : IsLocallyConstant ψ := χ.2.comp_continuous continuous_subtype_val
  have hK₁ : ∀ z : cocyclesP p ((leftRep D hP hxy hT χ).restrictTo (decomposition L (.inl q))),
      Submodule.Quotient.mk z ∈ leftConditions D hP hxy hT χ (.inl q) →
      ∀ Z : cocyclesP p (A.twistAt (.inl q) ψ),
      (∀ d, Z.1 d = (p : ℚ_[p]) ^ a • leftEmbedding D hP hxy hT (z.1 d)) →
        Submodule.Quotient.mk Z ∈ A.twistKummer (.inl q) ψ := by
    intro z hz Z hZ
    let y : cocyclesP p (localTwistP p L (partRep A D i) (partOp A D i) (.inl q) ψ) :=
      cocycleMapP p _ _ (leftCoordinates D hP hxy hT).toLinearMap (fun d x => by
        unfold leftRep
        exact latticeRep_intertwine_inv _ _ _ _ _ _ _ d.1 x) z
    have hy := mem_partConditions_of_left D hP hxy hT χ hq z hz y fun d => rfl
    let Y : cocyclesP p (A.twistAt (.inl q) ψ) :=
      cocycleMapP p _ _ (partInclusion A D i) (partInclusion_twist A D i (.inl q) ψ) y
    have hY := mem_twistKummer_of_partConditions D hEq hF hK i (.inl q) ψ y hy Y fun d => rfl
    have hZY : Z = (p : ℚ_[p]) ^ a • Y := Subtype.ext (funext fun d => hZ d)
    convert Submodule.smul_mem _ ((p : ℚ_[p]) ^ a) hY using 1
    rw [hZY]
    rfl
  have hK₂ : ∀ z : cocyclesP p ((rightRep D hP hxy hT χ).restrictTo (decomposition L (.inl q))),
      Submodule.Quotient.mk z ∈ rightConditions D hP hxy hT χ (.inl q) →
      ∀ Z : cocyclesP p (A.twistAt (.inl q) ψ),
      (∀ d, Z.1 d = rightEmbedding D hP hxy hT (z.1 d)) →
        Submodule.Quotient.mk Z ∈ A.twistKummer (.inl q) ψ := by
    intro z hz Z hZ
    let y : cocyclesP p (localTwistP p L (partRep A D j) (partOp A D j) (.inl q) ψ) :=
      cocycleMapP p _ _ (rightCoordinates D hP hxy hT).toLinearMap (fun d x => by
        unfold rightRep
        exact latticeRep_intertwine_inv _ _ _ _ _ _ _ d.1 x) z
    have hy := mem_partConditions_of_right D hP hxy hT χ hq z hz y fun d => rfl
    exact mem_twistKummer_of_partConditions D hEq hF hK j (.inl q) ψ y hy Z hZ
  have hK₃ : ∀ Z : cocyclesP p (A.twistAt (.inl q) ψ),
      Submodule.Quotient.mk Z ∈ A.twistKummer (.inl q) ψ →
      ∀ z : cocyclesP p ((leftRep D hP hxy hT χ).restrictTo (decomposition L (.inl q))),
      (∀ d, z.1 d = leftRestriction D hP hxy hT (Z.1 d)) →
        Submodule.Quotient.mk z ∈ leftConditions D hP hxy hT χ (.inl q) := by
    intro Z hZ z hz
    have he := isEquivariantP_leftProjection D hP hxy
    let y : cocyclesP p (localTwistP p L (partRep A D i) (partOp A D i) (.inl q) ψ) :=
      cocycleMapP p _ _ (partRetraction A D i ∘ₗ leftProjection D hP hxy) (fun d x => by
        change partRetraction A D i (leftProjection D hP hxy (twistP p (tensorD p A.rep)
          (zetaOp p (2 * A.dimension)) χ.1 d x)) = _
        rw [twistP_intertwine p (fun g x => he.1 g x) he.2]
        exact partRetraction_twist A D i (.inl q) ψ d _) Z
    have hy := mem_partConditions_of_twistKummer D hEq hF hK i (.inl q) ψ
      (leftProjection D hP hxy) he Z hZ y fun d => rfl
    exact mem_transport_of_conditions _ _ _ _ _ _ _ _ _ hq y hy z hz
  have hK₄ : ∀ Z : cocyclesP p (A.twistAt (.inl q) ψ),
      Submodule.Quotient.mk Z ∈ A.twistKummer (.inl q) ψ →
      ∀ z : cocyclesP p ((rightRep D hP hxy hT χ).restrictTo (decomposition L (.inl q))),
      (∀ d, z.1 d = (p : ℚ_[p]) ^ a • rightRestriction D hP hxy hT (Z.1 d)) →
        Submodule.Quotient.mk z ∈ rightConditions D hP hxy hT χ (.inl q) := by
    intro Z hZ z hz
    have he := isEquivariantP_rightProjection D hP hxy
    have he' : IsEquivariantP p (tensorD p A.rep) (zetaOp p (2 * A.dimension))
        ((p : ℚ_[p]) ^ a • rightProjection D hP hxy) :=
      ⟨fun g x => by simp [he.1], fun x => by simp [he.2]⟩
    let y : cocyclesP p (localTwistP p L (partRep A D j) (partOp A D j) (.inl q) ψ) :=
      cocycleMapP p _ _ (partRetraction A D j ∘ₗ ((p : ℚ_[p]) ^ a • rightProjection D hP hxy))
        (fun d x => by
          change partRetraction A D j (((p : ℚ_[p]) ^ a • rightProjection D hP hxy)
            (twistP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) χ.1 d x)) = _
          rw [twistP_intertwine p (fun g x => he'.1 g x) he'.2]
          exact partRetraction_twist A D j (.inl q) ψ d _) Z
    have hy := mem_partConditions_of_twistKummer D hEq hF hK j (.inl q) ψ
      ((p : ℚ_[p]) ^ a • rightProjection D hP hxy) he' Z hZ y fun d => rfl
    refine mem_transport_of_conditions _ _ _ _ _ _ _ _ _ hq y hy z fun d => ?_
    rw [hz d]
    change _ = (rightCoordinates D hP hxy hT).symm (partRetraction A D j
      ((p : ℚ_[p]) ^ a • rightProjection D hP hxy (Z.1 d)))
    rw [map_smul, map_smul]
    rfl
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have := subsingleton_levelH1_zero hτ (decomposition L (.inl q))
      rw [Subsingleton.elim (p ^ (a + 2 * N) • c) 0]
      exact zero_mem _
    · have h := propagated_of_orthogonal hσ hτ (isPerfectIntegralPairing_dot D hP hxy hT χ) q ψ
        (leftEmbedding D hP hxy hT) (rightEmbedding D hP hxy hT)
        (rightEmbedding_rep D hP hxy hT χ q) (dotForm_eq_weilD D hP hxy hT)
        (leftConditions D hP hxy hT χ (.inl q)) (rightConditions D hP hxy hT χ (.inl q)) hD hKL hψ
        a (leftRestriction D hP hxy hT) (rightRestriction D hP hxy hT)
        (leftRestriction_twist D hP hxy hT χ q) (rightRestriction_twist D hP hxy hT χ q)
        (weilD_rightEmbedding D hP hxy hT) (fun w hw => leftRestriction_mem D hP hxy hT hw) ha₂
        (rightRestriction_embedding D hP hxy hT) (fun y hy => rightEmbedding_mem D hP hxy hT hy)
        hK₃ hK₄ n hn c hc
      have e : p ^ (a + 2 * N) • c = p ^ (2 * N) • (p ^ a • c) := by
        rw [← mul_nsmul, ← pow_add, add_comm]
      have h2 := AddSubgroup.nsmul_mem _ h (p ^ (2 * N))
      rwa [← e] at h2
  · exact orthogonal_of_propagated hσ hτ (isPerfectIntegralPairing_dot D hP hxy hT χ) q ψ
      (leftEmbedding D hP hxy hT) (rightEmbedding D hP hxy hT)
      (leftEmbedding_rep D hP hxy hT χ q) (rightEmbedding_rep D hP hxy hT χ q)
      (dotForm_eq_weilD D hP hxy hT) (leftConditions D hP hxy hT χ (.inl q))
      (rightConditions D hP hxy hT χ (.inl q)) a N ha₁
      (fun y hy => rightEmbedding_mem D hP hxy hT hy) hK₁ hK₂ (hN (.inl q) ψ hψ) n c hc

end B0199.Cyclic
