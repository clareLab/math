module

public import B0199.Realizations.Cup
public import B0199.Realizations.Hypotheses

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
  (A : CyclicRealization p F L)
  (D : Decomposition (actionFamily p (fun g => tensorD p A.rep g) (zetaOp p (2 * A.dimension))))
  (i : Fin D.length)

theorem continuous_subgroup_rep {G V : Type} [Group G] [TopologicalSpace G] [AddCommGroup V]
    [Module ℚ_[p] V] [TopologicalSpace V] (H : Subgroup G) {ρ : Representation ℚ_[p] G V}
    (hc : Continuous fun x : G × V => ρ x.1 x.2) :
    Continuous fun x : H × V => ρ x.1 x.2 :=
  hc.comp (continuous_subtype_val.prodMap continuous_id)

def partLattice : Set (SpaceP p (Module.finrank ℚ_[p] (D.part i))) :=
  partRetraction A D i '' A.latticeO

theorem partRetraction_surjective : Function.Surjective (partRetraction A D i) :=
  fun y => ⟨partInclusion A D i y, partRetraction_inclusion A D i y⟩

theorem isStableLatticeP_part (hT : TorsionP A) :
    IsStableLatticeP p (partRep A D i) (partOp A D i) (partLattice A D i) := by
  obtain ⟨M, hM⟩ := latticeO_eq hT
  obtain ⟨M', hM'⟩ := image_integralCube p M (partRetraction A D i)
    (partRetraction_surjective A D i)
  refine ⟨⟨M', ?_⟩, ?_, ?_⟩
  · rw [partLattice, hM, hM']
    rfl
  · rintro g _ ⟨x, hx, rfl⟩
    exact ⟨_, tensorMap_rep_mem hT g hx, partRetraction_rep A D i g x⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, zetaOp_mem hT hx, partRetraction_op A D i x⟩

theorem selfDual_part (hS : A.SelfDualConstituents) :
    ∃ f : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1))),
      IsEquivariantP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) f ∧
      ∃ x ∈ D.part i, ∃ y ∈ D.part i, weilD p A.weil x (f y) ≠ 0 := by
  have hst := part_stable A D i
  obtain ⟨f, hf₁, hf₂, hxy⟩ := hS (D.part i) (D.simple i).2.1 hst.1 hst.2 (fun W hW h₁ h₂ =>
    (D.simple i).2.2 W hW (isStableUnder_actionFamily.mpr ⟨h₁, h₂⟩))
  refine ⟨f, ⟨fun g x => ?_, fun x => ?_⟩, hxy⟩
  · rw [← mul_apply_eq_comp, hf₁ g, mul_apply_eq_comp]
  · rw [← mul_apply_eq_comp, hf₂, mul_apply_eq_comp]

def partForm (f : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1)))) :
    LinearMap.BilinForm ℚ_[p] (SpaceP p (Module.finrank ℚ_[p] (D.part i))) :=
  (weilD p A.weil).compl₁₂ (partInclusion A D i) (f ∘ₗ partInclusion A D i)

theorem partForm_apply (f : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1))))
    (x y : SpaceP p (Module.finrank ℚ_[p] (D.part i))) :
    partForm A D i f x y = weilD p A.weil (partInclusion A D i x) (f (partInclusion A D i y)) :=
  rfl

variable {A D i}

theorem partForm_ne_zero {f : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1)))}
    (hxy : ∃ x ∈ D.part i, ∃ y ∈ D.part i, weilD p A.weil x (f y) ≠ 0) :
    partForm A D i f ≠ 0 := by
  obtain ⟨x, hx, y, hy, hne⟩ := hxy
  obtain ⟨x', rfl⟩ := exists_inclusionP_eq p hx
  obtain ⟨y', rfl⟩ := exists_inclusionP_eq p hy
  intro h0
  apply hne
  have := congrArg (fun β : LinearMap.BilinForm ℚ_[p] _ => β x' y') h0
  simp only [partForm_apply, LinearMap.zero_apply] at this
  exact this

theorem partForm_zetaOp {f : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1)))}
    (hf : IsEquivariantP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) f)
    (x y : SpaceP p (Module.finrank ℚ_[p] (D.part i))) :
    partForm A D i f (partOp A D i x) (partOp A D i y) = partForm A D i f x y := by
  rw [partForm_apply, partForm_apply, partInclusion_op, partInclusion_op, hf.2, weilD_zetaOp]

theorem partForm_cyclotomic (hP : PolarisationP A)
    {f : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1)))}
    (hf : IsEquivariantP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) f) :
    IsCyclotomicP p L (partRep A D i) (partForm A D i f) := by
  intro g x y
  rw [partForm_apply, partForm_apply, partInclusion_rep, partInclusion_rep, hf.1,
    tensorD_apply]
  exact weilD_tensorMap p A.weil (A.rep g) _ (hP.2.2.1 g) _ _

set_option maxHeartbeats 1000000 in
theorem partForm_cup [IsAlgClosure F L] (hT : TorsionP A) (hP : PolarisationP A)
    (hD : TateDualityP A) (hK : KummerLevelsP A) (hEq : EquivarianceP A) (hF : FaltingsP A)
    (hKE : TwistKummerEndP A) (hc : ContinuityP A)
    {f : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1)))}
    (hf : IsEquivariantP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) f) :
    ∃ c : ℚ_[p], c ≠ 0 ∧ (∀ x ∈ partLattice A D i, ∀ y ∈ partLattice A D i,
      ‖c * partForm A D i f x y‖ ≤ 1) ∧
      CupConditionP (partRep A D i) (partOp A D i) A.badPrimes (partConditions A D i)
        (partForm A D i f) (partLattice A D i) c := by
  obtain ⟨N, hN⟩ := cup_vanishes_of_kummer hT hP hD hK
  obtain ⟨a, ha⟩ := exists_pow_smul_latticeO hT (D.proj i)
  obtain ⟨b, hb⟩ := exists_pow_smul_dualLatticeO hT (f * D.proj i)
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hPeq : IsEquivariantP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) (D.proj i) :=
    ⟨fun g x => proj_rep A D i g x, fun x => proj_op A D i x⟩
  set c : ℚ_[p] := (p : ℚ_[p]) ^ (2 * N) * ((p : ℚ_[p]) ^ a * (p : ℚ_[p]) ^ b) with hcdef
  have hcform : ∀ x y : SpaceP p (Module.finrank ℚ_[p] (D.part i)), c * partForm A D i f x y =
      (p : ℚ_[p]) ^ (2 * N) * weilD p A.weil ((p : ℚ_[p]) ^ a • partInclusion A D i x)
        ((p : ℚ_[p]) ^ b • f (partInclusion A D i y)) := by
    intro x y
    simp only [partForm_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [hcdef]
    ring
  refine ⟨c, by positivity, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hcform, partInclusion_retraction, partInclusion_retraction]
    have h1 := ha x hx
    have h2 := hb y hy
    rw [mul_apply_eq_comp] at h2
    exact norm_mul_le_one p (norm_p_pow_le_one p _) (h2 _ h1)
  · intro v hv ψ u w hu hw hcu hcw k hk
    by_cases hψ : IsLocallyConstant ψ
    · have hint₁ : ∀ d y, ((p : ℚ_[p]) ^ a • partInclusion A D i)
          (localTwistP p L (partRep A D i) (partOp A D i) v ψ d y) =
          localTwistP p L (tensorD p A.rep) (zetaOp p (2 * A.dimension)) v ψ d
            (((p : ℚ_[p]) ^ a • partInclusion A D i) y) := by
        intro d y
        rw [LinearMap.smul_apply, LinearMap.smul_apply, partInclusion_twist, map_smul]
      have hint₂ : ∀ d y, ((p : ℚ_[p]) ^ b • (f ∘ₗ partInclusion A D i))
          (localTwistP p L (partRep A D i) (partOp A D i) v ψ d y) =
          localTwistP p L (tensorD p A.rep) (zetaOp p (2 * A.dimension)) v ψ d
            (((p : ℚ_[p]) ^ b • (f ∘ₗ partInclusion A D i)) y) := by
        intro d y
        rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.comp_apply,
          LinearMap.comp_apply, partInclusion_twist, localTwistP_intertwine hf, map_smul]
      let z₁ := cocycleMapP p _ _ _ hint₁ u
      let z₂ := cocycleMapP p _ _ _ hint₂ w
      have hclass : ∀ (e : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1))))
          (he : IsEquivariantP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) e)
          (e' : SpaceP p (Module.finrank ℚ_[p] (D.part i)) →ₗ[ℚ_[p]]
            SpaceP p (2 * A.dimension * (p - 1)))
          (he' : ∀ x, e' (partRetraction A D i x) = e x) (hint : ∀ d y,
            e' (localTwistP p L (partRep A D i) (partOp A D i) v ψ d y) =
              localTwistP p L (tensorD p A.rep) (zetaOp p (2 * A.dimension)) v ψ d (e' y))
          (s : cocyclesP p (localTwistP p L (partRep A D i) (partOp A D i) v ψ)),
          Submodule.Quotient.mk s ∈ partConditions A D i v ψ →
          Submodule.Quotient.mk (cocycleMapP p _ _ e' hint s) ∈ A.twistKummer v ψ := by
        intro e he e' he' hint s hs
        obtain ⟨c₀, hc₀, hc₀s⟩ := hs
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c₀
        have heq : (Submodule.Quotient.mk (cocycleMapP p _ _ e' hint s) :
            H1P p (localTwistP p L (tensorD p A.rep) (zetaOp p (2 * A.dimension)) v ψ)) =
            Submodule.Quotient.mk (cocycleMapP p _ _ e (localTwistP_intertwine he v ψ) z) := by
          have := congrArg (h1MapP p _ _ e' hint) hc₀s
          simp only [h1MapP_mk] at this
          rw [← this]
          congr 1
          exact Subtype.ext (funext fun d => he' (z.1 d))
        rw [heq]
        exact localMap_of_equivariant hEq hF hKE e he v ψ z _ (fun _ => rfl) hc₀
      have hz₁ := hclass ((p : ℚ_[p]) ^ a • D.proj i) (hPeq.smul _) _
        (fun x => by rw [LinearMap.smul_apply, LinearMap.smul_apply,
          partInclusion_retraction]) hint₁ u hcu
      have hz₂ := hclass ((p : ℚ_[p]) ^ b • (f * D.proj i)) ((hf.mul hPeq).smul _) _
        (fun x => by rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.comp_apply,
          partInclusion_retraction, mul_apply_eq_comp]) hint₂ w hcw
      have hl₁ : ∀ d, z₁.1 d ∈ A.latticeO := by
        intro d
        obtain ⟨x, hx, hxe⟩ := hu d
        change ((p : ℚ_[p]) ^ a • partInclusion A D i) (u.1 d) ∈ A.latticeO
        rw [← hxe, LinearMap.smul_apply, partInclusion_retraction]
        exact ha x hx
      have hl₂ : ∀ d, z₂.1 d ∈ A.dualLatticeO := by
        intro d
        obtain ⟨x, hx, hxe⟩ := hw d
        change ((p : ℚ_[p]) ^ b • (f ∘ₗ partInclusion A D i)) (w.1 d) ∈ A.dualLatticeO
        rw [← hxe, LinearMap.smul_apply, LinearMap.comp_apply, partInclusion_retraction]
        have := hb x hx
        rwa [mul_apply_eq_comp] at this
      obtain ⟨bb, hbb, hbe⟩ := hN v ψ hψ z₁ z₂ hz₁ hz₂ hl₁ hl₂ k hk
      refine ⟨bb, hbb, fun g h => ?_⟩
      rw [← hbe g h, hcform]
      have hz1g : z₁.1 g = (p : ℚ_[p]) ^ a • partInclusion A D i (u.1 g) := rfl
      have hz2h : A.twistAt v ψ g (z₂.1 h) = (p : ℚ_[p]) ^ b •
          f (partInclusion A D i (localTwistP p L (partRep A D i) (partOp A D i) v ψ g (w.1 h))) :=
        (hint₂ g (w.1 h)).symm
      rw [hz1g, hz2h]
    · have hcont : Continuous fun x : decomposition L v ×
          SpaceP p (Module.finrank ℚ_[p] (D.part i)) => partRep A D i x.1 x.2 :=
        continuous_subgroup_rep (decomposition L v) (continuous_partRep A D i hc)
      have h1 : (fun d : decomposition L v => partRep A D i d) 1 = 1 := by
        simp only [OneMemClass.coe_one, map_one]
      have hu0 := cocycle_eq_zero_of_not_isLocallyConstant p (G := decomposition L v)
        (ρ := fun d => partRep A D i d) h1 hcont (aeval_partOp A D i) ψ hψ u
      have hw0 := cocycle_eq_zero_of_not_isLocallyConstant p (G := decomposition L v)
        (ρ := fun d => partRep A D i d) h1 hcont (aeval_partOp A D i) ψ hψ w
      refine ⟨0, IsLocallyConstant.const 0, fun g h => ?_⟩
      have hu0' : u.1 g = 0 := by rw [show u = 0 from hu0]; rfl
      have hw0' : w.1 h = 0 := by rw [show w = 0 from hw0]; rfl
      rw [hu0', hw0', map_zero, map_zero, LinearMap.zero_apply, mul_zero, reductionP_zero]
      simp

end B0199.Cyclic
