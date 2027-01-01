module

public import B0199.Statements.Main
public import B0199.Pieces.DualSelmer
public import B0199.Galois.Traces

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
  {A : CyclicRealization p F L}

def GoodMapP (A : CyclicRealization p F L)
    (f : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1)))) : Prop :=
  IsEquivariantP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) f ∧
    LocalMapP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) (tensorD p A.rep)
      (zetaOp p (2 * A.dimension)) f A.twistKummer A.twistKummer

theorem GoodMapP.add {f g : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1)))}
    (hf : GoodMapP A f) (hg : GoodMapP A g) : GoodMapP A (f + g) :=
  ⟨hf.1.add hg.1, localMapP_add hf.1 hg.1 hf.2 hg.2⟩

theorem GoodMapP.smul (c : ℚ_[p]) {f : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1)))}
    (hf : GoodMapP A f) : GoodMapP A (c • f) :=
  ⟨hf.1.smul c, localMapP_smul c hf.1 hf.2⟩

theorem goodMapP_zero : GoodMapP A 0 := ⟨isEquivariantP_zero, localMapP_zero⟩

theorem twist_of_equivariant {f : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1)))}
    (hf : IsEquivariantP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) f) (v : Place F)
    (ψ : decomposition L v →* Multiplicative (ZMod p)) :
    ∀ (d : decomposition L v) x,
      f (localTwistP p L (tensorD p A.rep) (zetaOp p (2 * A.dimension)) v ψ d x) =
        localTwistP p L (tensorD p A.rep) (zetaOp p (2 * A.dimension)) v ψ d (f x) :=
  twistP_intertwine p (ρ := fun d : decomposition L v => tensorD p A.rep d)
    (σ := fun d : decomposition L v => tensorD p A.rep d) (fun g x => hf.1 g x) hf.2 ψ

theorem h1MapP_mem_twistKummer {f : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1)))}
    (hf : GoodMapP A f) (v : Place F) (ψ : decomposition L v →* Multiplicative (ZMod p)) :
    ∀ c ∈ A.twistKummer v ψ, h1MapP p _ _ f (twist_of_equivariant hf.1 v ψ) c ∈
      A.twistKummer v ψ := by
  intro c hc
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact hf.2 v ψ u _ (fun d => rfl) hc

theorem kummerTrace_eq {f : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1)))}
    (hf : GoodMapP A f) (v : Place F) (ψ : decomposition L v →* Multiplicative (ZMod p)) :
    kummerTrace A v ψ f = LinearMap.trace ℚ_[p] _
      ((h1MapP p _ _ f (twist_of_equivariant hf.1 v ψ)).restrict
        (h1MapP_mem_twistKummer hf v ψ)) := by
  unfold kummerTrace
  split_ifs with h1 h2
  · rfl
  · exact absurd (h1MapP_mem_twistKummer hf v ψ) h2
  · exact absurd (twist_of_equivariant hf.1 v ψ) h1

theorem kummerTrace_add {f g : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1)))}
    (hf : GoodMapP A f) (hg : GoodMapP A g) (v : Place F)
    (ψ : decomposition L v →* Multiplicative (ZMod p)) :
    kummerTrace A v ψ (f + g) = kummerTrace A v ψ f + kummerTrace A v ψ g := by
  have e : (h1MapP p _ _ (f + g) (twist_of_equivariant (hf.add hg).1 v ψ)).restrict
      (h1MapP_mem_twistKummer (hf.add hg) v ψ) =
      (h1MapP p _ _ f (twist_of_equivariant hf.1 v ψ)).restrict
        (h1MapP_mem_twistKummer hf v ψ) +
      (h1MapP p _ _ g (twist_of_equivariant hg.1 v ψ)).restrict
        (h1MapP_mem_twistKummer hg v ψ) := by
    refine LinearMap.ext fun c => Subtype.ext ?_
    obtain ⟨c, hc⟩ := c
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    simp only [LinearMap.add_apply, LinearMap.coe_restrict_apply, Submodule.coe_add]
    rw [h1MapP_mk, h1MapP_mk, h1MapP_mk, ← Submodule.Quotient.mk_add]
    exact congrArg _ (Subtype.ext (funext fun d => LinearMap.add_apply f g (u.1 d)))
  exact (kummerTrace_eq (hf.add hg) v ψ).trans ((congrArg _ e).trans ((map_add _ _ _).trans
    (congrArg₂ (· + ·) (kummerTrace_eq hf v ψ).symm (kummerTrace_eq hg v ψ).symm)))

theorem kummerTrace_smul (a : ℚ_[p]) {f : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1)))}
    (hf : GoodMapP A f) (v : Place F) (ψ : decomposition L v →* Multiplicative (ZMod p)) :
    kummerTrace A v ψ (a • f) = a * kummerTrace A v ψ f := by
  have e : (h1MapP p _ _ (a • f) (twist_of_equivariant (hf.smul a).1 v ψ)).restrict
      (h1MapP_mem_twistKummer (hf.smul a) v ψ) =
      a • (h1MapP p _ _ f (twist_of_equivariant hf.1 v ψ)).restrict
        (h1MapP_mem_twistKummer hf v ψ) := by
    refine LinearMap.ext fun c => Subtype.ext ?_
    obtain ⟨c, hc⟩ := c
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    simp only [LinearMap.smul_apply, LinearMap.coe_restrict_apply, Submodule.coe_smul]
    rw [h1MapP_mk, h1MapP_mk, ← Submodule.Quotient.mk_smul]
    exact congrArg _ (Subtype.ext (funext fun d => LinearMap.smul_apply a f (u.1 d)))
  exact (kummerTrace_eq (hf.smul a) v ψ).trans ((congrArg _ e).trans ((map_smul _ _ _).trans
    (congrArg (a • ·) (kummerTrace_eq hf v ψ).symm)))

theorem kummerTrace_zero (v : Place F) (ψ : decomposition L v →* Multiplicative (ZMod p)) :
    kummerTrace A v ψ 0 = 0 := by
  rw [kummerTrace_eq goodMapP_zero]
  convert LinearMap.map_zero (LinearMap.trace ℚ_[p] (A.twistKummer v ψ))
  refine LinearMap.ext fun c => Subtype.ext ?_
  obtain ⟨c, hc⟩ := c
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  change Submodule.Quotient.mk _ = 0
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨0, fun g => by simp; rfl⟩

def kummerGenerator (A : CyclicRealization p F L) (x : A.Endomorphisms × ℕ) :
    Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1))) :=
  tensorMap p (A.endAction x.1) * zetaOp p (2 * A.dimension) ^ x.2

theorem goodMapP_kummerGenerator (hEq : EquivarianceP A) (hK : TwistKummerEndP A)
    (x : A.Endomorphisms × ℕ) : GoodMapP A (kummerGenerator A x) :=
  ⟨(isEquivariantP_tensorMap_endAction hEq x.1).mul (isEquivariantP_pow isEquivariantP_zetaOp _),
    localMapP_mul (isEquivariantP_pow isEquivariantP_zetaOp _) (hK _ (Or.inl ⟨x.1, rfl⟩))
      (localMapP_pow isEquivariantP_zetaOp (hK _ (Or.inr rfl)) _)⟩

theorem mem_span_kummerGenerator (hF : FaltingsP A)
    {E : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1)))}
    (hE : IsEquivariantP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) E) :
    E ∈ Submodule.span ℚ_[p] (Set.range (kummerGenerator A)) := by
  rw [eq_sum_of_commute_zetaOp p E hE.2]
  refine Submodule.sum_mem _ fun k _ => ?_
  have hc := hF.2.1 _ (centralizerCoefficient_commute p A.rep E hE.1 k)
  let R : Module.End ℚ_[p] (SpaceP p (2 * A.dimension)) →ₗ[ℚ_[p]]
      Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1))) :=
    LinearMap.mulRight ℚ_[p] (zetaOp p (2 * A.dimension) ^ (k : ℕ)) ∘ₗ
      (tensorMapAlgHom p).toLinearMap
  have hR : R '' Set.range A.endAction ⊆ Set.range (kummerGenerator A) := by
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨(u, (k : ℕ)), rfl⟩
  have := Submodule.mem_map_of_mem (f := R) hc
  rw [Submodule.map_span] at this
  exact Submodule.span_mono hR this

theorem exists_pairing_part (hP : PolarisationP A)
    (D : Decomposition (actionFamily p (fun g => tensorD p A.rep g) (zetaOp p (2 * A.dimension))))
    (i : Fin D.length) : ∃ j, ∃ x ∈ D.part i, ∃ y ∈ D.part j, weilD p A.weil x y ≠ 0 := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (D.simple i).2.1
  have hy : ∃ y, weilD p A.weil x y ≠ 0 := by
    by_contra h
    push Not at h
    exact hx0 (weilD_left_nondegenerate A.weil hP.2.1 x h)
  obtain ⟨y, hy⟩ := hy
  rw [← D.sum y, map_sum] at hy
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  exact ⟨j, x, hx, D.proj j y, D.mem j y, hj⟩

theorem trace_kummerGenerator_infinity (x : A.Endomorphisms × ℕ) (c : Gal(L/F)) :
    LinearMap.trace ℚ_[p] _ (kummerGenerator A x * ((2 : ℚ_[p])⁻¹ • (1 + tensorD p A.rep c))) =
      (2 : ℚ_[p])⁻¹ * LinearMap.trace ℚ_[p] _ (A.endAction x.1 * (1 + A.rep c)) *
        Matrix.trace (companionP p ^ x.2) := by
  rw [show kummerGenerator A x * ((2 : ℚ_[p])⁻¹ • (1 + tensorD p A.rep c)) = _ from
    tensorMap_mul_zetaOp_pow_mul_half p (A.endAction x.1) (A.rep c) x.2, map_smul,
    trace_tensorMap_mul_zetaOp_pow, smul_eq_mul, mul_assoc]

set_option maxHeartbeats 4000000 in
theorem finrank_ker_partRep_eq_trace
    (D : Decomposition (actionFamily p (fun g => tensorD p A.rep g) (zetaOp p (2 * A.dimension))))
    (i : Fin D.length) {c : Gal(L/F)} (hc : c * c = 1) :
    (Module.finrank ℚ_[p] (LinearMap.ker (partRep A D i c - LinearMap.id)) : ℚ_[p]) =
      LinearMap.trace ℚ_[p] _ (D.proj i * ((2 : ℚ_[p])⁻¹ • (1 + tensorD p A.rep c))) := by
  set T := tensorD p A.rep c
  set E := D.proj i * ((2 : ℚ_[p])⁻¹ • (1 + T))
  have hT : T * T = 1 := by rw [← map_mul, hc, map_one]
  have hPT : D.proj i * T = T * D.proj i := LinearMap.ext fun x => D.commute i (some c) x
  have h2 : (2 : ℚ_[p]) ≠ 0 := two_ne_zero
  have hTE : T * E = E := mul_half_projection p _ _ hPT hT
  have hEE : ∀ x, E (E x) = E x := by
    intro x
    have hP : ∀ y, D.proj i (D.proj i y) = D.proj i y := fun y => D.proj_self i _ (D.mem i y)
    change D.proj i ((2 : ℚ_[p])⁻¹ • (E x + T (E x))) = E x
    rw [show T (E x) = E x from LinearMap.congr_fun hTE x, ← two_smul ℚ_[p] (E x), smul_smul,
      inv_mul_cancel₀ h2, one_smul]
    change D.proj i (D.proj i _) = _
    exact hP _
  have hproj : LinearMap.IsProj (LinearMap.range E) E :=
    ⟨fun x => LinearMap.mem_range_self E x, fun x ⟨y, hy⟩ => hy ▸ hEE y⟩
  rw [hproj.trace]
  have hmap : (LinearMap.ker (partRep A D i c - LinearMap.id)).map (partInclusion A D i) =
      LinearMap.range E := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : partRep A D i c y = y := sub_eq_zero.mp hy
      refine ⟨partInclusion A D i y, ?_⟩
      change D.proj i ((2 : ℚ_[p])⁻¹ • (partInclusion A D i y + T (partInclusion A D i y))) = _
      rw [show T (partInclusion A D i y) = partInclusion A D i y by
          rw [← partInclusion_rep, hy'], ← two_smul ℚ_[p] (partInclusion A D i y), smul_smul,
        inv_mul_cancel₀ h2, one_smul, D.proj_self i (partInclusion A D i y) (inclusionP_mem p y)]
    · rintro ⟨w, rfl⟩
      have hmem : E w ∈ D.part i := D.mem i _
      obtain ⟨y, hy⟩ := exists_inclusionP_eq p hmem
      refine ⟨y, ?_, hy⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
      apply partInclusion_injective A D i
      rw [partInclusion_rep]
      change T (partInclusion A D i y) = partInclusion A D i y
      change inclusionP p _ y = E w at hy
      change T (inclusionP p _ y) = inclusionP p _ y
      rw [hy]
      exact LinearMap.congr_fun hTE w
  rw [← hmap, (Submodule.equivMapOfInjective _ (partInclusion_injective A D i) _).finrank_eq]

theorem goodMapP_proj (hEq : EquivarianceP A) (hF : FaltingsP A) (hK : TwistKummerEndP A)
    (D : Decomposition (actionFamily p (fun g => tensorD p A.rep g) (zetaOp p (2 * A.dimension))))
    (i : Fin D.length) : GoodMapP A (D.proj i) :=
  ⟨isEquivariantP_proj D i, localMap_of_equivariant hEq hF hK _ (isEquivariantP_proj D i)⟩

set_option maxHeartbeats 4000000 in
theorem finrank_partConditions_eq_kummerTrace (hEq : EquivarianceP A) (hF : FaltingsP A)
    (hK : TwistKummerEndP A)
    (D : Decomposition (actionFamily p (fun g => tensorD p A.rep g) (zetaOp p (2 * A.dimension))))
    (i : Fin D.length) (v : Place F) (ψ : decomposition L v →* Multiplicative (ZMod p))
    [FiniteDimensional ℚ_[p] (A.twistKummer v ψ)] :
    (Module.finrank ℚ_[p] (partConditions A D i v ψ) : ℚ_[p]) = kummerTrace A v ψ (D.proj i) := by
  have hg := goodMapP_proj hEq hF hK D i
  rw [kummerTrace_eq hg]
  set Pe := (h1MapP p _ _ (D.proj i) (twist_of_equivariant hg.1 v ψ)).restrict
    (h1MapP_mem_twistKummer hg v ψ)
  have hidem : ∀ c, Pe (Pe c) = Pe c := by
    rintro ⟨c, hc⟩
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    refine Subtype.ext ?_
    simp only [Pe, LinearMap.coe_restrict_apply]
    rw [h1MapP_mk, h1MapP_mk]
    exact congrArg _ (Subtype.ext (funext fun d => D.proj_self i _ (D.mem i _)))
  rw [trace_eq_finrank_range p Pe hidem]
  congr 1
  have hι := h1MapP_injective p (partInclusion_twist A D i v ψ) (r := partRetraction A D i)
    (partRetraction_twist A D i v ψ) (partRetraction_inclusion A D i)
  have hmap : (partConditions A D i v ψ).map (h1MapP p _ _ (partInclusion A D i)
      (partInclusion_twist A D i v ψ)) = (LinearMap.range Pe).map (A.twistKummer v ψ).subtype := by
    ext x
    constructor
    · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
      refine ⟨⟨_, h1MapP_mem_twistKummer hg v ψ c hc⟩, ⟨⟨c, hc⟩, rfl⟩, ?_⟩
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      change h1MapP p _ _ (D.proj i) _ (Submodule.Quotient.mk u) =
        h1MapP p _ _ (partInclusion A D i) _ (h1MapP p _ _ (partRetraction A D i) _
          (Submodule.Quotient.mk u))
      rw [h1MapP_mk, h1MapP_mk, h1MapP_mk]
      exact congrArg _ (Subtype.ext (funext fun d => (partInclusion_retraction A D i _).symm))
    · rintro ⟨_, ⟨⟨c, hc⟩, rfl⟩, rfl⟩
      refine ⟨_, ⟨c, hc, rfl⟩, ?_⟩
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      change h1MapP p _ _ (partInclusion A D i) _ (h1MapP p _ _ (partRetraction A D i) _
          (Submodule.Quotient.mk u)) = h1MapP p _ _ (D.proj i) _ (Submodule.Quotient.mk u)
      rw [h1MapP_mk, h1MapP_mk, h1MapP_mk]
      exact congrArg _ (Subtype.ext (funext fun d => partInclusion_retraction A D i _))
  rw [(Submodule.equivMapOfInjective _ hι _).finrank_eq, hmap,
    (Submodule.equivMapOfInjective _ (A.twistKummer v ψ).injective_subtype _).finrank_eq.symm]

set_option maxHeartbeats 4000000 in
theorem finiteDimensional_twistKummer {𝒜 : CyclicRealizationClass} [IsAlgClosure F L]
    (hE : GeneralSelmerHypotheses 𝒜) (hA : A ∈ 𝒜 p F L)
    (D : Decomposition (actionFamily p (fun g => tensorD p A.rep g) (zetaOp p (2 * A.dimension))))
    {q : PrimeIdeal F} (hq : q ∈ A.badPrimes) (χ : PChar p F L) :
    FiniteDimensional ℚ_[p]
      (A.twistKummer (.inl q) (χ.1.comp (decomposition L (.inl q)).subtype)) := by
  have hT := hE.torsion p F L A hA
  have hP := hE.polarisation p F L A hA
  have hF7 := hE.localTorsionFinite p F L A hA
  have hEq := hE.equivariance p F L A hA
  have hF := hE.faltings p F L A hA
  have hK := hE.twistKummerEnd p F L A hA
  set ψ := χ.1.comp (decomposition L (.inl q)).subtype
  have hpart : ∀ k : Fin D.length, FiniteDimensional ℚ_[p] (partConditions A D k (.inl q) ψ) := by
    intro k
    obtain ⟨j, hxy⟩ := exists_pairing_part hP D k
    have hσ := continuousIntegral_leftRep D hP hxy hT χ (hE.continuity p F L A hA)
    have hτ := continuousIntegral_rightRep D hP hxy hT χ (hE.continuity p F L A hA)
    have hFD := finiteDimensional_localH1 hσ hτ (isPerfectIntegralPairing_dot D hP hxy hT χ)
      hE.localEulerCharacteristic q (leftRep_fixed D hP hxy hT χ hF7 q)
      (rightRep_fixed D hP hxy hT χ hF7 q) (leftConditions D hP hxy hT χ (.inl q))
    exact finiteDimensional_conditions_of_transport (partRep A D k) (partOp A D k)
      (partOp_commute A D k) (partOp_pow_prime D k) χ (leftCoordinates D hP hxy hT)
      (leftCoordinates_stable D hP hxy hT) A.badPrimes (partConditions A D k) hq (h := hFD)
  let ι : ∀ k : Fin D.length,
      H1P p (localTwistP p L (partRep A D k) (partOp A D k) (.inl q) ψ) →ₗ[ℚ_[p]]
      H1P p (localTwistP p L (tensorD p A.rep) (zetaOp p (2 * A.dimension)) (.inl q) ψ) :=
    fun k => h1MapP p _ _ (partInclusion A D k) (partInclusion_twist A D k (.inl q) ψ)
  have hle : A.twistKummer (.inl q) ψ ≤ ⨆ k, (partConditions A D k (.inl q) ψ).map (ι k) := by
    intro c hc
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    have hsum : (Submodule.Quotient.mk u : H1P p _) =
        ∑ k, ι k (h1MapP p _ _ (partRetraction A D k) (partRetraction_twist A D k (.inl q) ψ)
          (Submodule.Quotient.mk u)) := by
      have e1 : u = ∑ k, cocycleMapP p _ _ (partInclusion A D k)
          (partInclusion_twist A D k (.inl q) ψ) (cocycleMapP p _ _ (partRetraction A D k)
            (partRetraction_twist A D k (.inl q) ψ) u) := by
        refine Subtype.ext (funext fun d => ?_)
        rw [Submodule.coe_sum, Finset.sum_apply]
        change u.1 d = ∑ k, partInclusion A D k (partRetraction A D k (u.1 d))
        simp only [partInclusion_retraction]
        exact (D.sum (u.1 d)).symm
      conv_lhs => rw [e1]
      exact map_sum (Submodule.mkQ _) _ _
    rw [hsum]
    exact Submodule.sum_mem _ fun k _ => Submodule.mem_iSup_of_mem k ⟨_, ⟨_, hc, rfl⟩, rfl⟩
  exact Submodule.finiteDimensional_of_le hle

end B0199.Cyclic
