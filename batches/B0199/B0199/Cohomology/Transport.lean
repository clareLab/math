module

public import B0199.Cohomology.SelmerFinite
public import B0199.Algebra.DualBasis

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology IntegralRepresentation

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

section Twist

variable {G : Type} [Group G] (ρ : Representation ℚ_[p] G (SpaceP p n))
  (Z : Module.End ℚ_[p] (SpaceP p n))

theorem pow_mod_prime (hZp : Z ^ p = 1) (k : ℕ) : Z ^ (k % p) = Z ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k p, pow_add, pow_mul, hZp, one_pow, one_mul]

theorem twistP_mul (hZρ : ∀ g, Z * ρ g = ρ g * Z) (hZp : Z ^ p = 1)
    (χ : G →* Multiplicative (ZMod p)) (g h : G) :
    twistP p ρ Z χ (g * h) = twistP p ρ Z χ g * twistP p ρ Z χ h := by
  unfold twistP
  rw [_root_.map_mul χ, toAdd_mul, ZMod.val_add, pow_mod_prime Z hZp, pow_add, _root_.map_mul ρ]
  have hc : Commute (Z ^ (Multiplicative.toAdd (χ h)).val) (ρ g) :=
    Commute.pow_left (hZρ g) _
  simp only [mul_assoc]
  congr 1
  rw [← mul_assoc, hc.eq, mul_assoc]

theorem twistP_one (χ : G →* Multiplicative (ZMod p)) : twistP p ρ Z χ 1 = 1 := by
  simp [twistP]

end Twist

variable {F L : Type} [Field F] [Field L] [Algebra F L]
  (ρ : Representation ℚ_[p] Gal(L/F) (SpaceP p n)) (Z : Module.End ℚ_[p] (SpaceP p n))
  (hZρ : ∀ g, Z * ρ g = ρ g * Z) (hZp : Z ^ p = 1) (χ : PChar p F L)
  {n' : ℕ} (M : SpaceP p n' ≃ₗ[ℚ_[p]] SpaceP p n)
  (hT : (∀ g, ∀ x ∈ M '' integralCube p n', ρ g x ∈ M '' integralCube p n') ∧
    ∀ x ∈ M '' integralCube p n', Z x ∈ M '' integralCube p n')

include hT in
theorem twistP_mem_lattice (g : Gal(L/F)) {x : SpaceP p n} (hx : x ∈ M '' integralCube p n') :
    twistP p ρ Z χ.1 g x ∈ M '' integralCube p n' := by
  change (Z ^ _) (ρ g x) ∈ _
  generalize (Multiplicative.toAdd (χ.1 g)).val = k
  induction k with
  | zero => exact hT.1 g x hx
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact hT.2 _ ih

include hZρ hZp in
def latticeRep : IntegralRepresentation p Gal(L/F) n' where
  toFun g := M.symm.toLinearMap ∘ₗ twistP p ρ Z χ.1 g ∘ₗ M.toLinearMap
  map_one := by
    refine LinearMap.ext fun x => ?_
    change M.symm (twistP p ρ Z χ.1 1 (M x)) = x
    rw [twistP_one, one_apply_eq_self, LinearEquiv.symm_apply_apply]
  map_mul g h := by
    refine LinearMap.ext fun x => ?_
    change M.symm (twistP p ρ Z χ.1 (g * h) (M x)) =
      M.symm (twistP p ρ Z χ.1 g (M (M.symm (twistP p ρ Z χ.1 h (M x)))))
    rw [twistP_mul ρ Z hZρ hZp, LinearEquiv.apply_symm_apply]
    rfl
  integral g x hx := by
    obtain ⟨y, hy, hyx⟩ := twistP_mem_lattice ρ Z χ M hT g ⟨x, hx, rfl⟩
    change M.symm (twistP p ρ Z χ.1 g (M x)) ∈ _
    rw [← hyx, LinearEquiv.symm_apply_apply]
    exact hy

theorem latticeRep_apply (g : Gal(L/F)) (x : SpaceP p n') :
    (latticeRep ρ Z hZρ hZp χ M hT).toFun g x = M.symm (twistP p ρ Z χ.1 g (M x)) := rfl

theorem continuousIntegral_latticeRep
    (hc : Continuous fun x : Gal(L/F) × SpaceP p n => ρ x.1 x.2) :
    ContinuousIntegral (latticeRep ρ Z hZρ hZp χ M hT) := by
  show Continuous fun x : Gal(L/F) × SpaceP p n' => (latticeRep ρ Z hZρ hZp χ M hT).toFun x.1 x.2
  rw [continuous_iff_continuousAt]
  rintro ⟨g₀, x₀⟩
  have hloc : ∀ᶠ y in 𝓝 (g₀, x₀), χ.1 y.1 = χ.1 g₀ :=
    (continuous_fst.tendsto (g₀, x₀)).eventually
      ((IsLocallyConstant.iff_eventually_eq _).mp χ.2 g₀)
  let E : SpaceP p n →ₗ[ℚ_[p]] SpaceP p n' :=
    M.symm.toLinearMap ∘ₗ Z ^ (Multiplicative.toAdd (χ.1 g₀)).val
  have hcont : Continuous fun y : Gal(L/F) × SpaceP p n' => E (ρ y.1 (M y.2)) :=
    (continuous_spaceP p E).comp (hc.comp (continuous_fst.prodMk
      ((continuous_spaceP p M.toLinearMap).comp continuous_snd)))
  refine hcont.continuousAt.congr ?_
  filter_upwards [hloc] with y hy
  change E (ρ y.1 (M y.2)) = M.symm (twistP p ρ Z χ.1 y.1 (M y.2))
  simp only [E, twistP, hy, LinearMap.comp_apply, mul_apply_eq_comp]
  rfl

theorem latticeRep_intertwine (g : Gal(L/F)) (x : SpaceP p n) :
    M.symm (twistP p ρ Z χ.1 g x) = (latticeRep ρ Z hZρ hZp χ M hT).toFun g (M.symm x) := by
  rw [latticeRep_apply, LinearEquiv.apply_symm_apply]

theorem latticeRep_intertwine_inv (g : Gal(L/F)) (x : SpaceP p n') :
    M ((latticeRep ρ Z hZρ hZp χ M hT).toFun g x) = twistP p ρ Z χ.1 g (M x) := by
  rw [latticeRep_apply, LinearEquiv.apply_symm_apply]

variable [NumberField F]

theorem latticeRep_intertwine_local (v : Place F) (d : decomposition L v) (x : SpaceP p n) :
    M.symm (localTwistP p L ρ Z v (χ.1.comp (decomposition L v).subtype) d x) =
      (latticeRep ρ Z hZρ hZp χ M hT).restrictTo (decomposition L v) d (M.symm x) :=
  latticeRep_intertwine ρ Z hZρ hZp χ M hT d x

open scoped Classical in
def transportConditions (S₀ : Finset (PrimeIdeal F)) (C : LocalConditionsP p L ρ Z) (v : Place F) :
    Submodule ℚ_[p] (H1P p ((latticeRep ρ Z hZρ hZp χ M hT).restrictTo (decomposition L v))) :=
  if IsOld S₀ v then (C v (χ.1.comp (decomposition L v).subtype)).map
    (h1MapP p _ _ M.symm.toLinearMap (latticeRep_intertwine_local ρ Z hZρ hZp χ M hT v))
  else ⊥

def globalTransport :
    H1P p (twistP p ρ Z χ.1) →ₗ[ℚ_[p]] H1P p (latticeRep ρ Z hZρ hZp χ M hT).toFun :=
  h1MapP p _ _ M.symm.toLinearMap (latticeRep_intertwine ρ Z hZρ hZp χ M hT)

def globalTransportInv :
    H1P p (latticeRep ρ Z hZρ hZp χ M hT).toFun →ₗ[ℚ_[p]] H1P p (twistP p ρ Z χ.1) :=
  h1MapP p _ _ M.toLinearMap (latticeRep_intertwine_inv ρ Z hZρ hZp χ M hT)

omit [NumberField F] in
theorem globalTransport_inv (c : H1P p (latticeRep ρ Z hZρ hZp χ M hT).toFun) :
    globalTransport ρ Z hZρ hZp χ M hT (globalTransportInv ρ Z hZρ hZp χ M hT c) = c := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  change Submodule.Quotient.mk _ = _
  congr 1
  exact Subtype.ext (funext fun g => LinearEquiv.symm_apply_apply M (u.1 g))

omit [NumberField F] in
theorem globalTransport_injective : Function.Injective (globalTransport ρ Z hZρ hZp χ M hT) :=
  h1MapP_injective p _ (latticeRep_intertwine_inv ρ Z hZρ hZp χ M hT)
    (fun x => LinearEquiv.apply_symm_apply M x)

theorem restriction_globalTransport (v : Place F) (c : H1P p (twistP p ρ Z χ.1)) :
    restrictionH1P p (decomposition L v) (latticeRep ρ Z hZρ hZp χ M hT).toFun
        ((latticeRep ρ Z hZρ hZp χ M hT).restrictTo _) (fun _ => rfl)
        (globalTransport ρ Z hZρ hZp χ M hT c) =
      h1MapP p _ _ M.symm.toLinearMap (latticeRep_intertwine_local ρ Z hZρ hZp χ M hT v)
        (restrictionH1P p (decomposition L v) (twistP p ρ Z χ.1)
          (localTwistP p L ρ Z v (χ.1.comp (decomposition L v).subtype)) (fun _ => rfl) c) := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rfl

theorem localTransport_injective (v : Place F) :
    Function.Injective (h1MapP p _ _ M.symm.toLinearMap
      (latticeRep_intertwine_local ρ Z hZρ hZp χ M hT v)) :=
  h1MapP_injective p _ (r := M.toLinearMap) (fun d x => by
    change M (M.symm _) = _
    rw [LinearEquiv.apply_symm_apply]
    rfl) (fun x => LinearEquiv.apply_symm_apply M x)

theorem mem_conditions_of_transport (S₀ : Finset (PrimeIdeal F)) (C : LocalConditionsP p L ρ Z)
    {q : PrimeIdeal F} (hq : q ∈ S₀)
    (z : cocyclesP p ((latticeRep ρ Z hZρ hZp χ M hT).restrictTo (decomposition L (.inl q))))
    (hz : Submodule.Quotient.mk z ∈ transportConditions ρ Z hZρ hZp χ M hT S₀ C (.inl q))
    (y : cocyclesP p (localTwistP p L ρ Z (.inl q) (χ.1.comp (decomposition L (.inl q)).subtype)))
    (hy : ∀ d, y.1 d = M (z.1 d)) :
    Submodule.Quotient.mk y ∈ C (.inl q) (χ.1.comp (decomposition L (.inl q)).subtype) := by
  classical
  unfold transportConditions at hz
  simp only [show IsOld S₀ (.inl q) from hq, ↓reduceIte] at hz
  obtain ⟨c, hc, hce⟩ := hz
  obtain ⟨y₀, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [h1MapP_mk, Submodule.Quotient.eq] at hce
  obtain ⟨x, hx⟩ := hce
  have heq : (Submodule.Quotient.mk y : H1P p _) = Submodule.Quotient.mk y₀ := by
    rw [Submodule.Quotient.eq]
    refine ⟨-M x, fun d => ?_⟩
    have h1 := congrArg M (hx d)
    change M (M.symm (y₀.1 d) - z.1 d) =
      M ((latticeRep ρ Z hZρ hZp χ M hT).toFun d x - x) at h1
    rw [map_sub, map_sub, LinearEquiv.apply_symm_apply, latticeRep_intertwine_inv] at h1
    change y.1 d - y₀.1 d = twistP p ρ Z χ.1 d (-M x) - -M x
    rw [hy d, ← neg_sub (y₀.1 d), h1, map_neg]
    abel
  rw [heq]
  exact hc

theorem mem_transport_of_conditions (S₀ : Finset (PrimeIdeal F)) (C : LocalConditionsP p L ρ Z)
    {q : PrimeIdeal F} (hq : q ∈ S₀)
    (y : cocyclesP p (localTwistP p L ρ Z (.inl q) (χ.1.comp (decomposition L (.inl q)).subtype)))
    (hy : Submodule.Quotient.mk y ∈ C (.inl q) (χ.1.comp (decomposition L (.inl q)).subtype))
    (z : cocyclesP p ((latticeRep ρ Z hZρ hZp χ M hT).restrictTo (decomposition L (.inl q))))
    (hz : ∀ d, z.1 d = M.symm (y.1 d)) :
    Submodule.Quotient.mk z ∈ transportConditions ρ Z hZρ hZp χ M hT S₀ C (.inl q) := by
  classical
  unfold transportConditions
  simp only [show IsOld S₀ (.inl q) from hq, ↓reduceIte]
  refine ⟨_, hy, ?_⟩
  rw [h1MapP_mk]
  congr 1
  exact Subtype.ext (funext fun d => (hz d).symm)

theorem finrank_transportConditions (S₀ : Finset (PrimeIdeal F)) (C : LocalConditionsP p L ρ Z)
    {q : PrimeIdeal F} (hq : q ∈ S₀) :
    Module.finrank ℚ_[p] (transportConditions ρ Z hZρ hZp χ M hT S₀ C (.inl q)) =
      Module.finrank ℚ_[p] (C (.inl q) (χ.1.comp (decomposition L (.inl q)).subtype)) := by
  classical
  have e : transportConditions ρ Z hZρ hZp χ M hT S₀ C (.inl q) =
      (C (.inl q) (χ.1.comp (decomposition L (.inl q)).subtype)).map
        (h1MapP p _ _ M.symm.toLinearMap (latticeRep_intertwine_local ρ Z hZρ hZp χ M hT _)) := by
    unfold transportConditions
    simp only [show IsOld S₀ (.inl q) from hq, ↓reduceIte]
  rw [e]
  exact (Submodule.equivMapOfInjective _ (localTransport_injective ρ Z hZρ hZp χ M hT _)
    _).finrank_eq.symm

theorem finiteDimensional_conditions_of_transport (S₀ : Finset (PrimeIdeal F))
    (C : LocalConditionsP p L ρ Z) {q : PrimeIdeal F} (hq : q ∈ S₀)
    [h : FiniteDimensional ℚ_[p] (transportConditions ρ Z hZρ hZp χ M hT S₀ C (.inl q))] :
    FiniteDimensional ℚ_[p] (C (.inl q) (χ.1.comp (decomposition L (.inl q)).subtype)) := by
  classical
  have e : transportConditions ρ Z hZρ hZp χ M hT S₀ C (.inl q) =
      (C (.inl q) (χ.1.comp (decomposition L (.inl q)).subtype)).map
        (h1MapP p _ _ M.symm.toLinearMap (latticeRep_intertwine_local ρ Z hZρ hZp χ M hT _)) := by
    unfold transportConditions
    simp only [show IsOld S₀ (.inl q) from hq, ↓reduceIte]
  rw [e] at h
  exact LinearEquiv.finiteDimensional
    (Submodule.equivMapOfInjective _ (localTransport_injective ρ Z hZρ hZp χ M hT _) _).symm

omit [NumberField F] in
theorem finrank_ker_latticeRep {g : Gal(L/F)} (hg : χ.1 g = 1) :
    Module.finrank ℚ_[p] (LinearMap.ker ((latticeRep ρ Z hZρ hZp χ M hT).toFun g -
      LinearMap.id)) = Module.finrank ℚ_[p] (LinearMap.ker (ρ g - LinearMap.id)) := by
  have hker : LinearMap.ker ((latticeRep ρ Z hZρ hZp χ M hT).toFun g - LinearMap.id) =
      (LinearMap.ker (ρ g - LinearMap.id)).comap M.toLinearMap := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, Submodule.mem_comap,
      latticeRep_apply, twistP, hg, toAdd_one, ZMod.val_zero, pow_zero, one_mul]
    constructor
    · intro h
      have := congrArg M h
      rw [map_sub, LinearEquiv.apply_symm_apply, map_zero] at this
      exact this
    · intro h
      have h' : ρ g (M x) = M x := sub_eq_zero.mp h
      change M.symm (ρ g (M x)) - x = 0
      rw [h', LinearEquiv.symm_apply_apply, sub_self]
  rw [hker, Submodule.comap_equiv_eq_map_symm]
  exact (LinearEquiv.finrank_map_eq M.symm _)

theorem map_selmerP_eq (S₀ : Finset (PrimeIdeal F)) (C : LocalConditionsP p L ρ Z) :
    (selmerP p L ρ Z S₀ C χ).map (globalTransport ρ Z hZρ hZp χ M hT) =
      rationalSelmer (latticeRep ρ Z hZρ hZp χ M hT)
        (transportConditions ρ Z hZρ hZp χ M hT S₀ C) := by
  classical
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine Submodule.mem_iInf _ |>.mpr fun v => ?_
    have hv := (Submodule.mem_iInf _).mp hy v
    rw [Submodule.mem_comap] at hv ⊢
    rw [restriction_globalTransport]
    unfold transportConditions
    split_ifs with hold
    · simp only [hold, ↓reduceIte] at hv
      exact ⟨_, hv, rfl⟩
    · simp only [hold, ↓reduceIte, Submodule.mem_bot] at hv
      rw [hv, map_zero]
      exact Submodule.zero_mem _
  · intro hx
    refine ⟨globalTransportInv ρ Z hZρ hZp χ M hT x, ?_, globalTransport_inv ρ Z hZρ hZp χ M hT x⟩
    refine Submodule.mem_iInf _ |>.mpr fun v => ?_
    have hv := (Submodule.mem_iInf _).mp hx v
    rw [Submodule.mem_comap] at hv ⊢
    rw [← globalTransport_inv ρ Z hZρ hZp χ M hT x, restriction_globalTransport] at hv
    unfold transportConditions at hv
    split_ifs with hold
    · simp only [hold, ↓reduceIte] at hv
      obtain ⟨c, hc, hce⟩ := hv
      rw [← localTransport_injective ρ Z hZρ hZp χ M hT v hce]
      exact hc
    · simp only [hold, ↓reduceIte, Submodule.mem_bot] at hv
      rw [Submodule.mem_bot]
      exact (localTransport_injective ρ Z hZρ hZp χ M hT v) (hv.trans (map_zero _).symm)

theorem finrank_selmerP_eq (S₀ : Finset (PrimeIdeal F)) (C : LocalConditionsP p L ρ Z) :
    Module.finrank ℚ_[p] (selmerP p L ρ Z S₀ C χ) =
      Module.finrank ℚ_[p] (rationalSelmer (latticeRep ρ Z hZρ hZp χ M hT)
        (transportConditions ρ Z hZρ hZp χ M hT S₀ C)) := by
  rw [← map_selmerP_eq ρ Z hZρ hZp χ M hT S₀ C]
  exact (Submodule.equivMapOfInjective _ (globalTransport_injective ρ Z hZρ hZp χ M hT)
    _).finrank_eq

theorem finiteDimensional_selmerP (S₀ : Finset (PrimeIdeal F)) (C : LocalConditionsP p L ρ Z)
    [h : FiniteDimensional ℚ_[p] (rationalSelmer (latticeRep ρ Z hZρ hZp χ M hT)
      (transportConditions ρ Z hZρ hZp χ M hT S₀ C))] :
    FiniteDimensional ℚ_[p] (selmerP p L ρ Z S₀ C χ) := by
  rw [← map_selmerP_eq ρ Z hZρ hZp χ M hT S₀ C] at h
  exact LinearEquiv.finiteDimensional
    (Submodule.equivMapOfInjective _ (globalTransport_injective ρ Z hZρ hZp χ M hT) _).symm

end B0199.Cyclic
