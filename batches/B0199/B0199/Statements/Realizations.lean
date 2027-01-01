module

public import B0199.Statements.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.GroupTheory.Finiteness

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology TensorProduct

section TensorD

variable (p : ℕ) [Fact p.Prime]

def tensorColumns (m : ℕ) : SpaceP p (m * (p - 1)) ≃ₗ[ℚ_[p]] (Fin (p - 1) → SpaceP p m) where
  toFun x j i := x (finProdFinEquiv (i, j))
  invFun y k := y (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    funext k
    change x (finProdFinEquiv ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2)) = x k
    rw [Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv y := by
    funext j i
    change y (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2
      (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1 = y j i
    rw [Equiv.symm_apply_apply]

def tensorMap {m : ℕ} (f : Module.End ℚ_[p] (SpaceP p m)) :
    Module.End ℚ_[p] (SpaceP p (m * (p - 1))) :=
  (tensorColumns p m).symm.toLinearMap ∘ₗ
    LinearMap.pi (fun j => f ∘ₗ LinearMap.proj j) ∘ₗ (tensorColumns p m).toLinearMap

theorem tensorColumns_tensorMap {m : ℕ} (f : Module.End ℚ_[p] (SpaceP p m))
    (x : SpaceP p (m * (p - 1))) :
    tensorColumns p m (tensorMap p f x) = fun j => f (tensorColumns p m x j) := by
  change tensorColumns p m ((tensorColumns p m).symm
    (LinearMap.pi (fun j => f ∘ₗ LinearMap.proj j) (tensorColumns p m x))) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

def tensorD {G : Type} [Group G] {m : ℕ} (ρ : Representation ℚ_[p] G (SpaceP p m)) :
    Representation ℚ_[p] G (SpaceP p (m * (p - 1))) where
  toFun g := tensorMap p (ρ g)
  map_one' := by
    apply LinearMap.ext
    intro x
    apply (tensorColumns p m).injective
    rw [tensorColumns_tensorMap]
    simp
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    apply (tensorColumns p m).injective
    rw [mul_apply_eq_comp, tensorColumns_tensorMap, tensorColumns_tensorMap,
      tensorColumns_tensorMap]
    simp

def companionP : Matrix (Fin (p - 1)) (Fin (p - 1)) ℚ_[p] :=
  fun k j => (if k.val = j.val + 1 then 1 else 0) - if j.val = p - 2 then 1 else 0

def coefficientMap (m : ℕ) (A : Matrix (Fin (p - 1)) (Fin (p - 1)) ℚ_[p]) :
    Module.End ℚ_[p] (SpaceP p (m * (p - 1))) :=
  (tensorColumns p m).symm.toLinearMap ∘ₗ
    LinearMap.pi (fun k => ∑ j, A k j • LinearMap.proj j) ∘ₗ (tensorColumns p m).toLinearMap

def zetaOp (m : ℕ) : Module.End ℚ_[p] (SpaceP p (m * (p - 1))) :=
  coefficientMap p m (companionP p)

def deltaP : Matrix (Fin (p - 1)) (Fin (p - 1)) ℚ_[p] :=
  ((companionP p - companionP p ^ (p - 1)) ^ (p - 2))⁻¹

def traceWeight (j k : Fin (p - 1)) : ℚ_[p] :=
  Matrix.trace (deltaP p * companionP p ^ j.val * companionP p ^ ((p - 1) * k.val))

def weilD {m : ℕ} (e : LinearMap.BilinForm ℚ_[p] (SpaceP p m)) :
    LinearMap.BilinForm ℚ_[p] (SpaceP p (m * (p - 1))) :=
  ∑ j, ∑ k, traceWeight p j k •
    e.compl₁₂ (LinearMap.proj j ∘ₗ (tensorColumns p m).toLinearMap)
      (LinearMap.proj k ∘ₗ (tensorColumns p m).toLinearMap)

def constituentCount {G : Type} [Group G] {n : ℕ} (ρ : Representation ℚ_[p] G (SpaceP p n))
    (Z : Module.End ℚ_[p] (SpaceP p n)) : ℕ :=
  sSup {k | ∃ W : Fin k → Submodule ℚ_[p] (SpaceP p n),
    (∀ i, W i ≠ ⊥ ∧ (∀ g, ∀ x ∈ W i, ρ g x ∈ W i) ∧ ∀ x ∈ W i, Z x ∈ W i) ∧
      iSupIndep W ∧ ⨆ i, W i = ⊤}

end TensorD

section Supports

variable {F : Type} [Field F] [NumberField F] (L : Type) [Field L] [Algebra F L]

def fieldSupport (S : Finset (PrimeIdeal F)) (B : IntermediateField F L) :
    Set (PrimeIdeal F) :=
  {q | q ∉ S ∧ ∃ g ∈ (primeAbove L q).inertia Gal(L/F), g ∉ B.fixingSubgroup}

end Supports

structure FiniteGaloisModule (F L : Type) [Field F] [Field L] [Algebra F L] where
  M : Type
  [addCommGroup : AddCommGroup M]
  [finite : Finite M]
  [action : DistribMulAction Gal(L/F) M]
  orbit : ∀ m : M, IsLocallyConstant fun g : Gal(L/F) => g • m

attribute [instance] FiniteGaloisModule.addCommGroup FiniteGaloisModule.finite
  FiniteGaloisModule.action

namespace FiniteGaloisModule

variable {F L : Type} [Field F] [Field L] [Algebra F L] (X : FiniteGaloisModule F L)

def cocycles (H : Subgroup Gal(L/F)) : AddSubgroup (H → X.M) where
  carrier := {u | IsLocallyConstant u ∧ ∀ g h, u (g * h) = u g + (g : Gal(L/F)) • u h}
  zero_mem' := ⟨IsLocallyConstant.const 0, by simp⟩
  add_mem' := by
    rintro u w ⟨hu, eu⟩ ⟨hw, ew⟩
    refine ⟨hu.add hw, fun g h => ?_⟩
    simp only [Pi.add_apply, eu, ew, smul_add]
    abel
  neg_mem' := by
    rintro u ⟨hu, eu⟩
    refine ⟨hu.neg, fun g h => ?_⟩
    simp only [Pi.neg_apply, eu, smul_neg]
    abel

def coboundaries (H : Subgroup Gal(L/F)) : AddSubgroup (X.cocycles H) where
  carrier := {u | ∃ m : X.M, ∀ g, u.1 g = (g : Gal(L/F)) • m - m}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro u w ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, fun g => ?_⟩
    change u.1 g + w.1 g = _
    rw [ha, hb, smul_add]
    abel
  neg_mem' := by
    rintro u ⟨a, ha⟩
    refine ⟨-a, fun g => ?_⟩
    change -u.1 g = _
    rw [ha, smul_neg]
    abel

abbrev H1 (H : Subgroup Gal(L/F)) := X.cocycles H ⧸ X.coboundaries H

def restrictCocycle {H K : Subgroup Gal(L/F)} (hHK : H ≤ K) (u : X.cocycles K) :
    X.cocycles H :=
  ⟨fun h => u.1 ⟨h.1, hHK h.2⟩,
    u.2.1.comp_continuous (continuous_subtype_val.subtype_mk _),
    fun g h => u.2.2 ⟨g.1, hHK g.2⟩ ⟨h.1, hHK h.2⟩⟩

def invariants (H : Subgroup Gal(L/F)) : Set X.M := {m | ∀ g ∈ H, g • m = m}

section Arithmetic

variable [NumberField F]

def finiteSelmer (C : ∀ v : Place F, Set (X.H1 (decomposition L v))) : Set (X.H1 ⊤) :=
  {c | ∀ u : X.cocycles ⊤, (QuotientAddGroup.mk u : X.H1 ⊤) = c → ∀ v,
    (QuotientAddGroup.mk (X.restrictCocycle le_top u) : X.H1 (decomposition L v)) ∈ C v}

def unramifiedClasses (q : PrimeIdeal F) : Set (X.H1 (decomposition L (.inl q))) :=
  {c | ∀ u : X.cocycles (decomposition L (.inl q)), (QuotientAddGroup.mk u : X.H1 _) = c →
    ∃ m : X.M, ∀ g : decomposition L (.inl q), g.1 ∈ (primeAbove L q).inertia Gal(L/F) →
      u.1 g = g.1 • m - m}

def orthogonalClasses (p : ℕ) [Fact p.Prime] (n : ℕ) (Y : FiniteGaloisModule F L)
    (e : X.M →+ Y.M →+ ZMod (p ^ n)) (v : Place F) (C : Set (X.H1 (decomposition L v))) :
    Set (Y.H1 (decomposition L v)) :=
  {c | ∀ (u : X.cocycles (decomposition L v)) (w : Y.cocycles (decomposition L v)),
    (QuotientAddGroup.mk u : X.H1 _) ∈ C → (QuotientAddGroup.mk w : Y.H1 _) = c →
    ∃ b : decomposition L v → ZMod (p ^ n), IsLocallyConstant b ∧ ∀ g h,
      e (u.1 g) ((g : Gal(L/F)) • w.1 h) =
        b g + PadicInt.toZModPow n (cyclotomicP p L g.1) * b h - b (g * h)}

end Arithmetic

end FiniteGaloisModule

section Realization

variable (p : ℕ) [Fact p.Prime] (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]
  [IsAlgClosure F L]

structure CyclicRealization where
  dimension : ℕ
  rep : Representation ℚ_[p] Gal(L/F) (SpaceP p (2 * dimension))
  lattice : AddSubgroup (SpaceP p (2 * dimension))
  badPrimes : Finset (PrimeIdeal F)
  Endomorphisms : Type
  [ring : Ring Endomorphisms]
  [algebra : Algebra ℚ Endomorphisms]
  endAction : Endomorphisms →+* Module.End ℚ_[p] (SpaceP p (2 * dimension))
  rosati : Endomorphisms → Endomorphisms
  weil : LinearMap.BilinForm ℚ_[p] (SpaceP p (2 * dimension))
  Geo : Type
  [addCommGroup : AddCommGroup Geo]
  [action : DistribMulAction Gal(L/F) Geo]
  corank : IntermediateField F L → ℕ
  twistKummer : LocalConditionsP p L (tensorD p rep) (zetaOp p (2 * dimension))
  kummerLevel : ℕ → ∀ v : Place F, (decomposition L v →* Multiplicative (ZMod p)) →
    Set (decomposition L v → SpaceP p (2 * dimension * (p - 1)))
  dualKummerLevel : ℕ → ∀ v : Place F, (decomposition L v →* Multiplicative (ZMod p)) →
    Set (decomposition L v → SpaceP p (2 * dimension * (p - 1)))
  lie : Endomorphisms →+* Module.End F (Fin dimension → F)

attribute [instance] CyclicRealization.ring CyclicRealization.algebra
  CyclicRealization.addCommGroup CyclicRealization.action

structure CurveRealization where
  jacobian : CyclicRealization p F L
  Pts : Type
  [ptsAction : MulAction Gal(L/F) Pts]
  Pic₁ : Type
  Picₚ : Type
  [torsor₁ : AddTorsor jacobian.Geo Pic₁]
  [torsorₚ : AddTorsor jacobian.Geo Picₚ]
  [action₁ : MulAction Gal(L/F) Pic₁]
  [actionₚ : MulAction Gal(L/F) Picₚ]
  abel : Pts → Pic₁
  sum : (Fin p → Pic₁) → Picₚ

attribute [instance] CurveRealization.ptsAction CurveRealization.torsor₁
  CurveRealization.torsorₚ CurveRealization.action₁ CurveRealization.actionₚ

abbrev CyclicRealizationClass :=
  ∀ (p : ℕ) [Fact p.Prime] (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L], Set (CyclicRealization p F L)

abbrev CurveRealizationClass :=
  ∀ (p : ℕ) [Fact p.Prime] (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L], Set (CurveRealization p F L)

variable {p F L}

def CyclicRealization.pointsOver (A : CyclicRealization p F L) (K : IntermediateField F L) :
    AddSubgroup A.Geo where
  carrier := {x | ∀ g ∈ K.fixingSubgroup, g • x = x}
  zero_mem' := fun g _ => smul_zero g
  add_mem' := by
    intro x y hx hy g hg
    rw [smul_add, hx g hg, hy g hg]
  neg_mem' := by
    intro x hx g hg
    rw [smul_neg, hx g hg]

def CyclicRealization.rankOver (A : CyclicRealization p F L) (K : IntermediateField F L) : ℕ :=
  Module.finrank ℚ (ℚ ⊗[ℤ] A.pointsOver K)

def CyclicRealization.selmerTwist (A : CyclicRealization p F L) (χ : PChar p F L) :=
  selmerP p L (tensorD p A.rep) (zetaOp p (2 * A.dimension)) A.badPrimes A.twistKummer χ

def CyclicRealization.SelfDualConstituents (A : CyclicRealization p F L) : Prop :=
  ∀ U : Submodule ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1))), U ≠ ⊥ →
    (∀ g, ∀ x ∈ U, tensorD p A.rep g x ∈ U) → (∀ x ∈ U, zetaOp p _ x ∈ U) →
    (∀ W : Submodule ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1))), W ≤ U →
      (∀ g, ∀ x ∈ W, tensorD p A.rep g x ∈ W) → (∀ x ∈ W, zetaOp p _ x ∈ W) →
      W = ⊥ ∨ W = U) →
    ∃ f : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1))),
      (∀ g, f * tensorD p A.rep g = tensorD p A.rep g * f) ∧ f * zetaOp p _ = zetaOp p _ * f ∧
      ∃ x ∈ U, ∃ y ∈ U, weilD p A.weil x (f y) ≠ 0

def CyclicRealization.latticeO (A : CyclicRealization p F L) :
    Set (SpaceP p (2 * A.dimension * (p - 1))) :=
  {x | ∀ j, tensorColumns p _ x j ∈ A.lattice}

def CyclicRealization.dualLatticeO (A : CyclicRealization p F L) :
    Set (SpaceP p (2 * A.dimension * (p - 1))) :=
  {x | ∀ y ∈ A.latticeO, ‖weilD p A.weil y x‖ ≤ 1}

def CyclicRealization.twistAt (A : CyclicRealization p F L) (v : Place F)
    (ψ : decomposition L v →* Multiplicative (ZMod p)) :=
  localTwistP p L (tensorD p A.rep) (zetaOp p (2 * A.dimension)) v ψ

def CyclicRealization.IsLevelCocycle (A : CyclicRealization p F L) (v : Place F)
    (ψ : decomposition L v →* Multiplicative (ZMod p))
    (T : Set (SpaceP p (2 * A.dimension * (p - 1)))) (n : ℕ)
    (u : decomposition L v → SpaceP p (2 * A.dimension * (p - 1))) : Prop :=
  IsLocallyConstant u ∧ (∀ d, u d ∈ T) ∧
    ∀ g h, ∃ t ∈ T, u (g * h) - u g - A.twistAt v ψ g (u h) = (p : ℚ_[p]) ^ n • t

def CyclicRealization.CupVanishesMod (A : CyclicRealization p F L) (v : Place F)
    (ψ : decomposition L v →* Multiplicative (ZMod p)) (n : ℕ)
    (u w : decomposition L v → SpaceP p (2 * A.dimension * (p - 1))) : Prop :=
  ∃ b : decomposition L v → ZMod (p ^ n), IsLocallyConstant b ∧ ∀ g h,
    reductionP p n (weilD p A.weil (u g) (A.twistAt v ψ g (w h))) =
      b g + PadicInt.toZModPow n (cyclotomicP p L g.1) * b h - b (g * h)

variable (p F) in
def supportBound (X : ℝ) : ℝ :=
  (X / absoluteDiscriminant F ^ p) ^ (1 / ((p : ℝ) - 1))

def CyclicRealization.supportOfField (A : CyclicRealization p F L) (B : IntermediateField F L) :
    Set (PrimeIdeal F) :=
  supportSet p L A.badPrimes
    (@Classical.epsilon (PChar p F L) ⟨⟨1, IsLocallyConstant.const 1⟩⟩
      fun χ => fieldOf p L χ = B)

end Realization

section External

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
  [IsAlgClosure F L]

def ContinuityP (A : CyclicRealization p F L) : Prop :=
  Continuous fun x : Gal(L/F) × SpaceP p (2 * A.dimension) => A.rep x.1 x.2

def EquivarianceP (A : CyclicRealization p F L) : Prop :=
  ∀ u g, A.endAction u * A.rep g = A.rep g * A.endAction u

def FaltingsP (A : CyclicRealization p F L) : Prop :=
  SemisimpleP p A.rep 1 ∧
  (∀ f : Module.End ℚ_[p] (SpaceP p (2 * A.dimension)), (∀ g, f * A.rep g = A.rep g * f) →
    f ∈ Submodule.span ℚ_[p] (Set.range A.endAction)) ∧
  ∀ (k : ℕ) (u : Fin k → A.Endomorphisms), LinearIndependent ℚ u →
    LinearIndependent ℚ_[p] fun i => A.endAction (u i)

def MordellWeilP (A : CyclicRealization p F L) : Prop :=
  ∀ K : IntermediateField F L, FiniteDimensional F K → AddGroup.FG (A.pointsOver K)

def PolarisationP (A : CyclicRealization p F L) : Prop :=
  (∀ x, A.weil x x = 0) ∧ (∀ x, (∀ y, A.weil x y = 0) → x = 0) ∧
  IsCyclotomicP p L A.rep A.weil ∧ (∀ x ∈ A.lattice, ∀ y ∈ A.lattice, ‖A.weil x y‖ ≤ 1) ∧
  ∀ u x y, A.weil (A.endAction u x) y = A.weil x (A.endAction (A.rosati u) y)

def NeronOggShafarevichP (A : CyclicRealization p F L) : Prop :=
  (∀ q : PrimeIdeal F, (p : 𝓞 F) ∈ q.asIdeal → q ∈ A.badPrimes) ∧
    UnramifiedOutsideP p L A.rep A.badPrimes

def WeilBoundP (A : CyclicRealization p F L) : Prop :=
  ∀ q : PrimeIdeal F, q ∉ A.badPrimes → ∀ P : Ideal (𝓞 L), P.IsPrime → P.LiesOver q.asIdeal →
    ∀ φ : Gal(L/F), IsFrobenius L q P φ → ∃ f : Polynomial ℤ,
      LinearMap.charpoly (A.rep φ) = f.map (Int.castRingHom ℚ_[p]) ∧
      ∀ z ∈ (f.map (Int.castRingHom ℂ)).roots, ‖z‖ = Real.sqrt (Ideal.absNorm q.asIdeal)

def TorsionP (A : CyclicRealization p F L) : Prop :=
  IsStableLatticeP p A.rep 1 (A.lattice : Set (SpaceP p (2 * A.dimension)))

def GeoDiscreteP (A : CyclicRealization p F L) : Prop :=
  ∀ x : A.Geo, IsOpen (MulAction.stabilizer Gal(L/F) x : Set Gal(L/F))

def TorsionFiniteP (A : CyclicRealization p F L) : Prop :=
  ∀ N : ℕ, 0 < N → {x : A.Geo | N • x = 0}.Finite

def TorsionBoundedDegreeP (A : CyclicRealization p F L) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∀ K : IntermediateField F L, FiniteDimensional F K →
    Module.finrank F K ≤ p → ∀ x ∈ A.pointsOver K, IsOfFinAddOrder x → N • x = 0

def TwistKummerEndP (A : CyclicRealization p F L) : Prop :=
  ∀ (f : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1)))),
    ((∃ u, f = tensorMap p (A.endAction u)) ∨ f = zetaOp p (2 * A.dimension)) →
    ∀ (v : Place F) (ψ : decomposition L v →* Multiplicative (ZMod p))
      (z w : cocyclesP p (localTwistP p L (tensorD p A.rep) (zetaOp p (2 * A.dimension)) v ψ)),
      (∀ d, w.1 d = f (z.1 d)) → Submodule.Quotient.mk z ∈ A.twistKummer v ψ →
        Submodule.Quotient.mk w ∈ A.twistKummer v ψ

def TateDualityP (A : CyclicRealization p F L) : Prop :=
  ∀ (v : Place F) (ψ : decomposition L v →* Multiplicative (ZMod p)), IsLocallyConstant ψ →
    ∀ n : ℕ, 0 < n →
    (∀ u ∈ A.kummerLevel n v ψ, A.IsLevelCocycle v ψ A.latticeO n u) ∧
    (∀ w ∈ A.dualKummerLevel n v ψ, A.IsLevelCocycle v ψ A.dualLatticeO n w) ∧
    (∀ u, A.IsLevelCocycle v ψ A.latticeO n u →
      (u ∈ A.kummerLevel n v ψ ↔ ∀ w ∈ A.dualKummerLevel n v ψ, A.CupVanishesMod v ψ n u w)) ∧
    ∀ w, A.IsLevelCocycle v ψ A.dualLatticeO n w →
      (w ∈ A.dualKummerLevel n v ψ ↔ ∀ u ∈ A.kummerLevel n v ψ, A.CupVanishesMod v ψ n u w)

def KummerLevelsP (A : CyclicRealization p F L) : Prop :=
  ∃ N : ℕ, ∀ (v : Place F) (ψ : decomposition L v →* Multiplicative (ZMod p)),
    IsLocallyConstant ψ → ∀ n : ℕ, 0 < n →
    (∀ z : cocyclesP p (A.twistAt v ψ), Submodule.Quotient.mk z ∈ A.twistKummer v ψ →
      (∀ d, z.1 d ∈ A.latticeO) → ∃ u ∈ A.kummerLevel n v ψ, ∀ d, ∃ t ∈ A.latticeO,
        (p : ℚ_[p]) ^ N • z.1 d - u d = (p : ℚ_[p]) ^ n • t) ∧
    (∀ z : cocyclesP p (A.twistAt v ψ), Submodule.Quotient.mk z ∈ A.twistKummer v ψ →
      (∀ d, z.1 d ∈ A.dualLatticeO) → ∃ w ∈ A.dualKummerLevel n v ψ, ∀ d,
        ∃ t ∈ A.dualLatticeO, (p : ℚ_[p]) ^ N • z.1 d - w d = (p : ℚ_[p]) ^ n • t) ∧
    (∀ u ∈ A.kummerLevel n v ψ, ∃ z : cocyclesP p (A.twistAt v ψ),
      Submodule.Quotient.mk z ∈ A.twistKummer v ψ ∧ (∀ d, z.1 d ∈ A.latticeO) ∧
        ∃ m ∈ A.latticeO, ∀ d, ∃ t ∈ A.latticeO,
          u d - z.1 d - (A.twistAt v ψ d m - m) = (p : ℚ_[p]) ^ n • t) ∧
    ∀ w ∈ A.dualKummerLevel n v ψ, ∃ z : cocyclesP p (A.twistAt v ψ),
      Submodule.Quotient.mk z ∈ A.twistKummer v ψ ∧ (∀ d, z.1 d ∈ A.dualLatticeO) ∧
        ∃ m ∈ A.dualLatticeO, ∀ d, ∃ t ∈ A.dualLatticeO,
          w d - z.1 d - (A.twistAt v ψ d m - m) = (p : ℚ_[p]) ^ n • t

def RankShapiroP (A : CyclicRealization p F L) : Prop :=
  ∀ χ : PChar p F L, χ.1 ≠ 1 →
    A.rankOver (fieldOf p L χ) ≤ A.rankOver ⊥ + Module.finrank ℚ_[p] (A.selmerTwist χ)

def SelmerShapiroP (A : CyclicRealization p F L) : Prop :=
  ∀ χ : PChar p F L, χ.1 ≠ 1 →
    A.corank (fieldOf p L χ) = A.corank ⊥ + Module.finrank ℚ_[p] (A.selmerTwist χ)

def AbelJacobiP (X : CurveRealization p F L) : Prop :=
  Function.Injective X.abel ∧ (∀ (g : Gal(L/F)) x, X.abel (g • x) = g • X.abel x) ∧
  (∀ (g : Gal(L/F)) (a : X.jacobian.Geo) (y : X.Pic₁), g • (a +ᵥ y) = (g • a) +ᵥ g • y) ∧
  (∀ (g : Gal(L/F)) (a : X.jacobian.Geo) (y : X.Picₚ), g • (a +ᵥ y) = (g • a) +ᵥ g • y) ∧
  (∀ (g : Gal(L/F)) y, X.sum (fun i => g • y i) = g • X.sum y) ∧
  (∀ (σ : Equiv.Perm (Fin p)) y, X.sum (y ∘ σ) = X.sum y) ∧
  (∀ (a : Fin p → X.jacobian.Geo) y, X.sum (fun i => a i +ᵥ y i) = (∑ i, a i) +ᵥ X.sum y) ∧
  ∀ x : X.Pts, IsOpen (MulAction.stabilizer Gal(L/F) x : Set Gal(L/F))

end External

def CyclicFieldsLowerBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L], ∃ c : ℝ, 0 < c ∧ ∀ᶠ X in atTop,
      c * X ^ (1 / ((p : ℝ) - 1)) * Real.log X ^ (kappa p F L - 1) ≤
        ((cyclicFields p F L X).ncard : ℝ)

open FiniteGaloisModule in
def GreenbergWilesFormula : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (n : ℕ) (X Y : FiniteGaloisModule F L) (e : X.M →+ Y.M →+ ZMod (p ^ n))
    (S : Finset (PrimeIdeal F)) (C : ∀ v : Place F, AddSubgroup (X.H1 (decomposition L v))),
    (∀ (g : Gal(L/F)) x y, e (g • x) (g • y) = PadicInt.toZModPow n (cyclotomicP p L g) * e x y) →
    (∀ x, (∀ y, e x y = 0) → x = 0) → (∀ y, (∀ x, e x y = 0) → y = 0) →
    (∀ q : PrimeIdeal F, (p : 𝓞 F) ∈ q.asIdeal → q ∈ S) →
    (∀ q, q ∉ S → ∀ g ∈ (primeAbove L q).inertia Gal(L/F), ∀ x : X.M, g • x = x) →
    (∀ q, q ∉ S → (C (.inl q) : Set (X.H1 _)) = X.unramifiedClasses q) →
    (X.finiteSelmer fun v => C v).Finite ∧
    (Y.finiteSelmer fun v => X.orthogonalClasses p n Y e v (C v)).Finite ∧
    Nat.card (X.finiteSelmer fun v => C v) * Nat.card (Y.invariants ⊤) *
        (∏ q ∈ S, Nat.card (X.invariants (decomposition L (.inl q)))) *
        ∏ v : InfinitePlace F, Nat.card (X.invariants (decomposition L (.inr v))) =
      Nat.card (Y.finiteSelmer fun v => X.orthogonalClasses p n Y e v (C v)) *
        Nat.card (X.invariants ⊤) * (∏ q ∈ S, Nat.card (C (.inl q))) *
        ∏ v : InfinitePlace F, Nat.card (C (.inr v))

end B0199.Cyclic
