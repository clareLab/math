module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Topology.LocallyConstant.Algebra
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.QuadraticAlgebra.BaseChange
public import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.Topology.Instances.Nat

@[expose] public section

namespace B0198.Cohomology

variable {K L : Type} [Field K] [Field L] [Algebra K L]

def coboundary (b : Gal(L/K) → Lˣ) (g h : Gal(L/K)) : Lˣ :=
  b g * (g • b h) / b (g * h)

namespace Statements

def HilbertNinety : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [Normal K L]
    (f : Gal(L/K) → Lˣ), IsLocallyConstant f →
    (∀ g h, f (g * h) = f g * (g • f h)) → ∃ u : Lˣ, ∀ g, f g = u / (g • u)

def KummerInjection : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [IsAlgClosure K L]
    (n : ℕ), 0 < n → ∀ (c : Gal(L/K) → Gal(L/K) → Lˣ),
    (∀ g h, c g h ^ n = 1) →
    (∃ b, IsLocallyConstant b ∧ coboundary b = c) →
    ∃ b, IsLocallyConstant b ∧ (∀ g, b g ^ n = 1) ∧ coboundary b = c

end Statements

end B0198.Cohomology

namespace B0198.Cohomology

variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
  [DistribMulAction G M]

def IsTwoCocycle (c : G → G → M) : Prop :=
  IsLocallyConstant (Function.uncurry c) ∧
  ∀ g h k, c g h + c (g * h) k = g • c h k + c g (h * k)

def IsBoundary (c : G → G → M) : Prop :=
  ∃ b : G → M, IsLocallyConstant b ∧ ∀ g h, b g + g • b h - b (g * h) = c g h

def SplitsOver (H : Subgroup G) (c : G → G → M) : Prop :=
  ∃ b : H → M, IsLocallyConstant b ∧
    ∀ g h : H, b g + (g : G) • b h - b (g * h) = c g h

namespace Statements

def Transfer : Prop :=
  ∀ (G M : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [DistribMulAction G M] (H : Subgroup G) [H.FiniteIndex],
    IsOpen (H : Set G) → ∀ c : G → G → M, IsTwoCocycle c → SplitsOver H c →
    IsBoundary (H.index • c)

def CoprimeDescent : Prop :=
  ∀ (G M : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [DistribMulAction G M] (H : Subgroup G) [H.FiniteIndex],
    IsOpen (H : Set G) → ∀ c : G → G → M, IsTwoCocycle c → SplitsOver H c →
    ∀ n : ℕ, Nat.Coprime H.index n → IsBoundary (n • c) → IsBoundary c

end Statements

end B0198.Cohomology

namespace B0198.Cohomology

abbrev Circle := AddCircle (1 : ℚ)

structure DiscreteModule where
  G : Type
  A : Type
  [group : Group G]
  [top : TopologicalSpace G]
  [topGroup : IsTopologicalGroup G]
  [add : AddCommGroup A]
  [act : DistribMulAction G A]
  orbit : ∀ a : A, IsLocallyConstant (fun g : G => g • a)

attribute [instance] DiscreteModule.group DiscreteModule.top DiscreteModule.topGroup
  DiscreteModule.add DiscreteModule.act

namespace DiscreteModule

variable (X : DiscreteModule)

abbrev One := X.G → X.A
abbrev Two := X.G → X.G → X.A
abbrev Three := X.G → X.G → X.G → X.A

def d₁ (x : X.One) (g h : X.G) := x g + g • x h - x (g * h)

def d₂ (x : X.Two) (g h k : X.G) :=
  g • x h k - x (g * h) k + x g (h * k) - x g h

def d₃ (x : X.Three) (g h k l : X.G) :=
  g • x h k l - x (g * h) k l + x g (h * k) l - x g h (k * l) + x g h k

def Continuous₂ (x : X.Two) := IsLocallyConstant (Function.uncurry x)

def Continuous₃ (x : X.Three) :=
  IsLocallyConstant (fun p : X.G × X.G × X.G => x p.1 p.2.1 p.2.2)

end DiscreteModule

structure Localization (X Y : DiscreteModule) where
  res : Y.G →* X.G
  continuous : Continuous res
  incl : X.A →+ Y.A
  equivariant : ∀ g a, incl (res g • a) = g • incl a

variable {V : Type} {X : DiscreteModule} {Y : V → DiscreteModule}
  (r : ∀ v, Localization X (Y v))

abbrev RelativeCochain (X : DiscreteModule) (Y : V → DiscreteModule) :=
  X.Three × (∀ v, (Y v).Two)

def relativeCycles : AddSubgroup (RelativeCochain X Y) where
  carrier := {z | X.Continuous₃ z.1 ∧ X.d₃ z.1 = 0 ∧
    ∀ v, (Y v).Continuous₂ (z.2 v) ∧ ∀ g h k,
    (Y v).d₂ (z.2 v) g h k =
      (r v).incl (z.1 ((r v).res g) ((r v).res h) ((r v).res k))}
  zero_mem' := by
    refine ⟨IsLocallyConstant.zero, ?_, fun v => ⟨IsLocallyConstant.zero, ?_⟩⟩
    · funext g h k l
      simp [DiscreteModule.d₃]
    · intros
      simp [DiscreteModule.d₂]
  add_mem' := by
    rintro a b ⟨ha, da, la⟩ ⟨hb, db, lb⟩
    refine ⟨ha.add hb, ?_, fun v => ⟨(la v).1.add (lb v).1, ?_⟩⟩
    · funext g h k l
      have e := congrFun (congrFun (congrFun (congrFun da g) h) k) l
      have f := congrFun (congrFun (congrFun (congrFun db g) h) k) l
      simp [DiscreteModule.d₃, smul_add] at e f ⊢
      grind
    · intro g h k
      have e := (la v).2 g h k
      have f := (lb v).2 g h k
      simp [DiscreteModule.d₂, smul_add] at e f ⊢
      grind
  neg_mem' := by
    rintro a ⟨ha, da, la⟩
    refine ⟨ha.neg, ?_, fun v => ⟨(la v).1.neg, ?_⟩⟩
    · funext g h k l
      have e := congrFun (congrFun (congrFun (congrFun da g) h) k) l
      simp [DiscreteModule.d₃] at e ⊢
      grind
    · intro g h k
      have e := (la v).2 g h k
      simp [DiscreteModule.d₂] at e ⊢
      grind

def relativeBoundaries : AddSubgroup (relativeCycles r) where
  carrier := {z | ∃ H : X.Two, X.Continuous₂ H ∧ X.d₂ H = z.val.1 ∧
    ∀ v, ∃ l : (Y v).One, IsLocallyConstant l ∧
    ∀ g h, (r v).incl (H ((r v).res g) ((r v).res h)) + (Y v).d₁ l g h = z.val.2 v g h}
  zero_mem' := by
    refine ⟨0, IsLocallyConstant.zero, ?_, fun v => ⟨0, IsLocallyConstant.zero, ?_⟩⟩
    · funext g h k
      simp [DiscreteModule.d₂]
    · intros
      simp [DiscreteModule.d₁]
  add_mem' := by
    rintro a b ⟨H, hH, dH, lH⟩ ⟨K, hK, dK, lK⟩
    refine ⟨H + K, hH.add hK, ?_, fun v => ?_⟩
    · change _ = a.val.1 + b.val.1
      rw [← dH, ← dK]
      funext g h k
      simp [DiscreteModule.d₂, smul_add]
      grind
    · obtain ⟨l, hl, el⟩ := lH v
      obtain ⟨m, hm, em⟩ := lK v
      refine ⟨l + m, hl.add hm, fun g h => ?_⟩
      change _ = a.val.2 v g h + b.val.2 v g h
      rw [← el, ← em]
      simp [DiscreteModule.d₁, smul_add]
      grind
  neg_mem' := by
    rintro a ⟨H, hH, dH, lH⟩
    refine ⟨-H, hH.neg, ?_, fun v => ?_⟩
    · change _ = -a.val.1
      rw [← dH]
      funext g h k
      simp [DiscreteModule.d₂]
      grind
    · obtain ⟨l, hl, el⟩ := lH v
      refine ⟨-l, hl.neg, fun g h => ?_⟩
      change _ = -a.val.2 v g h
      rw [← el]
      simp [DiscreteModule.d₁]
      grind

abbrev RelativeGroup := (relativeCycles r) ⧸ relativeBoundaries r

namespace Statements

def RelativeExtension : Prop :=
  ∀ (V : Type) (X : DiscreteModule) (Y : V → DiscreteModule)
    (r : ∀ v, Localization X (Y v)) (S : AddSubgroup (relativeCycles r)) (f : S →+ Circle),
    (∃ F : RelativeGroup r →+ Circle, ∀ z : S, F (QuotientAddGroup.mk z.val) = f z) ↔
      ∀ z : S, z.val ∈ relativeBoundaries r → f z = 0

end Statements

end B0198.Cohomology

namespace B0198.Cohomology

structure Pairing (X : DiscreteModule) where
  D : Type
  [add : AddCommGroup D]
  [act : DistribMulAction X.G D]
  orbit : ∀ a : D, IsLocallyConstant (fun g : X.G => g • a)
  form : D →+ D →+ X.A
  equivariant : ∀ g : X.G, ∀ a b, form (g • a) (g • b) = g • form a b

attribute [instance] Pairing.add Pairing.act

variable {V : Type} {X : DiscreteModule} {Y : V → DiscreteModule}

namespace Pairing

variable (P : Pairing X)

def differential (u : X.G → P.D) (g h : X.G) := u g + g • u h - u (g * h)

def cup (u w : X.G → P.D) (g h : X.G) :=
  P.form (u g) (g • w h)

def localCup {Z : DiscreteModule} (r : Localization X Z) (u w : Z.G → P.D) (g h : Z.G) :=
  r.incl (P.form (u g) (r.res g • w h))

def localCocycle {Z : DiscreteModule} (r : Localization X Z) (u : Z.G → P.D) :=
  IsLocallyConstant u ∧ ∀ g h, u (g * h) = u g + r.res g • u h

def IsExactLevel (j : ℕ) :=
  ∀ x : P.D, (2 ^ j : ℕ) • x = 0 ↔ ∃ y : P.D, x = (8 : ℕ) • y

end Pairing

structure LocalConditions (r : ∀ v, Localization X (Y v)) (P : Pairing X) where
  allowed : ∀ v, AddSubgroup ((Y v).G → P.D)
  cocycle : ∀ v u, u ∈ allowed v → P.localCocycle (r v) u
  isotropic : ∀ v u w, u ∈ allowed v → w ∈ allowed v → IsBoundary (P.localCup (r v) u w)

variable {r : ∀ v, Localization X (Y v)} {P : Pairing X}

structure Lift (C : LocalConditions r P) (j : ℕ) (c : X.G → P.D) where
  u : X.G → P.D
  continuous : IsLocallyConstant u
  reduction : ∀ g, (2 ^ j : ℕ) • u g = c g
  crossed : ∀ g h, (8 : ℕ) • P.differential u g h = 0
  y : ∀ v, (Y v).G → P.D
  admissible : ∀ v, y v ∈ C.allowed v
  matchAt : ∀ v g, (8 : ℕ) • (u ((r v).res g) - y v g) = 0

variable {C : LocalConditions r P} {j : ℕ} {c : X.G → P.D}

def Lift.pair (a : Lift C j c) : RelativeCochain X Y :=
  (fun g h k => P.form (P.differential a.u g h) ((g * h) • a.u k),
   fun v g h => (r v).incl (P.form (a.u ((r v).res g) - a.y v g)
    ((r v).res g • a.u ((r v).res h))))

def FullLift (C : LocalConditions r P) (j : ℕ) (c : X.G → P.D) : Prop :=
  ∃ a : Lift C j c, P.differential a.u = 0 ∧ ∀ v g, a.u ((r v).res g) = a.y v g

noncomputable def phase (F : RelativeGroup r →+ Circle)
    (C : LocalConditions r P) (j : ℕ) (c : X.G → P.D) : Circle := by
  classical
  exact if h : ∃ z : relativeCycles r, ∃ a : Lift C j c, z.val = a.pair then
    F (QuotientAddGroup.mk h.choose) else 0

namespace Statements

def RelativePhase : Prop :=
  ∀ (V : Type) (X : DiscreteModule) (Y : V → DiscreteModule)
    (r : ∀ v, Localization X (Y v)) (P : Pairing X) (C : LocalConditions r P)
    (F : RelativeGroup r →+ Circle) (j : ℕ), 8 ≤ j → P.IsExactLevel j →
    ∀ (c : X.G → P.D) (a : Lift C j c),
      ∃ z : relativeCycles r, z.val = a.pair ∧
        (∀ b : Lift C j c, ∃ w : relativeCycles r,
          w.val = b.pair ∧ z - w ∈ relativeBoundaries r) ∧
        F (QuotientAddGroup.mk z) = phase F C j c ∧
        (8 : ℕ) • phase F C j c = 0 ∧ (FullLift C j c → phase F C j c = 0)

end Statements

end B0198.Cohomology

namespace B0198.Cohomology

noncomputable def unitsModule (K L : Type) [Field K] [Field L] [Algebra K L]
    [Normal K L] : DiscreteModule where
  G := Gal(L/K)
  A := Additive Lˣ
  act := {
    smul := fun g u => Additive.ofMul (g • u.toMul)
    one_smul := fun u => congrArg Additive.ofMul (one_smul Gal(L/K) u.toMul)
    mul_smul := fun g h u => congrArg Additive.ofMul (mul_smul g h u.toMul)
    smul_zero := fun g => congrArg Additive.ofMul (smul_one g : g • (1 : Lˣ) = 1)
    smul_add := fun g u v => congrArg Additive.ofMul (smul_mul' g u.toMul v.toMul) }
  orbit := by
    intro u
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    have hc : Continuous (fun h => g⁻¹ * h) := continuous_const.mul continuous_id
    have hm : g⁻¹ * g ∈ MulAction.stabilizer Gal(L/K) (u.toMul : L) := by
      rw [inv_mul_cancel]
      exact Subgroup.one_mem _
    filter_upwards [hc.continuousAt.preimage_mem_nhds
      ((stabilizer_isOpen_of_isIntegral (u.toMul : L)).mem_nhds hm)] with h hh
    have e : (g⁻¹ * h) • u.toMul = u.toMul := Units.ext (MulAction.mem_stabilizer_iff.mp hh)
    rw [mul_smul] at e
    exact congrArg Additive.ofMul (inv_smul_eq_iff.mp e)

namespace DiscreteModule

variable (X : DiscreteModule)

def Invariants (H : Subgroup X.G) (x : X.A) := ∀ g ∈ H, g • x = x

noncomputable def factorSet (H : Subgroup X.G) (x : X.A) (g h : X.G) : X.A := by
  classical
  exact if g ∈ H ∨ h ∈ H then 0 else x

end DiscreteModule

namespace Statements

def QuadraticKernel : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [Normal K L],
    let X := unitsModule K L
    ∀ H : Subgroup X.G, IsOpen (H : Set X.G) → H.index = 2 →
    ∀ c : X.Two, IsTwoCocycle c → SplitsOver H c →
      ∃ x : X.A, X.Invariants ⊤ x ∧ IsBoundary (c - X.factorSet H x)

def QuadraticNorm : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [Normal K L],
    let X := unitsModule K L
    ∀ H : Subgroup X.G, IsOpen (H : Set X.G) → H.index = 2 →
    ∀ τ : X.G, τ ∉ H → ∀ x : X.A, X.Invariants ⊤ x →
      IsTwoCocycle (X.factorSet H x) ∧
        (IsBoundary (X.factorSet H x) ↔ ∃ y : X.A, X.Invariants H y ∧ x = y + τ • y)

end Statements

end B0198.Cohomology

namespace B0198.Cohomology

variable {V : Type} {X : DiscreteModule} {Y : V → DiscreteModule}
  {r : ∀ v, Localization X (Y v)}

def localSupport (z : relativeCycles r) : Set V :=
  {v | ¬ IsBoundary (z.val.2 v)}

def Supported (S : Set V) (z : relativeCycles r) : Prop :=
  z.val.1 = 0 ∧ (localSupport z).Finite ∧ localSupport z ⊆ S ∧
  ∀ v, IsBoundary (z.val.2 v + z.val.2 v)

noncomputable def halfCount (z : relativeCycles r) : Circle := by
  classical
  exact ∑ᶠ v, if v ∈ localSupport z then ((1 / 2 : ℚ) : Circle) else 0

def UniqueTwoTorsion (Y : DiscreteModule) : Prop :=
  ∀ a b : Y.Two, Y.Continuous₂ a → Y.Continuous₂ b → Y.d₂ a = 0 → Y.d₂ b = 0 →
    IsBoundary (a + a) → IsBoundary (b + b) →
    ¬ IsBoundary a → ¬ IsBoundary b → IsBoundary (a + b)

namespace Statements

def OddSupport : Prop :=
  ∀ (V : Type) (X : DiscreteModule) (Y : V → DiscreteModule)
    (r : ∀ v, Localization X (Y v)) (S : Set V), (∀ v ∈ S, UniqueTwoTorsion (Y v)) →
    (∃ F : RelativeGroup r →+ Circle, ∀ z : relativeCycles r,
      Supported S z → F (QuotientAddGroup.mk z) = halfCount z) ↔
    ∀ z : relativeCycles r, Supported S z → z ∈ relativeBoundaries r →
      Even (localSupport z).ncard

end Statements

end B0198.Cohomology

namespace B0198.Cohomology.Statements

def HalfCountExtension : Prop :=
  ∀ (V : Type) (X : DiscreteModule) (Y : V → DiscreteModule)
    (r : ∀ v, Localization X (Y v)) (S : Set V), (∀ v ∈ S, UniqueTwoTorsion (Y v)) →
    ((∃ F : RelativeGroup r →+ Circle, ∀ z : relativeCycles r,
      Supported S z → F (QuotientAddGroup.mk z) = halfCount z) ↔
    ∀ z : relativeCycles r, Supported S z → z ∈ relativeBoundaries r →
      Even (localSupport z).ncard)

end B0198.Cohomology.Statements

namespace B0198.Cohomology

section

variable (G A : Type) [Group G] [TopologicalSpace G] [AddCommGroup A]
  [TopologicalSpace A] [IsTopologicalAddGroup A] [DistribMulAction G A]

def continuousCocycles : AddSubgroup (G → A) where
  carrier := {u | Continuous u ∧ ∀ g h, u (g * h) = u g + g • u h}
  zero_mem' := ⟨continuous_const, by simp⟩
  add_mem' := by
    rintro u v ⟨hu, eu⟩ ⟨hv, ev⟩
    refine ⟨hu.add hv, fun g h => ?_⟩
    simp only [Pi.add_apply, eu, ev, smul_add]
    exact add_add_add_comm _ _ _ _
  neg_mem' := by
    rintro u ⟨hu, eu⟩
    refine ⟨hu.neg, fun g h => ?_⟩
    simp [eu, smul_neg, add_comm]

def principalCocycles : AddSubgroup (continuousCocycles G A) where
  carrier := {u | ∃ a : A, ∀ g, u.val g = g • a - a}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro u v ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, fun g => ?_⟩
    change u.val g + v.val g = _
    rw [ha, hb, smul_add]
    grind
  neg_mem' := by
    rintro u ⟨a, ha⟩
    refine ⟨-a, fun g => ?_⟩
    change -u.val g = _
    rw [ha, smul_neg]
    grind

abbrev ContinuousH1 := (continuousCocycles G A) ⧸ principalCocycles G A

variable {G A} {L D : Type} [AddCommGroup L] [AddCommGroup D]

def integralRepresentatives (i : L →+ A) (C : AddSubgroup (ContinuousH1 G A)) :
    AddSubgroup (G → L) where
  carrier := {u | ∃ z : continuousCocycles G A,
    (∀ g, z.val g = i (u g)) ∧ QuotientAddGroup.mk z ∈ C}
  zero_mem' := ⟨0, by simp, C.zero_mem⟩
  add_mem' := by
    rintro u v ⟨z, hz, cz⟩ ⟨w, hw, cw⟩
    refine ⟨z + w, fun g => ?_, C.add_mem cz cw⟩
    change z.val g + w.val g = _
    rw [hz, hw, Pi.add_apply, map_add]
  neg_mem' := by
    rintro u ⟨z, hz, cz⟩
    refine ⟨-z, fun g => ?_, C.neg_mem cz⟩
    change -z.val g = _
    rw [hz, Pi.neg_apply, map_neg]

def localImage (B : AddSubgroup (G → L)) (p : L →+ D) : AddSubgroup (G → D) where
  carrier := {u | ∃ z ∈ B, ∀ g, p (z g) = u g}
  zero_mem' := ⟨0, B.zero_mem, by simp⟩
  add_mem' := by
    rintro u v ⟨z, hz, ez⟩ ⟨w, hw, ew⟩
    exact ⟨z + w, B.add_mem hz hw, by simp [ez, ew]⟩
  neg_mem' := by
    rintro u ⟨z, hz, ez⟩
    exact ⟨-z, B.neg_mem hz, by simp [ez]⟩

end

end B0198.Cohomology

namespace B0198.Cohomology.Statements

def SylowDescent : Prop :=
  ∀ (K L M : Type) [Field K] [Field L] [Algebra K L] [Normal K L]
    [AddCommGroup M] [DistribMulAction Gal(L/K) M]
    (c : Gal(L/K) → Gal(L/K) → M), IsTwoCocycle c →
    ∀ n : ℕ, IsBoundary ((2 ^ n : ℕ) • c) → ¬ IsBoundary c →
    ∃ J H : Subgroup Gal(L/K), IsOpen (J : Set Gal(L/K)) ∧ IsOpen (H : Set Gal(L/K)) ∧
      J ≤ H ∧ J.relIndex H = 2 ∧ SplitsOver J c ∧ ¬ SplitsOver H c

def FiniteAnnihilator : Prop :=
  ∀ (K L M : Type) [Field K] [Field L] [Algebra K L] [Normal K L]
    [AddCommGroup M] [DistribMulAction Gal(L/K) M]
    (c : Gal(L/K) → Gal(L/K) → M), IsTwoCocycle c →
    ∃ n : ℕ, 0 < n ∧ IsBoundary (n • c)

end B0198.Cohomology.Statements

namespace B0198.Cohomology

def DiscreteModule.restrict (X : DiscreteModule) (H : Subgroup X.G) : DiscreteModule where
  G := H
  A := X.A
  orbit := fun a => (X.orbit a).comp_continuous continuous_subtype_val

def DiscreteModule.restriction (X : DiscreteModule) (H : Subgroup X.G) (c : X.Two) :
    (X.restrict H).Two := fun g h => c g.val h.val

namespace Statements

def QuadraticObstruction : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [Normal K L],
    let X := unitsModule K L
    ∀ c : X.Two, IsTwoCocycle c → ∀ n : ℕ, IsBoundary ((2 ^ n : ℕ) • c) → ¬ IsBoundary c →
    ∃ J H : Subgroup X.G, IsOpen (J : Set X.G) ∧ IsOpen (H : Set X.G) ∧
      J ≤ H ∧ J.relIndex H = 2 ∧ ∃ x : X.A, X.Invariants H x ∧
      IsBoundary (X.restriction H c - (X.restrict H).factorSet (J.subgroupOf H) x) ∧
      ∀ τ ∈ H, τ ∉ J → ∀ y : X.A, X.Invariants J y → x ≠ y + τ • y

end Statements

end B0198.Cohomology

namespace B0198.Cohomology

variable {V : Type} {X Y : DiscreteModule}

def Localization.pull (r : Localization X Y) : X.Two →+ Y.Two where
  toFun c g h := r.incl (c (r.res g) (r.res h))
  map_zero' := by
    funext g h
    exact map_zero _
  map_add' c d := by
    funext g h
    exact map_add _ _ _

def ramificationSet {Z : V → DiscreteModule} (r : ∀ v, Localization X (Z v))
    (c : X.Two) : Set V := {v | ¬ IsBoundary ((r v).pull c)}

namespace Statements

def GlobalParity : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [Normal K L],
    let X := unitsModule K L
    ∀ (V : Type) (Z : V → DiscreteModule) (r : ∀ v, Localization X (Z v)) (S : Set V),
    (∀ v ∈ S, UniqueTwoTorsion (Z v)) →
    ((∃ F : RelativeGroup r →+ Circle, ∀ z : relativeCycles r,
      Supported S z → F (QuotientAddGroup.mk z) = halfCount z) ↔
    ∀ c : X.Two, IsTwoCocycle c → ∀ n : ℕ, IsBoundary ((2 ^ n : ℕ) • c) →
      (ramificationSet r c).Finite → ramificationSet r c ⊆ S →
      (∀ v, IsBoundary ((r v).pull c + (r v).pull c)) → Even (ramificationSet r c).ncard)

end Statements

end B0198.Cohomology

namespace B0198.Cohomology

section

variable {K L : Type} [Field K] [Field L] [Algebra K L]

def IsQuadraticGenerator (J H : Subgroup Gal(L/K)) (u : L) : Prop :=
  u ≠ 0 ∧ (∀ g ∈ J, g u = u) ∧ ∀ g ∈ H, g ∉ J → g u = -u

def NormForm (H : Subgroup Gal(L/K)) (a b : L) : Prop :=
  ∃ x y : L, x ∈ IntermediateField.fixedField H ∧ y ∈ IntermediateField.fixedField H ∧
    b = x ^ 2 - a * y ^ 2

end

namespace Statements

def QuadraticGenerator : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (J H : Subgroup Gal(L/K)), IsOpen (J : Set Gal(L/K)) → J ≤ H → J.relIndex H = 2 →
    ∃ u : L, IsQuadraticGenerator J H u

def BinaryNormForm : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [Algebra K L], (2 : L) ≠ 0 →
    ∀ J H : Subgroup Gal(L/K), J ≤ H → J.relIndex H = 2 →
    ∀ u : L, IsQuadraticGenerator J H u → ∀ τ ∈ H, τ ∉ J → ∀ b : L, b ≠ 0 →
    ((∃ z : L, z ∈ IntermediateField.fixedField J ∧ b = z * τ z) ↔ NormForm H (u ^ 2) b)

end Statements

end B0198.Cohomology

namespace B0198.Cohomology

def unitValue {K L : Type} [Field K] [Field L] [Algebra K L] [Normal K L]
    (x : (unitsModule K L).A) : L := x.toMul.val

namespace Statements

def NormDetection : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [IsGalois K L], (2 : L) ≠ 0 →
    let X := unitsModule K L
    ∀ c : X.Two, IsTwoCocycle c → ∀ n : ℕ, IsBoundary ((2 ^ n : ℕ) • c) → ¬ IsBoundary c →
    ∃ H : Subgroup X.G, IsOpen (H : Set X.G) ∧ ∃ a b : L, a ≠ 0 ∧ b ≠ 0 ∧
      a ∈ IntermediateField.fixedField H ∧ b ∈ IntermediateField.fixedField H ∧
      ¬ NormForm H a b ∧
      ∀ (k l : Type) [Field k] [Field l] [Algebra k l] [Normal k l], (2 : l) ≠ 0 →
        ∀ (r : Localization X (unitsModule k l)) (f : L →+* l),
        (∀ g, r.res g ∈ H) →
        (∀ x, unitValue (K := k) (L := l) (r.incl x) =
          f (unitValue (K := K) (L := L) x)) →
        IsBoundary (r.pull c) → NormForm (⊤ : Subgroup Gal(l/k)) (f a) (f b)

end Statements

end B0198.Cohomology

namespace B0198.Cohomology

noncomputable abbrev absoluteUnits (K : Type) [Field K] := unitsModule K (AlgebraicClosure K)

variable {K k : Type} [Field K] [Field k]

def ExtendsEmbedding (i : K →+* k) (f : AlgebraicClosure K →+* AlgebraicClosure k) : Prop :=
  ∀ x, f (algebraMap K (AlgebraicClosure K) x) = algebraMap k (AlgebraicClosure k) (i x)

def InducedBy (r : Localization (absoluteUnits K) (absoluteUnits k))
    (f : AlgebraicClosure K →+* AlgebraicClosure k) : Prop :=
  (∀ (g : Gal(AlgebraicClosure k/k)) x,
    let σ : Gal(AlgebraicClosure K/K) := r.res g
    f (σ x) = g (f x)) ∧
  ∀ x, unitValue (K := k) (L := AlgebraicClosure k) (r.incl x) =
    f (unitValue (K := K) (L := AlgebraicClosure K) x)

def SplitsAt (i : K →+* k) (c : (absoluteUnits K).Two) : Prop :=
  ∃ (f : AlgebraicClosure K →+* AlgebraicClosure k)
    (r : Localization (absoluteUnits K) (absoluteUnits k)),
    ExtendsEmbedding i f ∧ InducedBy r f ∧ IsBoundary (r.pull c)

namespace Statements

def FieldLocalization : Prop :=
  ∀ (K k : Type) [Field K] [Field k] (i : K →+* k)
    (f : AlgebraicClosure K →+* AlgebraicClosure k), ExtendsEmbedding i f →
    ∃! r : Localization (absoluteUnits K) (absoluteUnits k), InducedBy r f

def EmbeddingIndependence : Prop :=
  ∀ (K k : Type) [Field K] [Field k] (i : K →+* k)
    (c : (absoluteUnits K).Two), IsTwoCocycle c → SplitsAt i c →
    ∀ (f : AlgebraicClosure K →+* AlgebraicClosure k)
      (r : Localization (absoluteUnits K) (absoluteUnits k)),
      ExtendsEmbedding i f → InducedBy r f → IsBoundary (r.pull c)

def FiniteNormDetection : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (c : (absoluteUnits K).Two), IsTwoCocycle c →
    ∀ n : ℕ, IsBoundary ((2 ^ n : ℕ) • c) → ¬ IsBoundary c →
    ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧
      ∃ a b : Eˣ, (¬ ∃ x y : E, b.val = x ^ 2 - a.val * y ^ 2) ∧
        ∀ (k : Type) [Field k] (i : E →+* k), SplitsAt (i.comp (algebraMap K E)) c →
          ∃ x y : k, i b.val = x ^ 2 - i a.val * y ^ 2

end Statements

end B0198.Cohomology

namespace B0198.Cohomology

open NumberField IsDedekindDomain

def LocallySplit {K : Type} [Field K] [NumberField K] (c : (absoluteUnits K).Two) : Prop :=
  (∀ p : HeightOneSpectrum (𝓞 K), SplitsAt (algebraMap K (p.adicCompletion K)) c) ∧
  ∀ v : InfinitePlace K, SplitsAt (algebraMap K v.Completion) c

def LocallyRepresented {K : Type} [Field K] [NumberField K] (a b : Kˣ) : Prop :=
  (∀ p : HeightOneSpectrum (𝓞 K), ∃ x y : p.adicCompletion K,
    algebraMap K (p.adicCompletion K) b.val =
      x ^ 2 - algebraMap K (p.adicCompletion K) a.val * y ^ 2) ∧
  ∀ v : InfinitePlace K, ∃ x y : v.Completion,
    algebraMap K v.Completion b.val = x ^ 2 - algebraMap K v.Completion a.val * y ^ 2

namespace Statements

def SplittingTower : Prop :=
  ∀ (K k l : Type) [Field K] [Field k] [Field l] (i : K →+* k) (j : k →+* l)
    (c : (absoluteUnits K).Two), SplitsAt i c → SplitsAt (j.comp i) c

def LocalNormObstruction : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (c : (absoluteUnits K).Two), IsTwoCocycle c →
    ∀ n : ℕ, IsBoundary ((2 ^ n : ℕ) • c) → LocallySplit c → ¬ IsBoundary c →
    ∃ (E : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E)
      (h : NumberField E) (a b : Eˣ), @LocallyRepresented E _ h a b ∧
        ¬ ∃ x y : E, b.val = x ^ 2 - a.val * y ^ 2

end Statements

end B0198.Cohomology

namespace B0198.Cohomology.Statements

def QuadraticFactor : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (a b : Kˣ),
    ∃ c : (absoluteUnits K).Two, IsTwoCocycle c ∧ IsBoundary (c + c) ∧
      (IsBoundary c ↔ ∃ x y : K, b.val = x ^ 2 - a.val * y ^ 2) ∧
      ∀ (k : Type) [Field k] (i : K →+* k),
        SplitsAt i c ↔ ∃ x y : k, i b.val = x ^ 2 - i a.val * y ^ 2

def LocalGlobalEquivalence : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] (c : (absoluteUnits K).Two), IsTwoCocycle c →
    ∀ n : ℕ, IsBoundary ((2 ^ n : ℕ) • c) → LocallySplit c → IsBoundary c) ↔
  ∀ (K : Type) [Field K] [NumberField K] (a b : Kˣ),
    LocallyRepresented a b → ∃ x y : K, b.val = x ^ 2 - a.val * y ^ 2

def QuadraticSplittingTest : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (c : (absoluteUnits K).Two), IsTwoCocycle c →
    ∀ H : Subgroup (absoluteUnits K).G, IsOpen (H : Set (absoluteUnits K).G) →
      H.index = 2 → SplitsOver H c →
      ∃ a b : Kˣ, ∀ (k : Type) [Field k] (i : K →+* k),
        SplitsAt i c ↔ ∃ x y : k, i b.val = x ^ 2 - i a.val * y ^ 2

end B0198.Cohomology.Statements

namespace B0198.Cohomology.Statements

def OddKernelInflation : Prop :=
  ∀ (G Q A : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G] [Group Q] [TopologicalSpace Q] [T2Space Q]
    [IsTopologicalGroup Q] [AddCommGroup A] [DistribMulAction G A] [DistribMulAction Q A]
    (π : G →* Q), Continuous π → Function.Surjective π →
    (∀ U : Subgroup π.ker, IsOpen (U : Set π.ker) → Odd U.index) →
    (∀ g a, g • a = π g • (a : A)) → (∀ a : A, IsLocallyConstant (fun g : G => g • a)) →
    ∀ n : ℕ, (∀ a : A, (2 ^ n : ℕ) • a = 0) →
      (∀ c : G → G → A, IsTwoCocycle c →
        ∃ d : Q → Q → A, IsTwoCocycle d ∧ IsBoundary (fun g h => c g h - d (π g) (π h))) ∧
      (∀ d : Q → Q → A, IsTwoCocycle d →
        IsBoundary (fun g h => d (π g) (π h)) → IsBoundary d)

end B0198.Cohomology.Statements

namespace B0198.Cohomology.Statements

def KummerRepresentatives : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [IsAlgClosure K L] (n : ℕ), 0 < n →
    let X := unitsModule K L
    ∀ c : X.Two, IsTwoCocycle c →
    (IsBoundary (n • c) ↔
      ∃ d : X.Two, IsTwoCocycle d ∧ n • d = 0 ∧ IsBoundary (c - d))

end B0198.Cohomology.Statements
namespace B0198.Cohomology

def relationError {G A : Type} [Group G] [AddCommGroup A] (φ τ : G) (q : ℕ)
    (c : G → G → A) : A :=
  c φ τ - c (τ ^ q) φ - ∑ i ∈ Finset.range q, c (τ ^ i) τ + c 1 τ

namespace Statements

def TameRestriction : Prop :=
  ∀ (G : Type) [Group G] (φ τ z : G) (q : ℕ), Odd q → z ∈ Subgroup.center G →
    z ^ 2 = 1 → φ * τ = z * τ ^ q * φ →
    (∀ a b : G, a ∈ Subgroup.center G → b ∈ Subgroup.center G → a ^ 2 = 1 → b ^ 2 = 1 →
      a * φ * (b * τ) = z * (b * τ) ^ q * (a * φ)) ∧
    ∀ n : ℕ, φ ^ n * τ = z ^ n * τ ^ (q ^ n) * φ ^ n

def TameCoboundary : Prop :=
  ∀ (G A : Type) [Group G] [AddCommGroup A] (φ τ : G) (q : ℕ), φ * τ = τ ^ q * φ →
    (∀ c d : G → G → A, relationError φ τ q (c + d) =
      relationError φ τ q c + relationError φ τ q d) ∧
    ∀ b : G → A, relationError φ τ q (fun g h => b g + b h - b (g * h)) =
      b τ - q • b τ

def TameCup : Prop :=
  ∀ (X : DiscreteModule) (P : Pairing X) (φ τ : X.G) (q : ℕ), Odd q →
    φ * τ = τ ^ q * φ → (∀ a : P.D, a + a = 0) → (∀ a : P.D, τ • a = a) →
    ∀ u w : X.G → P.D, (∀ g h, u (g * h) = u g + g • u h) →
    (∀ g h, w (g * h) = w g + g • w h) → u τ = 0 →
    relationError φ τ q (P.cup u w) = P.form (u φ) (w τ) ∧
    relationError φ τ q (P.cup w u) = P.form (w τ) (u φ)

end Statements

end B0198.Cohomology

namespace B0198.Cohomology

variable {G : Type} [Group G] [TopologicalSpace G]

def HasTameCoordinates (φ τ : G) : Prop :=
  DenseRange (fun p : ℕ × ℕ => τ ^ p.1 * φ ^ p.2) ∧
  ∀ U : Subgroup G, IsOpen (U : Set G) →
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ τ ^ m ∈ U ∧ φ ^ n ∈ U ∧
      ∃ i j : G → ℕ, IsLocallyConstant i ∧ IsLocallyConstant j ∧
        ∀ a b : ℕ, i (τ ^ a * φ ^ b) = a % (2 * m) ∧ j (τ ^ a * φ ^ b) = b % (2 * n)

def CentralCocycle {A : Type} [AddCommGroup A] (c : G → G → A) : Prop :=
  IsLocallyConstant (Function.uncurry c) ∧
  ∀ g h k, c g h + c (g * h) k = c h k + c g (h * k)

def CentralBoundary {A : Type} [AddCommGroup A] (c : G → G → A) : Prop :=
  ∃ b : G → A, IsLocallyConstant b ∧ ∀ g h, b g + b h - b (g * h) = c g h

namespace Statements

def TameSplitting : Prop :=
  ∀ (G A : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G] [AddCommGroup A] (φ τ : G) (q : ℕ),
    Odd q → φ * τ = τ ^ q * φ → HasTameCoordinates φ τ → (∀ a : A, a + a = 0) →
    ∀ c : G → G → A, CentralCocycle c →
      (∃ u v : G → ℕ, IsLocallyConstant u ∧ IsLocallyConstant v ∧
        (∀ a b : ℕ, u (τ ^ a * φ ^ b) = b % 2 ∧ v (τ ^ a * φ ^ b) = a % 2) ∧
        CentralBoundary (fun g h => c g h - u g • v h • relationError φ τ q c)) ∧
      (CentralBoundary c ↔ relationError φ τ q c = 0)

end Statements

end B0198.Cohomology

namespace B0198.Cohomology

variable {Q : Type} [Group Q] [TopologicalSpace Q]

def TameParity (φ τ : Q) (u v : Q → ℕ) : Prop :=
  IsLocallyConstant u ∧ IsLocallyConstant v ∧
  ∀ a b : ℕ, u (τ ^ a * φ ^ b) = b % 2 ∧ v (τ ^ a * φ ^ b) = a % 2

noncomputable def signCup {K : Type} [Field K]
    (π : (absoluteUnits K).G →* Q) (u v : Q → ℕ) : (absoluteUnits K).Two :=
  let z : Additive (AlgebraicClosure K)ˣ := Additive.ofMul (-1 : (AlgebraicClosure K)ˣ)
  fun g h => u (π g) • v (π h) • z

namespace Statements

def TameTwoTorsion : Prop :=
  ∀ (K Q : Type) [Field K] [CharZero K] [Group Q] [TopologicalSpace Q]
    [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    (π : (absoluteUnits K).G →* Q), Continuous π → Function.Surjective π →
    (∀ U : Subgroup π.ker, IsOpen (U : Set π.ker) → Odd U.index) →
    ∀ (φ τ : Q) (q : ℕ), Odd q → φ * τ = τ ^ q * φ → HasTameCoordinates φ τ →
    ∀ u v : Q → ℕ, TameParity φ τ u v →
      let X := absoluteUnits K
      let d := signCup π u v
      UniqueTwoTorsion X ∧ IsTwoCocycle d ∧ d + d = 0 ∧ ¬ IsBoundary d ∧
        ∀ c : X.Two, IsTwoCocycle c → IsBoundary (c + c) →
          (IsBoundary c ∨ IsBoundary (c - d)) ∧
          ∀ H : Subgroup X.G, (∀ g ∈ H, u (π g) = 0) → SplitsOver H c

end Statements

end B0198.Cohomology

namespace B0198.Cohomology.Statements

open NumberField

def IntermediateRestriction : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (E : IntermediateField K (AlgebraicClosure K))
    (c : (absoluteUnits K).Two), IsTwoCocycle c →
    let H : Subgroup (absoluteUnits K).G := E.fixingSubgroup
    (SplitsAt (algebraMap K E) c ↔ SplitsOver H c)

def QuadraticDescent : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (H : Subgroup Gal(AlgebraicClosure K/K)),
    IsOpen (H : Set Gal(AlgebraicClosure K/K)) → H.index = 2 →
    let E := IntermediateField.fixedField H
    ∀ [NumberField E] (c : (absoluteUnits K).Two), IsTwoCocycle c →
    ∀ n : ℕ, IsBoundary ((2 ^ n : ℕ) • c) →
    (∀ p : IsDedekindDomain.HeightOneSpectrum (𝓞 E),
      SplitsAt ((algebraMap E (p.adicCompletion E)).comp (algebraMap K E)) c) →
    (∀ v : NumberField.InfinitePlace E,
      SplitsAt ((algebraMap E v.Completion).comp (algebraMap K E)) c) →
    (∃ (L : IntermediateField E (AlgebraicClosure E)) (_ : FiniteDimensional E L)
      (h : NumberField L) (a b : Lˣ), @LocallyRepresented L _ h a b ∧
        ¬ ∃ x y : L, b.val = x ^ 2 - a.val * y ^ 2) ∨
    ∃ a b : Kˣ, ∀ (k : Type) [Field k] (i : K →+* k),
      SplitsAt i c ↔ ∃ x y : k, i b.val = x ^ 2 - i a.val * y ^ 2

end B0198.Cohomology.Statements

namespace B0198.Cohomology

open NumberField IsDedekindDomain

def HasTameQuotient (K : Type) [Field K] : Prop :=
  ∃ (Q : Type) (_ : Group Q) (_ : TopologicalSpace Q) (_ : IsTopologicalGroup Q)
    (_ : CompactSpace Q) (_ : T2Space Q) (_ : TotallyDisconnectedSpace Q)
    (π : (absoluteUnits K).G →* Q), Continuous π ∧ Function.Surjective π ∧
    (∀ U : Subgroup π.ker, IsOpen (U : Set π.ker) → Odd U.index) ∧
    ∃ (φ τ : Q) (q : ℕ), Odd q ∧ φ * τ = τ ^ q * φ ∧ HasTameCoordinates φ τ

namespace Statements

def CommonQuadraticSplitting : Prop :=
  ∀ (K : Type) [Field K] [CharZero K], HasTameQuotient K →
    ∃ a : Kˣ, (¬ ∃ x : K, x ^ 2 = a.val) ∧
      ∀ c : (absoluteUnits K).Two, IsTwoCocycle c → IsBoundary (c + c) →
      ∀ (L : Type) [Field L] (i : K →+* L), (∃ x : L, x ^ 2 = i a.val) → SplitsAt i c

def SimultaneousSquareclasses : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K))), S.Finite →
    ∀ a : ∀ p : S, (p.val.adicCompletion K)ˣ, ∃ d : Kˣ,
      ∀ p : S, ∃ x : p.val.adicCompletion K,
        algebraMap K (p.val.adicCompletion K) d.val = (a p).val * x ^ 2

end Statements

end B0198.Cohomology

namespace B0198.Cohomology

open NumberField IsDedekindDomain

variable (K : Type) [Field K] [NumberField K]

abbrev Place := HeightOneSpectrum (𝓞 K) ⊕ InfinitePlace K

noncomputable def localUnits : Place K → DiscreteModule
  | .inl p => absoluteUnits (p.adicCompletion K)
  | .inr v => absoluteUnits v.Completion

abbrev Localizations := ∀ v : Place K, Localization (absoluteUnits K) (localUnits K v)

variable {K}

def Compatible (r : Localizations K) : Prop :=
  (∀ p : HeightOneSpectrum (𝓞 K), ∃ f,
    ExtendsEmbedding (algebraMap K (p.adicCompletion K)) f ∧ InducedBy (r (.inl p)) f) ∧
  ∀ v : InfinitePlace K, ∃ f,
    ExtendsEmbedding (algebraMap K v.Completion) f ∧ InducedBy (r (.inr v)) f

def TamePlaces (S : Set (Place K)) : Prop :=
  (∀ p : HeightOneSpectrum (𝓞 K), Sum.inl p ∈ S → HasTameQuotient (p.adicCompletion K)) ∧
  ∀ v : InfinitePlace K, Sum.inr v ∉ S

def normObstructions (a b : Kˣ) : Set (Place K) := {w | match w with
  | .inl p => ¬ ∃ x y : p.adicCompletion K, algebraMap K (p.adicCompletion K) b.val =
      x ^ 2 - algebraMap K (p.adicCompletion K) a.val * y ^ 2
  | .inr v => ¬ ∃ x y : v.Completion, algebraMap K v.Completion b.val =
      x ^ 2 - algebraMap K v.Completion a.val * y ^ 2}

def QuadraticNormPrinciple : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b : Fˣ),
    LocallyRepresented a b → ∃ x y : F, b.val = x ^ 2 - a.val * y ^ 2

def BrauerInjectivity : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (c : (absoluteUnits F).Two), IsTwoCocycle c →
    ∀ n : ℕ, IsBoundary ((2 ^ n : ℕ) • c) → LocallySplit c → IsBoundary c

namespace Statements

def SimultaneousLocalSplitting : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r : Localizations K), Compatible r →
    ∀ c : (absoluteUnits K).Two, IsTwoCocycle c →
    (ramificationSet r c).Nonempty → (ramificationSet r c).Finite →
    TamePlaces (ramificationSet r c) → (∀ v, IsBoundary ((r v).pull c + (r v).pull c)) →
    ∃ H : Subgroup Gal(AlgebraicClosure K/K), IsOpen (H : Set Gal(AlgebraicClosure K/K)) ∧
      H.index = 2 ∧ let E := IntermediateField.fixedField H
      ∃ _ : NumberField E,
        (∀ p : HeightOneSpectrum (𝓞 E),
          SplitsAt ((algebraMap E (p.adicCompletion E)).comp (algebraMap K E)) c) ∧
        ∀ v : InfinitePlace E,
          SplitsAt ((algebraMap E v.Completion).comp (algebraMap K E)) c

def RelativeReciprocity : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r : Localizations K), Compatible r →
    ∀ S : Set (Place K), TamePlaces S →
    ((BrauerInjectivity ∧ ∃ F : RelativeGroup r →+ Circle, ∀ z : relativeCycles r,
      Supported S z → F (QuotientAddGroup.mk z) = halfCount z) ↔
    QuadraticNormPrinciple ∧ ∀ a b : Kˣ, (normObstructions a b).Finite →
      normObstructions a b ⊆ S → Even (normObstructions a b).ncard)

end Statements

end B0198.Cohomology

namespace B0198.Cohomology

open NumberField IsDedekindDomain
open scoped TensorProduct

def IsTensorNorm (K L k : Type) [Field K] [CommRing L] [Field k]
    [Algebra K L] [Algebra K k] (b : Kˣ) : Prop :=
  ∃ z : (k ⊗[K] L)ˣ, Algebra.norm k z.val = algebraMap K k b.val

def IsLocalTensorNorm (K L : Type) [Field K] [NumberField K] [CommRing L]
    [Algebra K L] (b : Kˣ) : Prop :=
  (∀ p : HeightOneSpectrum (𝓞 K), IsTensorNorm K L (p.adicCompletion K) b) ∧
  ∀ v : InfinitePlace K, IsTensorNorm K L v.Completion b

def IsUnitNorm (K L : Type) [Field K] [CommRing L] [Algebra K L] (b : Kˣ) : Prop :=
  ∃ z : Lˣ, Algebra.norm K z.val = b.val

def residueSequence (m : ℕ → ℕ) (n i : ℕ) := n % m i

abbrev residueCompletion (m : ℕ → ℕ) := ↥(closure (Set.range (residueSequence m)))

def residuePoint (m : ℕ → ℕ) (n : ℕ) : residueCompletion m :=
  ⟨residueSequence m n, subset_closure (Set.mem_range_self n)⟩

abbrev twoPowers (i : ℕ) := 2 ^ i

namespace Statements

def QuadraticDeterminant : Prop :=
  ∀ (K k : Type) [Field K] [Field k] [Algebra K k] (a : K) (b : Kˣ),
    IsTensorNorm K (QuadraticAlgebra K a 0) k b ↔
      ∃ x y : k, algebraMap K k b.val = x ^ 2 - algebraMap K k a * y ^ 2

def QuadraticHasseNorm : Prop :=
  BrauerInjectivity ↔ ∀ (K : Type) [Field K] [NumberField K] (a b : Kˣ),
    ¬ IsSquare a.val → IsLocalTensorNorm K (QuadraticAlgebra K a.val 0) b →
      IsUnitNorm K (QuadraticAlgebra K a.val 0) b

end Statements

end B0198.Cohomology

namespace B0198.Cohomology

open NumberField IsDedekindDomain

def oddPlaces (K : Type) [Field K] [NumberField K] : Set (Place K) := {w | match w with
  | .inl p => (2 : 𝓞 K) ∉ p.asIdeal
  | .inr _ => False}

def TamePresentation (K : Type) [Field K] : Prop :=
  ∃ (Q : Type) (_ : Group Q) (_ : TopologicalSpace Q) (_ : IsTopologicalGroup Q)
    (_ : CompactSpace Q) (_ : T2Space Q) (_ : TotallyDisconnectedSpace Q)
    (π : (absoluteUnits K).G →* Q), Continuous π ∧ Function.Surjective π ∧
    (∀ U : Subgroup π.ker, IsOpen (U : Set π.ker) → Odd U.index) ∧
    ∃ (φ τ : Q) (q : ℕ), Odd q ∧ φ * τ = τ ^ q * φ ∧
      ∃ e : Q ≃ₜ residueCompletion twoPowers × residueCompletion Nat.succ,
        ∀ a b : ℕ, e (τ ^ a * φ ^ b) = (residuePoint twoPowers a, residuePoint Nat.succ b)

end B0198.Cohomology

namespace B0198.Cohomology.Statements

open NumberField IsDedekindDomain

def TwoPrimaryInjectivity : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (c : (absoluteUnits K).Two), IsTwoCocycle c →
    ∀ n : ℕ, IsBoundary ((2 ^ n : ℕ) • c) → LocallySplit c → IsBoundary c

def OddTameQuotient : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K)),
    (2 : 𝓞 K) ∉ p.asIdeal → HasTameQuotient (p.adicCompletion K)

def OddNormParity : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a b : Kˣ), (normObstructions a b).Finite →
    normObstructions a b ⊆ oddPlaces K → Even (normObstructions a b).ncard

def NumberFieldPhase : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r : Localizations K), Compatible r →
    ∃ F : RelativeGroup r →+ Circle,
      (∀ z : relativeCycles r, Supported (oddPlaces K) z →
        F (QuotientAddGroup.mk z) = halfCount z) ∧
      ∀ (P : Pairing (absoluteUnits K)) (C : LocalConditions r P) (j : ℕ),
        8 ≤ j → P.IsExactLevel j → ∀ (c : (absoluteUnits K).G → P.D) (a : Lift C j c),
        ∃ z : relativeCycles r, z.val = a.pair ∧
          (∀ b : Lift C j c, ∃ w : relativeCycles r,
            w.val = b.pair ∧ z - w ∈ relativeBoundaries r) ∧
          F (QuotientAddGroup.mk z) = phase F C j c ∧
          (8 : ℕ) • phase F C j c = 0 ∧ (FullLift C j c → phase F C j c = 0)

end B0198.Cohomology.Statements

namespace B0198.Cohomology.Statements

def EvenBrauerSupport : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r : Localizations K), Compatible r →
    ∀ c : (absoluteUnits K).Two, IsTwoCocycle c →
    (ramificationSet r c).Finite → ramificationSet r c ⊆ oddPlaces K →
    (∀ v, IsBoundary ((r v).pull c + (r v).pull c)) → Even (ramificationSet r c).ncard

end B0198.Cohomology.Statements
