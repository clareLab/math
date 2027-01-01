module

public import B0199.Statements.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Adjoin.Basic

@[expose] public section

noncomputable section

namespace B0199.Moment

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField Filter Topology

structure Datum where
  p : ℕ
  [prime : Fact p.Prime]
  odd : p ≠ 2
  inputs : CoreInputs p
  F : Type
  L : Type
  [field : Field F]
  [numberField : NumberField F]
  [fieldL : Field L]
  [algebra : Algebra F L]
  [closure : IsAlgClosure F L]
  n : ℕ
  ρ : Representation ℚ_[p] Gal(L/F) (SpaceP p n)
  Z : Module.End ℚ_[p] (SpaceP p n)
  S : Finset (PrimeIdeal F)
  C : LocalConditionsP p L ρ Z
  β : LinearMap.BilinForm ℚ_[p] (SpaceP p n)
  cont : Continuous (fun x : Gal(L/F) × SpaceP p n => ρ x.1 x.2)
  commute : ∀ g, Z * ρ g = ρ g * Z
  cyclotomic : Polynomial.aeval Z (Polynomial.cyclotomic p ℚ_[p]) = 0
  above : ∀ q : PrimeIdeal F, (p : 𝓞 F) ∈ q.asIdeal → q ∈ S
  semisimple : SemisimpleP p ρ Z
  unram : UnramifiedOutsideP p L ρ S
  noRoot : NoRootFrobenius p L ρ Z S
  stable : StableP p L ρ Z C
  ne : β ≠ 0
  sign : ℤˣ
  symm : ∀ x y, β y x = (sign : ℤ) • β x y
  invariant : ∀ x y, β (Z x) (Z y) = β x y
  cyc : IsCyclotomicP p L ρ β
  iso : IsotropicP p L ρ Z S C β

attribute [instance] Datum.prime Datum.field Datum.numberField Datum.fieldL Datum.algebra
  Datum.closure

section Tame

variable (p : ℕ) (K L : Type) [Field K] [NumberField K] [Field L] [Algebra K L]

def IsNormalisedTame (ζ : Lˣ) (q : PrimeIdeal K) (τ : Gal(L/K)) : Prop :=
  τ ∈ (primeAbove L q).inertia Gal(L/K) ∧
    ∀ (x : Kˣ) (y : L), ord q x = 1 → y ^ p = algebraMap K L x → τ y = (ζ : L) * y

def tameKernel (q : PrimeIdeal K) : Subgroup Gal(L/K) :=
  Subgroup.closure {g | g ∈ (primeAbove L q).inertia Gal(L/K) ∧
    ∀ (x : Kˣ) (k : ℕ) (y : L), ord q x = 1 → y ^ (p ^ k) = algebraMap K L x → g y = y}

def IsTameInflated (q : PrimeIdeal K) {A : Type}
    (ω : decomposition L (.inl q) → decomposition L (.inl q) → A) : Prop :=
  ∀ g h k k' : decomposition L (.inl q), k.1 ∈ tameKernel p K L q →
    k'.1 ∈ tameKernel p K L q → ω (g * k) (h * k') = ω g h

end Tame

def localL (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (v : Place F) :
    B0198.Cohomology.Localization (B0198.Cohomology.unitsModule F L)
      ((B0198.Cohomology.unitsModule F L).restrict (decomposition L v)) where
  res := (decomposition L v).subtype
  continuous := continuous_subtype_val
  incl := AddMonoidHom.id _
  equivariant := fun _ _ => rfl

def IsSIntegral {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
    (S : Finset (PrimeIdeal F)) (x : L) : Prop :=
  ∃ s : 𝓞 F, s ≠ 0 ∧ (∀ q : PrimeIdeal F, s ∈ q.asIdeal → q ∈ S) ∧
    IsIntegral ℤ (algebraMap F L (algebraMap (𝓞 F) F s) * x)

def IsSUnitOver {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
    (S : Finset (PrimeIdeal F)) (x : L) : Prop :=
  x ≠ 0 ∧ IsSIntegral S x ∧ IsSIntegral S x⁻¹

def toComplex (t : B0198.Cohomology.Circle) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((Quotient.out t : ℚ) : ℂ))

section Choices

variable (D : Datum)

def zetaL : D.Lˣ := Classical.epsilon fun ζ : D.Lˣ => IsPrimitiveRoot ζ D.p

def rootSystemP : ℕ → D.Lˣ :=
  Classical.epsilon fun ζ : ℕ → D.Lˣ => ζ 1 = zetaL D ∧
    ∀ k, IsPrimitiveRoot (ζ k) (D.p ^ k) ∧ ζ (k + 1) ^ D.p = ζ k

def muLog : Additive (rootsOfUnity D.p D.L) →+ ZMod D.p :=
  Classical.epsilon fun f : Additive (rootsOfUnity D.p D.L) →+ ZMod D.p =>
    ∀ a, zetaL D ^ (f a).val = ((Additive.toMul a : rootsOfUnity D.p D.L) : D.Lˣ)

def cyclotomicModP (g : Gal(D.L/D.F)) : ZMod D.p :=
  PadicInt.toZMod (cyclotomicP D.p D.L g)

def uniformiserAt (q : PrimeIdeal D.F) : D.Fˣ :=
  Classical.epsilon fun π : D.Fˣ => ord q π = 1

def selTau (q : PrimeIdeal D.F) : Gal(D.L/D.F) :=
  Classical.epsilon fun τ : Gal(D.L/D.F) => IsNormalisedTame D.p D.F D.L (zetaL D) q τ

def selPhi (q : PrimeIdeal D.F) : Gal(D.L/D.F) :=
  Classical.epsilon fun φ : Gal(D.L/D.F) => IsFrobenius D.L q (primeAbove D.L q) φ ∧
    φ ∈ decomposition D.L (.inl q)

def frobLifts (q : PrimeIdeal D.F) : Set Gal(D.L/D.F) :=
  {g | ∃ a : ℕ, g = selPhi D q * selTau D q ^ a}

end Choices

section Lattices

variable (D : Datum)

def lam : Module.End ℚ_[D.p] (SpaceP D.p D.n) := D.Z - 1

variable (T : Set (SpaceP D.p D.n))

def Lat : Submodule ℤ_[D.p] (SpaceP D.p D.n) :=
  Submodule.span ℤ_[D.p] {y | ∃ (i : ℕ) (g : Gal(D.L/D.F)) (x : SpaceP D.p D.n),
    x ∈ T ∧ y = (D.Z ^ i) (D.ρ g x)}

theorem Z_pow_commute (i : ℕ) (g : Gal(D.L/D.F)) : Commute (D.Z ^ i) (D.ρ g) :=
  (show Commute D.Z (D.ρ g) from D.commute g).pow_left i

theorem lat_induction {f : Module.End ℚ_[D.p] (SpaceP D.p D.n)}
    (hf : ∀ (i : ℕ) (g : Gal(D.L/D.F)) (x : SpaceP D.p D.n), x ∈ T →
      f ((D.Z ^ i) (D.ρ g x)) ∈ Lat D T) :
    ∀ y ∈ Lat D T, f y ∈ Lat D T := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, g, x, hx, rfl⟩ := hy
    exact hf i g x hx
  | zero => simp
  | add y z _ _ hy hz =>
    rw [map_add]
    exact add_mem hy hz
  | smul a y _ hy =>
    rw [LinearMap.map_smul_of_tower]
    exact Submodule.smul_mem _ a hy

theorem lat_Z : ∀ y ∈ Lat D T, D.Z y ∈ Lat D T :=
  lat_induction D T fun i g x hx => Submodule.subset_span ⟨i + 1, g, x, hx, by
    rw [pow_succ', mul_apply_eq_comp]⟩

theorem lat_Z_pow (i : ℕ) : ∀ y ∈ Lat D T, (D.Z ^ i) y ∈ Lat D T := by
  induction i with
  | zero => intro y hy; simpa using hy
  | succ i ih =>
    intro y hy
    rw [pow_succ', mul_apply_eq_comp]
    exact lat_Z D T _ (ih y hy)

theorem lat_rho (g : Gal(D.L/D.F)) : ∀ y ∈ Lat D T, D.ρ g y ∈ Lat D T :=
  lat_induction D T fun i h x hx => Submodule.subset_span ⟨i, g * h, x, hx, by
    have e := congrArg (fun f : Module.End ℚ_[D.p] (SpaceP D.p D.n) => f (D.ρ h x))
      (Z_pow_commute D i g).eq
    simp only [mul_apply_eq_comp] at e
    rw [map_mul, mul_apply_eq_comp, e]⟩

theorem lat_lam : ∀ y ∈ Lat D T, lam D y ∈ Lat D T := by
  intro y hy
  rw [lam, LinearMap.sub_apply, one_apply_eq_self]
  exact sub_mem (lat_Z D T y hy) hy

theorem lat_twist (χ : Gal(D.L/D.F) → Multiplicative (ZMod D.p)) (g : Gal(D.L/D.F)) :
    ∀ y ∈ Lat D T, twistP D.p D.ρ D.Z χ g y ∈ Lat D T := by
  intro y hy
  rw [twistP, mul_apply_eq_comp]
  exact lat_Z_pow D T _ _ (lat_rho D T g y hy)

def latEnd (e : Module.End ℚ_[D.p] (SpaceP D.p D.n)) (he : ∀ y ∈ Lat D T, e y ∈ Lat D T) :
    Module.End ℤ_[D.p] (Lat D T) :=
  (e.restrictScalars ℤ_[D.p]).restrict fun y hy => he y hy

def latLam : Module.End ℤ_[D.p] (Lat D T) := latEnd D T (lam D) (lat_lam D T)

def lamLat (k : ℕ) : Submodule ℤ_[D.p] (Lat D T) := LinearMap.range (latLam D T ^ k)

abbrev Residue (k : ℕ) := Lat D T ⧸ lamLat D T k

theorem lamLat_anti {l k : ℕ} (h : l ≤ k) : lamLat D T k ≤ lamLat D T l := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rintro x ⟨y, rfl⟩
  exact ⟨(latLam D T ^ c) y, by rw [pow_add, mul_apply_eq_comp]⟩

theorem lamLat_comap (k : ℕ) {e : Module.End ℤ_[D.p] (Lat D T)} (he : Commute e (latLam D T)) :
    lamLat D T k ≤ (lamLat D T k).comap e := by
  rintro x ⟨y, rfl⟩
  exact ⟨e y, by rw [← mul_apply_eq_comp, ← (he.pow_right k).eq, mul_apply_eq_comp]⟩

theorem latEnd_commute (e : Module.End ℚ_[D.p] (SpaceP D.p D.n))
    (he : ∀ y ∈ Lat D T, e y ∈ Lat D T) (hc : Commute e (lam D)) :
    Commute (latEnd D T e he) (latLam D T) := by
  refine LinearMap.ext fun y => Subtype.ext ?_
  exact congrArg (fun f : Module.End ℚ_[D.p] (SpaceP D.p D.n) => f (y : SpaceP D.p D.n)) hc.eq

def residueEnd (k : ℕ) (e : Module.End ℤ_[D.p] (Lat D T)) (he : Commute e (latLam D T)) :
    Module.End ℤ_[D.p] (Residue D T k) :=
  Submodule.mapQ (lamLat D T k) (lamLat D T k) e (lamLat_comap D T k he)

def residueMap {l k : ℕ} (h : l ≤ k) : Residue D T k →ₗ[ℤ_[D.p]] Residue D T l :=
  Submodule.mapQ (lamLat D T k) (lamLat D T l) LinearMap.id fun _ hx => lamLat_anti D T h hx

def scaleResidue (a k : ℕ) : Residue D T k →ₗ[ℤ_[D.p]] Residue D T (k + a) :=
  Submodule.mapQ (lamLat D T k) (lamLat D T (k + a)) (latLam D T ^ a) (by
    rintro x ⟨y, rfl⟩
    exact ⟨y, by rw [← mul_apply_eq_comp, ← pow_add, add_comm]⟩)

def embedP (m : ℕ) : Residue D T 2 →ₗ[ℤ_[D.p]] Residue D T (m + 1) :=
  Submodule.mapQ (lamLat D T 2) (lamLat D T (m + 1)) (latLam D T ^ (m - 1)) (by
    rintro x ⟨y, rfl⟩
    apply lamLat_anti D T (show m + 1 ≤ m - 1 + 2 by omega)
    exact ⟨y, by rw [pow_add, mul_apply_eq_comp]⟩)

theorem twist_commute_lam (χ : Gal(D.L/D.F) → Multiplicative (ZMod D.p)) (g : Gal(D.L/D.F)) :
    Commute (twistP D.p D.ρ D.Z χ g) (lam D) := by
  have hZ : Commute D.Z (lam D) := (Commute.refl D.Z).sub_right (Commute.one_right D.Z)
  have hρ : Commute (D.ρ g) (lam D) :=
    (show Commute D.Z (D.ρ g) from D.commute g).symm.sub_right (Commute.one_right _)
  exact (hZ.pow_left _).mul_left hρ

theorem rho_commute_lam (g : Gal(D.L/D.F)) : Commute (D.ρ g) (lam D) :=
  (show Commute D.Z (D.ρ g) from D.commute g).symm.sub_right (Commute.one_right _)

def twistedAct (k : ℕ) (χ : PChar D.p D.F D.L) (g : Gal(D.L/D.F)) :
    Module.End ℤ_[D.p] (Residue D T k) :=
  residueEnd D T k (latEnd D T (twistP D.p D.ρ D.Z χ.1 g) (lat_twist D T χ.1 g))
    (latEnd_commute D T _ _ (twist_commute_lam D χ.1 g))

def residueAct (k : ℕ) (g : Gal(D.L/D.F)) : Module.End ℤ_[D.p] (Residue D T k) :=
  residueEnd D T k (latEnd D T (D.ρ g) (lat_rho D T g))
    (latEnd_commute D T _ _ (rho_commute_lam D g))

end Lattices

section Low

variable (D : Datum)

def lowLattices : Finset (Set (SpaceP D.p D.n)) :=
  Classical.epsilon fun s : Finset (Set (SpaceP D.p D.n)) =>
    (∀ T ∈ s, IsStableLatticeP D.p D.ρ D.Z T) ∧
    ∀ T, IsStableLatticeP D.p D.ρ D.Z T → ∃ T₀ ∈ s, ∃ e : SpaceP D.p D.n ≃ₗ[ℚ_[D.p]] SpaceP D.p D.n,
      (∀ g x, e (D.ρ g x) = D.ρ g (e x)) ∧ (∀ x, e (D.Z x) = D.Z (e x)) ∧ T = e '' T₀

def formScale (T : Set (SpaceP D.p D.n)) : Module.End ℚ_[D.p] (SpaceP D.p D.n) :=
  Classical.epsilon fun c : Module.End ℚ_[D.p] (SpaceP D.p D.n) =>
    c ∈ Algebra.adjoin ℚ_[D.p] {D.Z} ∧ Function.Bijective c ∧
    (∀ x ∈ T, ∀ y ∈ T, ‖D.β (c x) y‖ ≤ 1) ∧
    (∃ x y, lam D x ∈ T ∧ y ∈ T ∧ 1 < ‖D.β (c x) y‖) ∧
    ∀ v : Place D.F, IsOld D.S v → ∀ (ψ : decomposition D.L v →* Multiplicative (ZMod D.p))
      (u w : cocyclesP D.p (localTwistP D.p D.L D.ρ D.Z v ψ)), (∀ d, u.1 d ∈ T) →
      (∀ d, w.1 d ∈ T) → Submodule.Quotient.mk u ∈ D.C v ψ →
      Submodule.Quotient.mk w ∈ D.C v ψ →
      ∀ k : ℕ, 0 < k → ∃ b : decomposition D.L v → ZMod (D.p ^ k), IsLocallyConstant b ∧
        ∀ g h, reductionP D.p k (D.β (c (u.1 g)) (localTwistP D.p D.L D.ρ D.Z v ψ g (w.1 h))) =
          b g + PadicInt.toZModPow k (cyclotomicP D.p D.L g.val) * b h - b (g * h)

def levelSign (T : Set (SpaceP D.p D.n)) : ℤˣ :=
  Classical.epsilon fun σ : ℤˣ => ∀ x y, lam D x ∈ T → lam D y ∈ T →
    ‖D.β (formScale D T y) (lam D x) - (σ : ℤ) • D.β (formScale D T x) (lam D y)‖ ≤ 1

def residualField (T : Set (SpaceP D.p D.n)) : IntermediateField D.F D.L :=
  IntermediateField.fixedField (Subgroup.closure
    {g | (∀ x : Residue D T 1, residueAct D T 1 g x = x) ∧ g (zetaL D : D.L) = zetaL D})

def IsLowColumn (T : Set (SpaceP D.p D.n)) (v : Gal(D.L/D.F) → Residue D T 1) : Prop :=
  IsLocallyConstant v ∧ (∀ g h, v (g * h) = v g + residueAct D T 1 g (v h)) ∧
    ∀ g h, h ∈ (residualField D T).fixingSubgroup → v (g * h) = v g

def lowColumns (T : Set (SpaceP D.p D.n)) : Finset (Gal(D.L/D.F) → Residue D T 1) :=
  Classical.epsilon fun s : Finset (Gal(D.L/D.F) → Residue D T 1) =>
    ∀ v, v ∈ s ↔ IsLowColumn D T v

def localAllowed (T : Set (SpaceP D.p D.n)) (k : ℕ) (χ : PChar D.p D.F D.L) (v : Place D.F) :
    Set (decomposition D.L v → Residue D T k) :=
  {x | ∃ u : cocyclesP D.p
      (localTwistP D.p D.L D.ρ D.Z v (χ.1.comp (decomposition D.L v).subtype)),
    (IsOld D.S v → Submodule.Quotient.mk u ∈ D.C v (χ.1.comp (decomposition D.L v).subtype)) ∧
    (¬ IsOld D.S v → (Submodule.Quotient.mk u : H1P D.p _) = 0) ∧
    ∃ hu : ∀ g, u.1 g ∈ Lat D T,
      ∀ g, x g = Submodule.Quotient.mk (p := lamLat D T k) ⟨u.1 g, hu g⟩}

def representatives (T : Set (SpaceP D.p D.n)) (k : ℕ) (χ : PChar D.p D.F D.L) :
    Set (Gal(D.L/D.F) → Residue D T k) :=
  {θ | IsLocallyConstant θ ∧ (∀ g h, θ (g * h) = θ g + twistedAct D T k χ g (θ h)) ∧
    ∀ v : Place D.F, (fun g : decomposition D.L v => θ g.1) ∈ localAllowed D T k χ v}

def inertiaLabel (T : Set (SpaceP D.p D.n)) (k : ℕ) (θ : Gal(D.L/D.F) → Residue D T k)
    (χ : PChar D.p D.F D.L) (q : PrimeIdeal D.F) : Residue D T 1 :=
  Classical.epsilon fun s : Residue D T 1 => ∃ y z : Lat D T,
    (z : SpaceP D.p D.n) =
      (D.Z ^ (Multiplicative.toAdd (χ.1 (selTau D q))).val - 1) (y : SpaceP D.p D.n) ∧
    θ (selTau D q) = Submodule.Quotient.mk z ∧ s = Submodule.Quotient.mk y

def HasLift (T : Set (SpaceP D.p D.n)) (k j : ℕ) (χ : PChar D.p D.F D.L)
    (c : Gal(D.L/D.F) → Residue D T k) : Prop :=
  ∃ h : k ≤ j, ∃ c' ∈ representatives D T j χ, ∀ g, residueMap D T h (c' g) = c g

def HasReferencePair (d : Σ T : lowLattices D, lowColumns D T.1) : Prop :=
  ∃ χ : PChar D.p D.F D.L, ∃ τ ∈ representatives D d.1.1 2 χ,
    ∀ g, residueMap D d.1.1 (show 1 ≤ 2 by norm_num) (τ g) = d.2.1 g

abbrev LowDatum := {d : Σ T : lowLattices D, lowColumns D T.1 // HasReferencePair D d}

variable {D}

abbrev LowDatum.lattice (d : LowDatum D) : Set (SpaceP D.p D.n) := d.1.1.1

abbrev LowDatum.column (d : LowDatum D) : Gal(D.L/D.F) → Residue D d.lattice 1 := d.1.2.1

def refChar (d : LowDatum D) : PChar D.p D.F D.L := Classical.choose d.2

def refCocycle (d : LowDatum D) : Gal(D.L/D.F) → Residue D d.lattice 2 :=
  Classical.choose (Classical.choose_spec d.2)

def extendedAction (d : LowDatum D) (g : Gal(D.L/D.F)) (m : Residue D d.lattice 1 × ZMod D.p) :
    Residue D d.lattice 1 × ZMod D.p :=
  (residueAct D d.lattice 1 g m.1 - m.2.val • d.column g, m.2)

variable (D)

def dualAction (T : Set (SpaceP D.p D.n)) (g : Gal(D.L/D.F)) (l : Residue D T 1 →+ ZMod D.p) :
    Residue D T 1 →+ ZMod D.p :=
  cyclotomicModP D g • l.comp (residueAct D T 1 g⁻¹).toAddMonoidHom

variable {D}

def extendedDualAction (d : LowDatum D) (g : Gal(D.L/D.F))
    (l : Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p) :
    Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p :=
  Classical.epsilon fun l' : Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p =>
    ∀ m, l' m = cyclotomicModP D g * l (extendedAction d g⁻¹ m)

variable (D)

def classFields : Set (IntermediateField D.F D.L) :=
  {K | ∃ T ∈ lowLattices D, K ≤ residualField D T}

def IsEnlargedSet (S' : Finset (PrimeIdeal D.F)) : Prop :=
  D.S ⊆ S' ∧ (∀ q : PrimeIdeal D.F, (D.p : 𝓞 D.F) ∈ q.asIdeal → q ∈ S') ∧
  (∀ d : LowDatum D, ∀ q : PrimeIdeal D.F, ramifiedAt D.p D.L (refChar d) q → q ∈ S') ∧
  ∀ K ∈ classFields D, ∀ I : Ideal (𝓞 K), I ≠ ⊥ → ∃ J : Ideal (𝓞 K), J ≠ ⊥ ∧
    (∀ Q : Ideal (𝓞 K), Q.IsPrime → J ≤ Q → ∃ q ∈ S', ∀ x ∈ q.asIdeal,
      ∃ y ∈ Q, algebraMap (𝓞 K) K y = algebraMap D.F K (algebraMap (𝓞 D.F) D.F x)) ∧
    (I * J).IsPrincipal

def enlargedSet : Finset (PrimeIdeal D.F) := Classical.epsilon (IsEnlargedSet D)

def largePrimes (H : ℝ) (χ : PChar D.p D.F D.L) : Set (PrimeIdeal D.F) :=
  {q | q ∈ supportSet D.p D.L (enlargedSet D) χ ∧
    Real.exp (Real.log (Real.log H) ^ 8) < primeNorm q}

variable {D}

def IsFull (d : LowDatum D) (k : ℕ) (H : ℝ) (χ : PChar D.p D.F D.L)
    (θ : Gal(D.L/D.F) → Residue D d.lattice k) : Prop :=
  AddSubgroup.closure {m : Residue D d.lattice 1 × ZMod D.p | ∃ q ∈ largePrimes D H χ,
    ∃ g : Gal(D.L/D.F), m = extendedAction d g (inertiaLabel D d.lattice k θ χ q, 1)} = ⊤

def fullCount (d : LowDatum D) (H : ℝ) (χ : PChar D.p D.F D.L) : ℕ :=
  {θ | θ ∈ representatives D d.lattice 2 χ ∧
    (∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (θ g) = d.column g) ∧
    IsFull d 2 H χ θ}.ncard

variable (D)

def allowedCount (T : Set (SpaceP D.p D.n)) (χ : PChar D.p D.F D.L) : ℕ :=
  (representatives D T 1 χ).ncard

variable {D}

def K1 (d : LowDatum D) : IntermediateField D.F D.L :=
  IntermediateField.fixedField (Subgroup.closure
    {g | g ∈ (residualField D d.lattice).fixingSubgroup ∧
      (∀ x : Residue D d.lattice 2, residueAct D d.lattice 2 g x = x) ∧
      (refChar d).1 g = 1 ∧ refCocycle d g = 0 ∧
      ∀ y : D.L, y ^ D.p ∈ residualField D d.lattice →
        IsSUnitOver (enlargedSet D) (y ^ D.p) → g y = y})

def Kprime (d : LowDatum D) (m : ℕ) : IntermediateField D.F D.L :=
  IntermediateField.fixedField (Subgroup.closure
    {g | g ∈ (K1 d).fixingSubgroup ∧
      (∀ x : Residue D d.lattice (m + 3), residueAct D d.lattice (m + 3) g x = x) ∧
      ∀ z : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p, IsLocallyConstant z →
        (∀ g h, z (g * h) = z g + extendedAction d g (z h)) →
        (∀ q : PrimeIdeal D.F, q ∉ enlargedSet D →
          ∀ h ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), z h = 0) → z g = 0})

end Low

section Prefix

variable (D : Datum)

abbrev PrefixRingP (T : Set (SpaceP D.p D.n)) (t : ℕ) := Finset (Fin t) → Residue D T 1

def prefixActionP (T : Set (SpaceP D.p D.n)) {t : ℕ} (η : Fin t → Gal(D.L/D.F) → ZMod D.p)
    (g : Gal(D.L/D.F)) (f : PrefixRingP D T t) : PrefixRingP D T t :=
  fun J => ∑ I ∈ J.powerset, (∏ i ∈ I, η i g).val • residueAct D T 1 g (f (J \ I))

variable {D}

def PrefixProblemP (d : LowDatum D) {t : ℕ} (E : Set Gal(D.L/D.F))
    (P : Fin t → PrimeIdeal D.F × PrimeIdeal D.F) (η : Fin t → Gal(D.L/D.F) → ZMod D.p)
    (f : Gal(D.L/D.F) → PrefixRingP D d.lattice t) : Prop :=
  IsLocallyConstant f ∧
  (∀ g h, f (g * h) = f g + prefixActionP D d.lattice η g (f h)) ∧
  (∀ g, f g ∅ = d.column g) ∧
  (∀ g ∈ E, ∀ J : Finset (Fin t), J ≠ ∅ → f g J = 0) ∧
  (∀ q : PrimeIdeal D.F, q ∉ enlargedSet D → (∀ i, q ≠ (P i).1 ∧ q ≠ (P i).2) →
    ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), f g = 0) ∧
  ∀ i (J : Finset (Fin t)), J ≠ ∅ →
    f (selTau D (P i).1) J = 0 ∧ f (selTau D (P i).2) J = 0

def prefixFieldP (d : LowDatum D) {t : ℕ} (η : Fin t → Gal(D.L/D.F) → ZMod D.p)
    (f : Gal(D.L/D.F) → PrefixRingP D d.lattice t) : IntermediateField D.F D.L :=
  IntermediateField.fixedField (Subgroup.closure
    {g | g ∈ (residualField D d.lattice).fixingSubgroup ∧ (∀ i, η i g = 0) ∧ f g = 0})

end Prefix

section LamLevels

open B0198.Cohomology

structure LamPairing (X : DiscreteModule) extends Pairing X where
  lam : D →+ D
  lam_smul : ∀ (g : X.G) (a : D), lam (g • a) = g • lam a

variable {V : Type} {X : DiscreteModule} {Y : V → DiscreteModule}

def IsExactLamLevel (P : LamPairing X) (j : ℕ) : Prop :=
  ∀ x : P.D, P.lam^[j] x = 0 ↔ ∃ y : P.D, x = P.lam^[2] y

abbrev LamLocalConditions (r : ∀ v, Localization X (Y v)) (P : LamPairing X) :=
  LocalConditions r P.toPairing

variable {r : ∀ v, Localization X (Y v)} {P : LamPairing X}

structure LamLift (C : LamLocalConditions r P) (j : ℕ) (c : X.G → P.D) where
  u : X.G → P.D
  continuous : IsLocallyConstant u
  reduction : ∀ g, P.lam^[j] (u g) = c g
  crossed : ∀ g h, P.lam^[2] (P.differential u g h) = 0
  y : ∀ v, (Y v).G → P.D
  admissible : ∀ v, y v ∈ C.allowed v
  matchAt : ∀ v g, P.lam^[2] (u ((r v).res g) - y v g) = 0

variable {C : LamLocalConditions r P} {j : ℕ} {c : X.G → P.D}

def LamLift.pair (a : LamLift C j c) : RelativeCochain X Y :=
  (fun g h k => P.form (P.differential a.u g h) ((g * h) • a.u k),
   fun v g h => (r v).incl (P.form (a.u ((r v).res g) - a.y v g)
    ((r v).res g • a.u ((r v).res h))))

def lamPhase (F : RelativeGroup r →+ Circle) (C : LamLocalConditions r P) (j : ℕ)
    (c : X.G → P.D) : Circle := by
  classical
  exact if h : ∃ z : relativeCycles r, ∃ a : LamLift C j c, z.val = a.pair then
    F (QuotientAddGroup.mk h.choose) else 0

end LamLevels

end B0199.Moment
