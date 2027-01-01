module

public import B0199.Moment.Defs
public import B0199.Moment.Algebra.Defs

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Finset
open B0199.Moment.Algebra (Cube cornerSet mobius NormalisedB topPairing QpModZp)

def toZModP (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) : ZMod p := by
  classical
  exact if h : ‖x‖ ≤ 1 then PadicInt.toZMod ⟨x, h⟩ else 0

def torsionValue (p : ℕ) [Fact p.Prime] (x : QpModZp p) : ZMod p :=
  toZModP p ((p : ℚ_[p]) * Quotient.out x)

section Residues

variable (D : Datum) (T : Set (SpaceP D.p D.n))

def residueLift {k : ℕ} (x : Residue D T k) : SpaceP D.p D.n :=
  ((Quotient.out x : Lat D T) : SpaceP D.p D.n)

def toResidue (k : ℕ) (x : SpaceP D.p D.n) : Residue D T k := by
  classical
  exact if h : x ∈ Lat D T then Submodule.Quotient.mk ⟨x, h⟩ else 0

def InLamPow (k : ℕ) (x : SpaceP D.p D.n) : Prop :=
  ∃ y ∈ Lat D T, x = (lam D ^ k) y

def latSub : AddSubgroup (SpaceP D.p D.n) := (Lat D T).toAddSubgroup

def scaledForm : LinearMap.BilinForm ℚ_[D.p] (SpaceP D.p D.n) := D.β ∘ₗ formScale D T

def residueForm (x y : Residue D T 1) : ZMod D.p :=
  toZModP D.p ((D.p : ℚ_[D.p]) *
    scaledForm D T (Ring.inverse (lam D) (residueLift D T x)) (residueLift D T y))

def prefixForm (t : ℕ) (X Y : PrefixRingP D T t) : ZMod D.p :=
  ∑ J : Finset (Fin t), (-1) ^ (univ \ J).card * residueForm D T (X J) (Y (univ \ J))

abbrev Xi (t : ℕ) := ZMod D.p × PrefixRingP D T t × ZMod D.p

def xiForm (t : ℕ) (X Y : Xi D T t) : ZMod D.p :=
  X.1 * Y.2.2 + Y.1 * X.2.2 + prefixForm D T t X.2.1 Y.2.1

end Residues

abbrev Position (m : ℕ) := Fin (m - 2) ⊕ Fin 2

def posA (m : ℕ) : Position m := .inr 0

def posB (m : ℕ) : Position m := .inr 1

def prefixPart {m : ℕ} (J : Finset (Position m)) : Finset (Fin (m - 2)) :=
  univ.filter fun i => Sum.inl i ∈ J

abbrev BoolVal (D : Datum) (m : ℕ) := Cube (Position m) → SpaceP D.p D.n

def boolResidue (D : Datum) (T : Set (SpaceP D.p D.n)) {m : ℕ} (X : BoolVal D m)
    (J : Finset (Position m)) : Residue D T 1 :=
  toResidue D T 1 ((Ring.inverse (lam D) ^ J.card) (mobius X J))

abbrev inertiaAt (D : Datum) (q : PrimeIdeal D.F) : Subgroup Gal(D.L/D.F) :=
  (primeAbove D.L q).inertia Gal(D.L/D.F)

structure CubeData (D : Datum) (d : LowDatum D) (m : ℕ) where
  inactive : Finset (PrimeIdeal D.F)
  cand : Position m → Bool → PrimeIdeal D.F
  γ : Position m → ZMod D.p
  label : Position m → Residue D d.lattice 1
  χ : Cube (Position m) → PChar D.p D.F D.L
  η : Position m → Gal(D.L/D.F) → ZMod D.p
  c : Cube (Position m) → Gal(D.L/D.F) → Residue D d.lattice (m - 1)
  three_le : 3 ≤ m
  parity : (-1 : ℤˣ) ^ m = levelSign D d.lattice
  char_eq : ∀ ε g, Multiplicative.toAdd ((χ ε).1 g) =
    Multiplicative.toAdd ((χ fun _ => false).1 g) + ∑ s ∈ cornerSet ε, η s g
  cand_injective : Function.Injective fun x : Position m × Bool => cand x.1 x.2
  cand_not_enlarged : ∀ s ν, cand s ν ∉ enlargedSet D
  cand_not_bad : ∀ s ν, cand s ν ∉ D.S
  cand_not_inactive : ∀ s ν, cand s ν ∉ inactive
  inactive_not_enlarged : ∀ q ∈ inactive, q ∉ enlargedSet D
  cand_coprime : ∀ s ν, (D.p : 𝓞 D.F) ∉ (cand s ν).asIdeal
  cand_norm : ∀ s ν, Ideal.absNorm (cand s ν).asIdeal ≡ 1 [MOD D.p]
  cand_split : ∀ s ν, ∀ g ∈ decomposition D.L (.inl (cand s ν)), g ∈ (Kprime d m).fixingSubgroup
  γ_ne : ∀ s, γ s ≠ 0
  η_other : ∀ s s' ν, s ≠ s' → ∀ g ∈ decomposition D.L (.inl (cand s ν)), η s' g = 0
  base_inertia : ∀ s ν, Multiplicative.toAdd ((χ fun _ => false).1 (selTau D (cand s ν))) =
    if ν then 0 else γ s
  η_inertia : ∀ s ν, η s (selTau D (cand s ν)) = if ν then γ s else -γ s
  c_mem : ∀ ε, c ε ∈ representatives D d.lattice (m - 1) (χ ε)
  c_column : ∀ ε g, residueMap D d.lattice (show 1 ≤ m - 1 by omega) (c ε g) = d.column g
  c_tame : ∀ s ε ε', c ε (selTau D (cand s (ε s))) = c ε' (selTau D (cand s (ε' s)))
  label_value : ∀ s ε, ∃ y z : Lat D d.lattice,
    (z : SpaceP D.p D.n) = (D.Z ^ (γ s).val - 1) (y : SpaceP D.p D.n) ∧
    residueMap D d.lattice (show 2 ≤ m - 1 by omega) (c ε (selTau D (cand s (ε s)))) =
      Submodule.Quotient.mk z ∧ label s = Submodule.Quotient.mk y
  prefix_label : ∀ i, label (.inl i) = 0
  label_pairing : residueForm D d.lattice (label (.inr 0)) (label (.inr 1)) ≠ 0

variable {D : Datum} {d : LowDatum D} {m : ℕ}

namespace CubeData

variable (Q : CubeData D d m)

def base : PChar D.p D.F D.L := Q.χ fun _ => false

def prefixDifferences : Fin (m - 2) → Gal(D.L/D.F) → ZMod D.p := fun i => Q.η (.inl i)

def prefixPairs : Fin (m - 2) → PrimeIdeal D.F × PrimeIdeal D.F :=
  fun i => (Q.cand (.inl i) false, Q.cand (.inl i) true)

def prefixAct (g : Gal(D.L/D.F)) (f : PrefixRingP D d.lattice (m - 2)) :
    PrefixRingP D d.lattice (m - 2) :=
  prefixActionP D d.lattice Q.prefixDifferences g f

def zA : Xi D d.lattice (m - 2) :=
  (0, Pi.single ∅ ((Q.γ (posA m)).val • Q.label (posA m)), -Q.γ (posA m))

def zB : Xi D d.lattice (m - 2) :=
  (0, Pi.single ∅ ((Q.γ (posB m)).val • Q.label (posB m)), -Q.γ (posB m))

def cubeAction (g : Gal(D.L/D.F)) (X : BoolVal D m) : BoolVal D m :=
  fun ε => twistP D.p D.ρ D.Z (Q.χ ε).1 g (X ε)

def firstEnd (ν : Bool) : PrimeIdeal D.F := Q.cand (posA m) ν

def secondEnd (ν : Bool) : PrimeIdeal D.F := Q.cand (posB m) ν

end CubeData

inductive PlaceKind where
  | alpha
  | delta
  | gamma
  | firstEnd (ν : Bool)
  | secondEnd (ν : Bool)
  deriving DecidableEq

def IsPlaceOf (Q : CubeData D d m) (kind : PlaceKind) (v : Place D.F) : Prop :=
  match kind with
  | .alpha => IsOld (enlargedSet D) v ∨ ∃ q ∈ Q.inactive, v = .inl q
  | .delta => ∃ q, v = .inl q ∧ q ∉ enlargedSet D ∧ q ∉ D.S ∧ (D.p : 𝓞 D.F) ∉ q.asIdeal ∧
      q ∉ Q.inactive ∧ ∀ s ν, q ≠ Q.cand s ν
  | .gamma => ∃ i ν, v = .inl (Q.cand (.inl i) ν)
  | .firstEnd ν => v = .inl (Q.cand (posA m) ν)
  | .secondEnd ν => v = .inl (Q.cand (posB m) ν)

structure ControlData (D : Datum) (d : LowDatum D) (m : ℕ) where
  F : Gal(D.L/D.F) → PrefixRingP D d.lattice (m - 2)
  Y : Gal(D.L/D.F) → PrefixRingP D d.lattice (m - 2)
  Z : Gal(D.L/D.F) → PrefixRingP D d.lattice (m - 2)
  mixed : Gal(D.L/D.F) → PrefixRingP D d.lattice (m - 2)
  α : Gal(D.L/D.F) → ZMod D.p
  α' : Gal(D.L/D.F) → ZMod D.p
  u : Gal(D.L/D.F) → ZMod D.p
  v' : Gal(D.L/D.F) → ZMod D.p

namespace ControlData

variable (K : ControlData D d m)

def ZA (g : Gal(D.L/D.F)) : Xi D d.lattice (m - 2) :=
  (K.α g, K.Y g - (K.u g).val • K.F g, -K.u g)

def ZB (g : Gal(D.L/D.F)) : Xi D d.lattice (m - 2) :=
  (K.α' g, K.Z g - (K.v' g).val • K.F g, -K.v' g)

def coeff (g : Gal(D.L/D.F)) (J : Finset (Position m)) : Residue D d.lattice 1 :=
  if posA m ∈ J then
    (if posB m ∈ J then K.mixed g (prefixPart J) else K.Y g (prefixPart J))
  else if posB m ∈ J then K.Z g (prefixPart J) else K.F g (prefixPart J)

end ControlData

def ControlLaws (Q : CubeData D d m) (K : ControlData D d m) : Prop :=
  ∀ g h, K.u (g * h) = K.u g + K.u h ∧ K.v' (g * h) = K.v' g + K.v' h ∧
    K.Y (g * h) = K.Y g + Q.prefixAct g (K.Y h) + (K.u g).val • Q.prefixAct g (K.F h) ∧
    K.Z (g * h) = K.Z g + Q.prefixAct g (K.Z h) + (K.v' g).val • Q.prefixAct g (K.F h) ∧
    K.α (g * h) = K.α g + cyclotomicModP D g * K.α h -
      prefixForm D d.lattice (m - 2) (K.F g)
        (Q.prefixAct g (K.Y h) - (K.u h).val • Q.prefixAct g (K.F h)) +
      (2 : ZMod D.p)⁻¹ * K.u h * prefixForm D d.lattice (m - 2) (K.F g) (K.F g) ∧
    K.α' (g * h) = K.α' g + cyclotomicModP D g * K.α' h -
      prefixForm D d.lattice (m - 2) (K.F g)
        (Q.prefixAct g (K.Z h) - (K.v' h).val • Q.prefixAct g (K.F h)) +
      (2 : ZMod D.p)⁻¹ * K.v' h * prefixForm D d.lattice (m - 2) (K.F g) (K.F g)

def IsControlP (Q : CubeData D d m) (E : Set Gal(D.L/D.F)) (K : ControlData D d m) : Prop :=
  PrefixProblemP d E Q.prefixPairs Q.prefixDifferences K.F ∧ ControlLaws Q K ∧
  (∀ g, K.u g = Q.η (posA m) g ∧ K.v' g = Q.η (posB m) g) ∧
  IsLocallyConstant K.α ∧ IsLocallyConstant K.α' ∧ IsLocallyConstant K.Y ∧
  IsLocallyConstant K.Z ∧
  (∀ g ∈ E, K.ZA g = 0 ∧ K.ZB g = 0) ∧
  (∀ v : Place D.F, (IsOld (enlargedSet D) v ∨ (∃ q ∈ Q.inactive, v = .inl q) ∨
      ∃ i ν, v = .inl (Q.cand (.inl i) ν)) →
    ∀ g ∈ decomposition D.L v, K.ZA g = 0 ∧ K.ZB g = 0) ∧
  (∀ q, q ∉ enlargedSet D → (∀ ν, q ≠ Q.cand (posA m) ν) → ∀ k ∈ inertiaAt D q, K.ZA k = 0) ∧
  (∀ q, q ∉ enlargedSet D → (∀ ν, q ≠ Q.cand (posB m) ν) → ∀ k ∈ inertiaAt D q, K.ZB k = 0) ∧
  (∀ ν, K.ZA (selTau D (Q.cand (posA m) ν)) = if ν then Q.zA else -Q.zA) ∧
  ∀ ν, K.ZB (selTau D (Q.cand (posB m) ν)) = if ν then Q.zB else -Q.zB

def IsGlobalLift (Q : CubeData D d m) (K : ControlData D d m) (C : Gal(D.L/D.F) → BoolVal D m) :
    Prop :=
  IsLocallyConstant C ∧ (∀ g, NormalisedB D.Z (latSub D d.lattice) (C g)) ∧
  (∀ g ε, toResidue D d.lattice (m - 1) (C g ε) = Q.c ε g) ∧
  (∀ g, mobius (C g) univ = 0) ∧
  (∀ g s, s ≠ posA m → s ≠ posB m → mobius (C g) (univ.erase s) = 0) ∧
  ∃ M : IntermediateField D.F D.L, FiniteDimensional D.F M ∧ IsGalois D.F M ∧
    (∀ g, ∀ k ∈ M.fixingSubgroup, C (g * k) = C g ∧ K.ZA (g * k) = K.ZA g ∧
      K.ZB (g * k) = K.ZB g ∧ ∀ ε, Q.c ε (g * k) = Q.c ε g) ∧
    (∀ ε, ∀ k ∈ M.fixingSubgroup, ∀ x ∈ Lat D d.lattice,
      InLamPow D d.lattice (m + 1) (twistP D.p D.ρ D.Z (Q.χ ε).1 k x - x)) ∧
    ∀ q, q ∉ enlargedSet D → q ∉ Q.inactive → (∀ s ν, q ≠ Q.cand s ν) →
      inertiaAt D q ≤ M.fixingSubgroup

def ValueHyp (Q : CubeData D d m) (C : Gal(D.L/D.F) → BoolVal D m) (K : ControlData D d m) :
    Prop :=
  (∀ g J, boolResidue D d.lattice (C g) J = K.coeff g J) ∧
  (∀ g h, K.F (g * h) = K.F g + Q.prefixAct g (K.F h)) ∧ ControlLaws Q K ∧
  ∀ g, K.u g = Q.η (posA m) g ∧ K.v' g = Q.η (posB m) g

def ColourHyp (K : ControlData D d m) (v : Place D.F) (kind : PlaceKind) : Prop :=
  match kind with
  | .alpha => ∀ g ∈ decomposition D.L v, K.ZA g = 0 ∧ K.ZB g = 0
  | .gamma => ∀ g ∈ decomposition D.L v, K.ZA g = 0 ∧ K.ZB g = 0
  | .delta => True
  | .firstEnd _=> ∀ g ∈ decomposition D.L v, K.F g = 0
  | .secondEnd _ => (∀ g ∈ decomposition D.L v, K.F g = 0) ∧
      ∀ q, v = .inl q → ∀ k ∈ inertiaAt D q, K.α k = 0

def TableHyp (Q : CubeData D d m) (v : Place D.F) (kind : PlaceKind) : Prop :=
  match kind with
  | .alpha => (∀ s, ∀ g ∈ decomposition D.L v, Q.η s g = 0) ∧
      ∀ ε ε', ∀ g ∈ decomposition D.L v, Q.c ε g = Q.c ε' g
  | .delta => ∀ q, v = .inl q → ∀ k ∈ inertiaAt D q, Q.base.1 k = 1 ∧ ∀ s, Q.η s k = 0
  | _ => True

def IsNormalisedLocalInterpolant (Q : CubeData D d m) (v : Place D.F)
    (Cl : decomposition D.L v → BoolVal D m) : Prop :=
  IsLocallyConstant Cl ∧ (∀ g, NormalisedB D.Z (latSub D d.lattice) (Cl g)) ∧
  (∀ g h ε, InLamPow D d.lattice (m + 1)
    (Cl (g * h) ε - Cl g ε - twistP D.p D.ρ D.Z (Q.χ ε).1 g (Cl h ε))) ∧
  (∀ ε, (fun g => toResidue D d.lattice (m + 1) (Cl g ε)) ∈
    localAllowed D d.lattice (m + 1) (Q.χ ε) v) ∧
  ∀ g ε, toResidue D d.lattice (m - 1) (Cl g ε) = Q.c ε g

def c₁ (D : Datum) : ZMod D.p := 1

def c₀ (D : Datum) (c : (ZMod D.p)ˣ) : ZMod D.p := -2 * c₁ D * c

def endSign (p : ℕ) (ν : Bool) : ZMod p := if ν then 1 else -1

def cochainValue {p : ℕ} {M : Type} (β : M → M → ZMod p) (f₀ f₁ Y₀ Y₁ Z₀ : M)
    (α₀ u₀ v₀ v₁ : ZMod p) : ZMod p :=
  -β Z₀ Y₁ - 2 * α₀ * v₁ - β Y₀ f₀ * v₁ - β Y₀ f₁ * (v₀ + v₁) + β Y₁ f₀ * (v₀ + v₁) -
    β Z₀ f₁ * u₀ + β f₀ f₀ * u₀ * v₁ + β f₀ f₁ * u₀ * (v₀ + v₁)

def cochainH (Q : CubeData D d m) (K : ControlData D d m) (g h : Gal(D.L/D.F)) : ZMod D.p :=
  cochainValue (prefixForm D d.lattice (m - 2)) (K.F g) (Q.prefixAct g (K.F h)) (K.Y g)
    (Q.prefixAct g (K.Y h)) (K.Z g) (K.α g) (K.u g) (K.v' g) (K.v' h)

def JvValue (Q : CubeData D d m) (K : ControlData D d m) (C : Gal(D.L/D.F) → BoolVal D m)
    (v : Place D.F) (Cl : decomposition D.L v → BoolVal D m) (g h : decomposition D.L v) :
    ZMod D.p :=
  torsionValue D.p (topPairing (scaledForm D d.lattice) D.Z m (fun ε => C g ε - Cl g ε)
      (Q.cubeAction g (C h))) -
    c₁ D * (cochainH Q K g h + prefixForm D d.lattice (m - 2) (K.mixed g) (Q.prefixAct g (K.F h)))

def rootPow (D : Datum) (a : ZMod D.p) : Additive (rootsOfUnity D.p D.L) := by
  classical
  exact if h : zetaL D ^ D.p = 1 then
    Additive.ofMul ⟨zetaL D ^ a.val, by
      rw [mem_rootsOfUnity, ← pow_mul, mul_comm, pow_mul, h, one_pow]⟩
  else 0

def Jv (Q : CubeData D d m) (K : ControlData D d m) (C : Gal(D.L/D.F) → BoolVal D m)
    (v : Place D.F) (Cl : decomposition D.L v → BoolVal D m) (g h : decomposition D.L v) :
    Additive (rootsOfUnity D.p D.L) :=
  rootPow D (JvValue Q K C v Cl g h)

def JvUnits (Q : CubeData D d m) (K : ControlData D d m) (C : Gal(D.L/D.F) → BoolVal D m)
    (v : Place D.F) (Cl : decomposition D.L v → BoolVal D m) (g h : decomposition D.L v) :
    Additive D.Lˣ :=
  Additive.ofMul ((Additive.toMul (Jv Q K C v Cl g h) : rootsOfUnity D.p D.L) : D.Lˣ)

end B0199.Moment.Cube
