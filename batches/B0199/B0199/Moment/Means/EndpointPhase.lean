module

public import B0199.Moment.Means.BoxValue
public import B0198.Moment.Means.CirclePhase

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube B0198.Sums Finset
open B0199.Moment.Algebra (Cube cornerSet)
open scoped ComplexConjugate

variable {D : Datum} {d : LowDatum D} {m : ℕ}

def intCircle (p : ℕ) : ℤ →+ B0198.Cohomology.Circle where
  toFun n := (((n : ℚ) / p : ℚ) : B0198.Cohomology.Circle)
  map_zero' := by simp
  map_add' a b := by
    rw [Int.cast_add, add_div]
    exact AddCircle.coe_add (p := (1 : ℚ)) _ _

def zmodCircle (p : ℕ) [NeZero p] : ZMod p →+ B0198.Cohomology.Circle :=
  ZMod.lift p ⟨intCircle p, by
    show ((((p : ℤ) : ℚ) / p : ℚ) : B0198.Cohomology.Circle) = 0
    rw [Int.cast_natCast, div_self (Nat.cast_ne_zero.mpr (NeZero.ne p))]
    exact AddCircle.coe_period (p := (1 : ℚ))⟩

theorem zmodCircle_apply (p : ℕ) [NeZero p] (k : ZMod p) :
    zmodCircle p k = (((k.val : ℚ) / p : ℚ) : B0198.Cohomology.Circle) := by
  have e : k = ((k.val : ℤ) : ZMod p) := by simp
  conv_lhs => rw [e]
  unfold zmodCircle
  rw [ZMod.lift_coe]
  show ((((k.val : ℤ) : ℚ) / p : ℚ) : B0198.Cohomology.Circle) = _
  rw [Int.cast_natCast]

instance (D : Datum) : NeZero D.p := ⟨(Fact.out : D.p.Prime).ne_zero⟩

theorem box_eq_of_control (hcube : CubePhaseP) (hm : 3 ≤ m)
    (hsign : (-1 : ℤˣ) ^ m = levelSign D d.lattice) (fr : Shape D d m) (spec : fr.Specification)
    (u : (ZMod D.p)ˣ)
    (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle)
    (c : ZMod D.p) (hrel : Local.RelationErrorCharacter D u F₀)
    {x y : Points fr.prefixAxes} {a r : fr.axisA.carrier} {b s : fr.axisB.carrier}
    {t₀ t₁ : ActiveTuple m D.F} (h₀ : fr.tupleAt x a b = some t₀)
    (h₁ : fr.tupleAt y r s = some t₁) (hall : ∀ E, fr.SatisfiesFixed spec (cubeCorner t₀ t₁ E))
    (hne : ∀ v, t₀ v ≠ t₁ v) (K : ControlData D d m) (hK : fr.IsCubeControl spec t₀ t₁ K) :
    box (derivative fr.prefixAxes (specifiedPhase fr spec F₀ c) x y) a r b s =
      toComplex (zmodCircle D.p ((-1) ^ m * c * c₀ D u *
        (xiForm D d.lattice (m - 2) (K.ZA (selPhi D (t₁ (posB m)))) (fr.cubeZB spec) -
          xiForm D d.lattice (m - 2) (K.ZA (selPhi D (t₀ (posB m)))) (fr.cubeZB spec)))) := by
  rw [box_specifiedPhase (by omega) fr spec F₀ c h₀ h₁ hall,
    hcube D d m fr spec t₀ t₁ K u F₀ hm hsign hne hall hK hrel, ← zmodCircle_apply,
    ← map_zsmul, ← map_zsmul]
  congr 2
  rw [zsmul_eq_mul, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  push_cast
  ring

def endpointPhase (fr : Shape D d m) (spec : fr.Specification) (w : ZMod D.p)
    (Zf : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → Gal(D.L/D.F) →
      Xi D d.lattice (m - 2))
    (x y : Points fr.prefixAxes) (a : fr.axisA.carrier) (b : fr.axisB.carrier) : ℂ :=
  match padding D m fr.H fr.recordB b with
  | some q => toComplex (zmodCircle D.p
      (w * xiForm D d.lattice (m - 2) (Zf x y a (selPhi D q)) (fr.cubeZB spec)))
  | none => 0

theorem norm_endpointPhase_le (fr : Shape D d m) (spec : fr.Specification) (w : ZMod D.p)
    (Zf : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → Gal(D.L/D.F) →
      Xi D d.lattice (m - 2))
    (x y : Points fr.prefixAxes) (a : fr.axisA.carrier) (b : fr.axisB.carrier) :
    ‖endpointPhase fr spec w Zf x y a b‖ ≤ 1 := by
  unfold endpointPhase
  split
  · rw [norm_toComplex]
  · simp

theorem endpointPhase_of {fr : Shape D d m} {spec : fr.Specification} {w : ZMod D.p}
    {Zf : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → Gal(D.L/D.F) →
      Xi D d.lattice (m - 2)}
    {x y : Points fr.prefixAxes} {a : fr.axisA.carrier} {b : fr.axisB.carrier}
    {q : PrimeIdeal D.F} (h : padding D m fr.H fr.recordB b = some q) :
    endpointPhase fr spec w Zf x y a b = toComplex (zmodCircle D.p
      (w * xiForm D d.lattice (m - 2) (Zf x y a (selPhi D q)) (fr.cubeZB spec))) := by
  unfold endpointPhase
  rw [h]

theorem box_eq_endpointPhase (hcube : CubePhaseP) (hm : 3 ≤ m)
    (hsign : (-1 : ℤˣ) ^ m = levelSign D d.lattice) (fr : Shape D d m) (spec : fr.Specification)
    (u : (ZMod D.p)ˣ)
    (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle)
    (c : ZMod D.p) (hrel : Local.RelationErrorCharacter D u F₀)
    (Zf : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → Gal(D.L/D.F) →
      Xi D d.lattice (m - 2))
    (hξ : ∀ X Y, xiForm D d.lattice (m - 2) (X - Y) (fr.cubeZB spec) =
      xiForm D d.lattice (m - 2) X (fr.cubeZB spec) - xiForm D d.lattice (m - 2) Y (fr.cubeZB spec))
    {x y : Points fr.prefixAxes} {a r : fr.axisA.carrier} {b s : fr.axisB.carrier}
    {t₀ t₁ : ActiveTuple m D.F} (h₀ : fr.tupleAt x a b = some t₀)
    (h₁ : fr.tupleAt y r s = some t₁) (hall : ∀ E, fr.SatisfiesFixed spec (cubeCorner t₀ t₁ E))
    (hne : ∀ v, t₀ v ≠ t₁ v) (K : ControlData D d m) (hK : fr.IsCubeControl spec t₀ t₁ K)
    (hZA : ∀ g, K.ZA g = Zf x y r g - Zf x y a g) :
    box (derivative fr.prefixAxes (specifiedPhase fr spec F₀ c) x y) a r b s =
      endpointPhase fr spec ((-1) ^ m * c * c₀ D u) Zf x y a b *
        conj (endpointPhase fr spec ((-1) ^ m * c * c₀ D u) Zf x y r b) *
        conj (endpointPhase fr spec ((-1) ^ m * c * c₀ D u) Zf x y a s) *
        endpointPhase fr spec ((-1) ^ m * c * c₀ D u) Zf x y r s := by
  rw [box_eq_of_control hcube hm hsign fr spec u F₀ c hrel h₀ h₁ hall hne K hK, hZA, hZA, hξ, hξ]
  rw [tupleAt_eq_some_iff] at h₀ h₁
  rw [endpointPhase_of h₀.2.2, endpointPhase_of h₀.2.2, endpointPhase_of h₁.2.2,
    endpointPhase_of h₁.2.2]
  set w := (-1) ^ m * c * c₀ D u
  set A₁ := xiForm D d.lattice (m - 2) (Zf x y r (selPhi D (t₁ (posB m)))) (fr.cubeZB spec)
  set A₀ := xiForm D d.lattice (m - 2) (Zf x y a (selPhi D (t₁ (posB m)))) (fr.cubeZB spec)
  set B₁ := xiForm D d.lattice (m - 2) (Zf x y r (selPhi D (t₀ (posB m)))) (fr.cubeZB spec)
  set B₀ := xiForm D d.lattice (m - 2) (Zf x y a (selPhi D (t₀ (posB m)))) (fr.cubeZB spec)
  have e : w * (A₁ - A₀ - (B₁ - B₀)) = w * B₀ - w * B₁ - w * A₀ + w * A₁ := by ring
  rw [e, map_add, map_sub, map_sub, toComplex_eq_base, B0198.Moment.Means.toComplex_add,
    B0198.Moment.Means.toComplex_sub, B0198.Moment.Means.toComplex_sub]

end B0199.Moment.Means
