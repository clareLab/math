module

public import SelbergDefinitions.Induction.ArchCasimir
public import SelbergDefinitions.Induction.ArchDiscrete
public import SelbergDefinitions.Induction.ArchTempered

@[expose] public section

noncomputable section
open MeasureTheory Measure Topology ENNReal Matrix Set Finset Filter
open scoped ContDiff ComplexConjugate NNReal
open Selberg.Automorphic Selberg.Automorphic.Measure Selberg.Automorphic.Arch
open Selberg.Induction.ArchModel

namespace Selberg.Induction.ArchInduced
section XiAndBlocks

def blockDim (A : List WeilBlock) : Fin A.length → ℕ :=
  fun r => (A.get r).dim

abbrev TwoIdx (A : List WeilBlock) := {r : Fin A.length // blockDim A r = 2}

abbrev OneIdx (A : List WeilBlock) := {r : Fin A.length // blockDim A r = 1}

def blockWeight (A : List WeilBlock) (r : Fin A.length) : ℕ :=
  match A.get r with
  | .two k _ => k
  | .one _ _ => 0

def blockSign (A : List WeilBlock) (r : Fin A.length) : Bool :=
  match A.get r with
  | .one _ e => e
  | .two _ _ => false

def twoWeight (A : List WeilBlock) (i : TwoIdx A) : ℕ := blockWeight A i.1

def castGL {a b : ℕ} (h : a = b) : GL (Fin a) ℝ ≃* GL (Fin b) ℝ where
  toFun g := h ▸ g
  invFun g := h.symm ▸ g
  left_inv g := by subst h; rfl
  right_inv g := by subst h; rfl
  map_mul' g₁ g₂ := by subst h; rfl

def leviTwo {A : List WeilBlock} (M : LeviG (blockDim A)) (i : TwoIdx A) : RealG 2 :=
  castGL i.2 (M i.1)

def leviOne {A : List WeilBlock} (M : LeviG (blockDim A)) (r : OneIdx A) : ℝ :=
  ((castGL r.2 (M r.1) : GL (Fin 1) ℝ) : Selberg.Automorphic.Measure.Mat 1) 0 0

end XiAndBlocks
section PolydiskModel

abbrev SignChoice (A : List WeilBlock) := TwoIdx A → Bool

abbrev PolyVar (A : List WeilBlock) := TwoIdx A → ℂ

structure SmoothLevi (A : List WeilBlock) where
  toFun : SignChoice A → PolyVar A → ℂ
  holo : ∀ s, DifferentiableOn ℂ (toFun s) (Metric.ball 0 1)
  smooth : ∀ s, ContDiffOn ℝ ∞ (toFun s) (Metric.closedBall 0 1)
  zero_out : ∀ s w, 1 < ‖w‖ → toFun s w = 0

def oneChar (A : List WeilBlock) (M : LeviG (blockDim A)) : ℂ :=
  ∏ r : OneIdx A, ((sgnR (leviOne M r) : ℂ) ^ (blockSign A r.1).toNat)

def posify2 (g : RealG 2) : RealG 2 :=
  if 0 < matDet g then g else g * epsGL

def flip2 (g : RealG 2) (b : Bool) : Bool :=
  if 0 < matDet g then b else !b

def epsSign2 (k : ℕ) (g : RealG 2) : ℂ :=
  if 0 < matDet g then 1 else (-1 : ℂ) ^ k

def diskDenB (b : Bool) (g : RealG 2) (w : ℂ) : ℂ :=
  if b then diskDenP g w else diskDenM g w

def diskMobB (b : Bool) (g : RealG 2) (w : ℂ) : ℂ :=
  if b then diskMobP g w else diskMobM g w

def sigmaValue (A : List WeilBlock) (M : LeviG (blockDim A)) (F : SmoothLevi A)
    (s : SignChoice A) (w : PolyVar A) : ℂ :=
    if ‖w‖ ≤ 1 then
      oneChar A M *
      (∏ i : TwoIdx A,
        ((|matDet (leviTwo M i)| ^ ((twoWeight A i : ℝ) / 2) : ℝ) : ℂ) *
        epsSign2 (twoWeight A i) (leviTwo M i) *
        ((diskDenB (s i) (posify2 (leviTwo M i)) (w i)) ^ (twoWeight A i))⁻¹) *
      F.toFun (fun i => flip2 (leviTwo M i) (s i))
        (fun i => diskMobB (s i) (posify2 (leviTwo M i)) (w i))
    else 0

end PolydiskModel
section InducedSpace
variable {n : ℕ}

abbrev MatFun (n : ℕ) := Fin n → Fin n → ℝ

open scoped Classical in
def extInd (A : List WeilBlock) (f : GL (Fin n) ℝ → SmoothLevi A) (s : SignChoice A)
    (p : MatFun n × PolyVar A) : ℂ :=
  if h : IsUnit (Matrix.of p.1) then (f h.unit).toFun s p.2 else 0

def IsSmoothInd (A : List WeilBlock) (f : GL (Fin n) ℝ → SmoothLevi A) : Prop :=
  ∀ s : SignChoice A,
    ContDiffOn ℝ ∞ (extInd A f s)
      (Selberg.Automorphic.Arch.unitSet n ×ˢ Metric.closedBall (0 : PolyVar A) 1)

end InducedSpace
section PrincipalSeriesEmbed
variable {n : ℕ}

def evalOne (A : List WeilBlock) (F : SmoothLevi A) : ℂ :=
  ∑ s : SignChoice A, F.toFun s (fun _ => 1)

def IsInducedValue (A : List WeilBlock) (hd : ∑ r, blockDim A r = n)
    (f : GL (Fin n) ℝ → ℂ) : Prop :=
  ∃ F : GL (Fin n) ℝ → SmoothLevi A, IsSmoothInd A F ∧
    (∀ (p : Psub (blockDim A) hd) (g : GL (Fin n) ℝ) (s : SignChoice A) (w : PolyVar A),
      (F ((p : GL (Fin n) ℝ) * g)).toFun s w =
        (Real.sqrt (modCharP hd p) : ℂ) * sigmaValue A (leviProj hd p) (F g) s w) ∧
    ∀ g, evalOne A (F g) = f g

end PrincipalSeriesEmbed
end Selberg.Induction.ArchInduced
