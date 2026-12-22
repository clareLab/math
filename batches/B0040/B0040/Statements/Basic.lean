module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.GroupTheory.PresentedGroup

@[expose] public section

namespace B0040

open scoped commutatorElement

abbrev Word (n : ℕ) := List (Fin n × Bool)

structure FinPres where
  n : ℕ
  rels : List (Word n)

namespace FinPres

def relSet (P : FinPres) : Set (FreeGroup (Fin P.n)) :=
  {r | ∃ u ∈ P.rels, r = FreeGroup.mk u}

abbrev Grp (P : FinPres) := PresentedGroup P.relSet

def word (P : FinPres) (w : Word P.n) : P.Grp :=
  PresentedGroup.mk _ (FreeGroup.mk w)

def size (P : FinPres) (w : Word P.n) : ℕ :=
  1 + P.n + P.rels.length + (P.rels.map List.length).sum + w.length

end FinPres

def SurvivesFin {G : Type*} [Group G] (g : G) : Prop :=
  ∃ (F : Type) (_ : Group F) (_ : Finite F) (φ : G →* F), φ g ≠ 1

structure LinSys (q : ℕ) where
  V : Type
  R : Type
  [fV : Fintype V]
  [dV : DecidableEq V]
  [fR : Fintype R]
  [dR : DecidableEq R]
  row : R → List (V × ZMod q)
  rhs : R → ZMod q
  nodup : ∀ r, ((row r).map Prod.fst).Nodup
  ne_zero : ∀ r, ∀ x ∈ row r, x.2 ≠ 0

attribute [instance] LinSys.fV LinSys.dV LinSys.fR LinSys.dR

def normRow {V : Type} [DecidableEq V] {q : ℕ} (l : List (V × ZMod q)) : List (V × ZMod q) :=
  ((l.map Prod.fst).dedup.map fun v => (v, ((l.filter fun x => x.1 = v).map Prod.snd).sum)).filter
    fun x => x.2 ≠ 0

theorem nodup_normRow {V : Type} [DecidableEq V] {q : ℕ} (l : List (V × ZMod q)) :
    ((normRow l).map Prod.fst).Nodup := by
  refine List.Nodup.sublist (List.Sublist.map Prod.fst List.filter_sublist) ?_
  simpa [Function.comp_def] using List.nodup_dedup (l.map Prod.fst)

theorem ne_zero_normRow {V : Type} [DecidableEq V] {q : ℕ} (l : List (V × ZMod q)) :
    ∀ x ∈ normRow l, x.2 ≠ 0 := by
  intro x hx
  simpa using (List.mem_filter.mp hx).2

def LinSys.ofRaw {q : ℕ} (V R : Type) [Fintype V] [DecidableEq V] [Fintype R] [DecidableEq R]
    (raw : R → List (V × ZMod q)) (rhs : R → ZMod q) : LinSys q where
  V := V
  R := R
  row r := normRow (raw r)
  rhs := rhs
  nodup r := nodup_normRow (raw r)
  ne_zero r := ne_zero_normRow (raw r)

namespace LinSys

variable {q : ℕ} (S : LinSys q)

def rowProd {H : Type*} [Monoid H] (X : S.V → H) (r : S.R) : H :=
  ((S.row r).map fun x => X x.1 ^ x.2.val).prod

structure IsSol {H : Type*} [Group H] (X : S.V → H) (j : H) : Prop where
  pow_X : ∀ v, X v ^ q = 1
  pow_j : j ^ q = 1
  comm_j : ∀ v, Commute (X v) j
  comm_row : ∀ r, ∀ x ∈ S.row r, ∀ y ∈ S.row r, Commute (X x.1) (X y.1)
  prod_row : ∀ r, S.rowProd X r = j ^ (S.rhs r).val

def rels : Set (FreeGroup (Option S.V)) :=
  Set.range (fun v : S.V => (FreeGroup.of (some v) : FreeGroup (Option S.V)) ^ q) ∪
    {(FreeGroup.of none : FreeGroup (Option S.V)) ^ q} ∪
    Set.range (fun v : S.V =>
      ⁅(FreeGroup.of (some v) : FreeGroup (Option S.V)), FreeGroup.of none⁆) ∪
    {g | ∃ r, ∃ a ∈ S.row r, ∃ b ∈ S.row r,
      g = ⁅(FreeGroup.of (some a.1) : FreeGroup (Option S.V)), FreeGroup.of (some b.1)⁆} ∪
    Set.range (fun r => S.rowProd (fun v => (FreeGroup.of (some v) : FreeGroup (Option S.V))) r *
      ((FreeGroup.of none : FreeGroup (Option S.V)) ^ (S.rhs r).val)⁻¹)

abbrev Γ := PresentedGroup S.rels

def J : S.Γ := PresentedGroup.of none

def coeff (r : S.R) (v : S.V) : ℤ :=
  (((S.row r).filter fun x => x.1 = v).map fun x => (x.2.val : ℤ)).sum

noncomputable def denseA : Matrix (Fin (Fintype.card S.R)) (Fin (Fintype.card S.V)) ℤ :=
  Matrix.of fun i j => S.coeff ((Fintype.equivFin S.R).symm i) ((Fintype.equivFin S.V).symm j)

noncomputable def denseB : Fin (Fintype.card S.R) → ℤ :=
  fun i => ((S.rhs ((Fintype.equivFin S.R).symm i)).val : ℤ)

end LinSys

noncomputable def ω (q : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / q)

theorem star_ω_mul_ω (q : ℕ) : star (ω q) * ω q = 1 := by
  rw [← starRingEnd_apply, ω, ← Complex.exp_conj, ← Complex.exp_add]
  convert Complex.exp_zero
  simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_natCast]
  ring

noncomputable def ωU (q : ℕ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : unitary (H →L[ℂ] H) :=
  ⟨ω q • 1, Unitary.smul_mem_of_mem
    (Unitary.mem_iff.mpr ⟨star_ω_mul_ω q, (mul_comm _ _).trans (star_ω_mul_ω q)⟩) (one_mem _)⟩

def LinSys.HasOpSol {q : ℕ} (S : LinSys q) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (_ : Nontrivial H) (X : S.V → unitary (H →L[ℂ] H)), S.IsSol X (ωU q H)

def LinSys.HasFinOpSol {q : ℕ} (S : LinSys q) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (_ : FiniteDimensional ℂ H) (_ : Nontrivial H) (X : S.V → unitary (H →L[ℂ] H)),
    S.IsSol X (ωU q H)

namespace IntSys

def rels (m : ℕ) {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ) (b : Fin k → ℤ) :
    Set (FreeGroup (Option (Fin n))) :=
  {(FreeGroup.of none : FreeGroup (Option (Fin n))) ^ m} ∪
    Set.range (fun j : Fin n => (FreeGroup.of (some j) : FreeGroup (Option (Fin n))) ^ m) ∪
    Set.range (fun j : Fin n =>
      ⁅(FreeGroup.of (some j) : FreeGroup (Option (Fin n))), FreeGroup.of none⁆) ∪
    {g | ∃ i j l, A i j ≠ 0 ∧ A i l ≠ 0 ∧
      g = ⁅(FreeGroup.of (some j) : FreeGroup (Option (Fin n))), FreeGroup.of (some l)⁆} ∪
    Set.range (fun i : Fin k =>
      ((List.finRange n).map fun j => (FreeGroup.of (some j) : FreeGroup (Option (Fin n))) ^
        A i j).prod * ((FreeGroup.of none : FreeGroup (Option (Fin n))) ^ b i)⁻¹)

abbrev Γ (m : ℕ) {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ) (b : Fin k → ℤ) :=
  PresentedGroup (rels m A b)

def J (m : ℕ) {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ) (b : Fin k → ℤ) : Γ m A b :=
  PresentedGroup.of none

end IntSys

inductive LinCons (V : Type) (m : ℕ) where
  | zero (x : V)
  | tri (x y z : V) (c : ZMod m)

namespace LinCons

variable {V : Type} {m : ℕ}

def Holds {G : Type*} [Group G] (X : V → G) (j : G) : LinCons V m → Prop
  | zero x => X x = 1
  | tri x y z c => Commute (X x) (X y) ∧ Commute (X y) (X z) ∧ Commute (X x) (X z) ∧
      X x * X y * X z = j ^ c.val

def coeff [DecidableEq V] : LinCons V m → V → ℤ
  | zero x, v => if x = v then 1 else 0
  | tri x y z _, v =>
      (if x = v then 1 else 0) + (if y = v then 1 else 0) + (if z = v then 1 else 0)

def rhs : LinCons V m → ℤ
  | zero _ => 0
  | tri _ _ _ c => c.val

end LinCons

structure LinList (m : ℕ) where
  V : Type
  [fV : Fintype V]
  [dV : DecidableEq V]
  cons : List (LinCons V m)

attribute [instance] LinList.fV LinList.dV

namespace LinList

variable {m : ℕ} (L : LinList m)

def IsOpSol {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (X : L.V → unitary (H →L[ℂ] H)) : Prop :=
  (∀ v, X v ^ m = 1) ∧ ∀ c ∈ L.cons, c.Holds X (ωU m H)

def HasOpSol : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (_ : Nontrivial H) (X : L.V → unitary (H →L[ℂ] H)), L.IsOpSol X

def HasFinOpSol : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (_ : FiniteDimensional ℂ H) (_ : Nontrivial H) (X : L.V → unitary (H →L[ℂ] H)),
    L.IsOpSol X

noncomputable def denseA : Matrix (Fin L.cons.length) (Fin (Fintype.card L.V)) ℤ :=
  Matrix.of fun i j => L.cons[i].coeff ((Fintype.equivFin L.V).symm j)

def denseB : Fin L.cons.length → ℤ := fun i => L.cons[i].rhs

end LinList

end B0040
