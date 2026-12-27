module

public import B0165.Information.Independence
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace B0165

open Finset

noncomputable section

abbrev BinaryPlane : Type := ZMod 2 × ZMod 2

abbrev TriplePoint : Type := {p : BinaryPlane // p.1 * p.2 = 0}

def lineDirection (p : BinaryPlane) (b : Bool) : BinaryPlane :=
  if b then (if p = (0, 1) then (0, 1) else (1, 0))
  else (if p = (1, 0) then (1, 1) else if p = (0, 1) then (1, 1) else (0, 1))

def OnPlaneLine (p : BinaryPlane) (b : Bool) (v : BinaryPlane) : Prop :=
  v = p ∨ v = p + lineDirection p b

instance (p : BinaryPlane) (b : Bool) : DecidablePred (OnPlaneLine p b) :=
  fun v => by unfold OnPlaneLine; infer_instance

theorem card_triplePoint : Fintype.card TriplePoint = 3 := by decide

theorem onPlaneLine_self (p : BinaryPlane) (b : Bool) : OnPlaneLine p b p := Or.inl rfl

theorem onPlaneLine_mem : ∀ (p : TriplePoint) (b : Bool) (v : BinaryPlane),
    OnPlaneLine p.1 b v → v.1 * v.2 = 0 := by decide

theorem planeLine_unique : ∀ (p p' : TriplePoint) (b' : Bool), OnPlaneLine p'.1 b' p.1 →
    (univ.filter fun b : Bool => ∀ v, OnPlaneLine p.1 b v ↔ OnPlaneLine p'.1 b' v).card = 1 := by
  decide

theorem lineDirection_spans : ∀ (p : TriplePoint) (b : Bool) (u : BinaryPlane),
    ∃ α β : ZMod 2, u = α • lineDirection p.1 b + β • lineDirection p.1 (!b) := by decide

theorem lineDirection_independent : ∀ (p : TriplePoint) (b : Bool) (α β : ZMod 2),
    α • lineDirection p.1 b + β • lineDirection p.1 (!b) = 0 → α = 0 ∧ β = 0 := by decide

theorem onPlaneLine_iff : ∀ (p : TriplePoint) (b : Bool) (v : BinaryPlane),
    OnPlaneLine p.1 b v ↔ ∃ α : ZMod 2, v = p.1 + α • lineDirection p.1 b := by decide

variable {k : ℕ}

abbrev AffineSpace (k : ℕ) : Type := Fin (k + k) → ZMod 2

def planePart (j : Fin k) (v : AffineSpace k) : BinaryPlane :=
  (v (Fin.castAdd k j), v (Fin.natAdd k j))

def planeVector (j : Fin k) (u : BinaryPlane) : AffineSpace k :=
  fun i => if i = Fin.castAdd k j then u.1 else if i = Fin.natAdd k j then u.2 else 0

theorem castAdd_ne_natAdd (i j : Fin k) : Fin.castAdd k i ≠ Fin.natAdd k j := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

theorem planePart_planeVector (i j : Fin k) (u : BinaryPlane) :
    planePart j (planeVector i u) = if i = j then u else 0 := by
  by_cases hij : i = j
  · subst hij
    have h := (castAdd_ne_natAdd i i).symm
    rw [ite_eq_left rfl]
    unfold planePart planeVector
    rw [ite_eq_left rfl, ite_eq_right h, ite_eq_left rfl]
  · have h1 : Fin.castAdd k j ≠ Fin.castAdd k i := fun h => hij (Fin.castAdd_inj.1 h).symm
    have h2 : Fin.natAdd k j ≠ Fin.natAdd k i := fun h => hij ((Fin.natAdd_inj k).1 h).symm
    have h3 : Fin.castAdd k j ≠ Fin.natAdd k i := castAdd_ne_natAdd j i
    have h4 : Fin.natAdd k j ≠ Fin.castAdd k i := (castAdd_ne_natAdd i j).symm
    rw [ite_eq_right hij]
    unfold planePart planeVector
    rw [ite_eq_right h1, ite_eq_right h3, ite_eq_right h4, ite_eq_right h2]
    rfl

theorem planePart_add (j : Fin k) (v w : AffineSpace k) :
    planePart j (v + w) = planePart j v + planePart j w := rfl

theorem planePart_smul (j : Fin k) (α : ZMod 2) (v : AffineSpace k) :
    planePart j (α • v) = α • planePart j v := rfl

theorem planePart_sum (j : Fin k) {ι : Type} (s : Finset ι) (f : ι → AffineSpace k) :
    planePart j (∑ i ∈ s, f i) = ∑ i ∈ s, planePart j (f i) := by
  unfold planePart
  refine Prod.ext ?_ ?_ <;> simp only [Finset.sum_apply, Prod.fst_sum, Prod.snd_sum]

theorem planePart_sum_planeVector (j : Fin k) (u : Fin k → BinaryPlane) :
    planePart j (∑ i, planeVector i (u i)) = u j := by
  rw [planePart_sum]
  simp only [planePart_planeVector]
  rw [sum_ite_eq']
  simp

theorem eq_of_planePart (v w : AffineSpace k) (h : ∀ j, planePart j v = planePart j w) :
    v = w := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact congrArg Prod.fst (h j)
  · exact congrArg Prod.snd (h j)

theorem sum_planeVector_planePart (v : AffineSpace k) :
    ∑ j, planeVector j (planePart j v) = v :=
  eq_of_planePart _ _ fun j => planePart_sum_planeVector j _

def basePoint (τ : Fin k → TriplePoint) : AffineSpace k := ∑ j, planeVector j (τ j).1

theorem planePart_basePoint (τ : Fin k → TriplePoint) (j : Fin k) :
    planePart j (basePoint τ) = (τ j).1 := planePart_sum_planeVector j _

theorem basePoint_injective : Function.Injective (basePoint (k := k)) := by
  intro τ τ' h
  funext j
  apply Subtype.ext
  rw [← planePart_basePoint τ j, ← planePart_basePoint τ' j, h]

def directionA (τ : Fin k → TriplePoint) (c : Fin k → Bool) (j : Fin k) : AffineSpace k :=
  planeVector j (lineDirection (τ j).1 (c j))

def directionB (τ : Fin k → TriplePoint) (c : Fin k → Bool) (j : Fin k) : AffineSpace k :=
  planeVector j (lineDirection (τ j).1 (!c j))

def spanSet (P : Fin k → AffineSpace k) : Finset (AffineSpace k) :=
  univ.image fun w : Fin k → ZMod 2 => ∑ j, w j • P j

def planeFlat (τ : Fin k → TriplePoint) (c : Fin k → Bool) : Finset (AffineSpace k) :=
  translate (basePoint τ) (spanSet (directionA τ c))

theorem planePart_directionA_sum (τ : Fin k → TriplePoint) (c : Fin k → Bool)
    (w : Fin k → ZMod 2) (j : Fin k) :
    planePart j (∑ i, w i • directionA τ c i) = w j • lineDirection (τ j).1 (c j) := by
  rw [planePart_sum]
  simp only [planePart_smul, directionA, planePart_planeVector, smul_ite, smul_zero]
  rw [sum_ite_eq']
  simp

theorem mem_planeFlat (τ : Fin k → TriplePoint) (c : Fin k → Bool) (v : AffineSpace k) :
    v ∈ planeFlat τ c ↔ ∀ j, OnPlaneLine (τ j).1 (c j) (planePart j v) := by
  unfold planeFlat translate spanSet
  simp only [mem_image, mem_univ, true_and, exists_exists_eq_and]
  constructor
  · rintro ⟨w, rfl⟩ j
    rw [onPlaneLine_iff, planePart_add, planePart_basePoint, planePart_directionA_sum]
    exact ⟨w j, rfl⟩
  · intro h
    choose α hα using fun j => (onPlaneLine_iff (τ j) (c j) (planePart j v)).1 (h j)
    refine ⟨α, eq_of_planePart _ _ fun j => ?_⟩
    rw [planePart_add, planePart_basePoint, planePart_directionA_sum, hα j]

end

end B0165
