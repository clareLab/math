module

public import SelbergDefinitions.Automorphic.Reduce.Dense

@[expose] public section

noncomputable section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Filter Set
open scoped RestrictedProduct Topology

namespace Selberg.Automorphic.Reduce
open Selberg

variable {n : ℕ}

abbrev Place := HeightOneSpectrum ℤ

abbrev Loc (v : Place) := v.adicCompletion ℚ

def evalAt (v : Place) : FiniteAdeles →+* Loc v :=
  RestrictedProduct.evalRingHom (fun w : Place => w.adicCompletion ℚ) v

def loc (v : Place) (A : Matrix (Fin n) (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) (Loc v) :=
  A.map (evalAt v)

def IsIntMat {v : Place} (M : Matrix (Fin n) (Fin n) (Loc v)) : Prop :=
  ∀ i j, M i j ∈ v.adicCompletionIntegers ℚ

def ofLocal (f : ∀ v : Place, Matrix (Fin n) (Fin n) (Loc v))
    (hf : ∀ᶠ v in cofinite, IsIntMat (f v)) : Matrix (Fin n) (Fin n) FiniteAdeles :=
  fun i j => ⟨fun v => f v i j, hf.mono fun _ hv => hv i j⟩

open Classical in
def liftMat (v : Place) (M : Matrix (Fin n) (Fin n) (Loc v)) : Matrix (Fin n) (Fin n) FiniteAdeles :=
  ofLocal (Function.update (fun w : Place => (1 : Matrix (Fin n) (Fin n) (Loc w))) v M)
    ((Set.finite_singleton v).eventually_cofinite_notMem.mono fun w hw => by
      rw [Function.update_of_ne hw]
      intro i j
      by_cases h : i = j
      · subst h; simp [one_mem]
      · simp [Matrix.one_apply_ne h, zero_mem])

open Classical in
def liftHom (v : Place) : Matrix (Fin n) (Fin n) (Loc v) →* Matrix (Fin n) (Fin n) FiniteAdeles := by
  have loc_mul (v : Place) (A B : Matrix (Fin n) (Fin n) FiniteAdeles) :
      loc v (A * B) = loc v A * loc v B := Matrix.map_mul
  have loc_one (v : Place) : loc v (1 : Matrix (Fin n) (Fin n) FiniteAdeles) = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  have matrix_ext_loc {A B : Matrix (Fin n) (Fin n) FiniteAdeles} (h : ∀ v, loc v A = loc v B) :
      A = B := by
    funext i j
    exact FiniteAdeleRing.ext ℚ fun v => congrFun (congrFun (h v) i) j
  have loc_liftMat (v : Place) (M : Matrix (Fin n) (Fin n) (Loc v)) (w : Place) :
      loc w (liftMat v M) =
        Function.update (fun w : Place => (1 : Matrix (Fin n) (Fin n) (Loc w))) v M w := rfl
  have loc_liftMat_self (v : Place) (M : Matrix (Fin n) (Fin n) (Loc v)) :
      loc v (liftMat v M) = M := by
    classical
    rw [loc_liftMat, Function.update_self]
  have loc_liftMat_of_ne {v w : Place} (h : w ≠ v) (M : Matrix (Fin n) (Fin n) (Loc v)) :
      loc w (liftMat v M) = 1 := by
    classical
    rw [loc_liftMat, Function.update_of_ne h]
  exact {
    toFun := liftMat v
    map_one' := matrix_ext_loc fun w => by
      by_cases h : w = v
      · subst h; rw [loc_liftMat_self, loc_one]
      · rw [loc_liftMat_of_ne h, loc_one]
    map_mul' A B := matrix_ext_loc fun w => by
      rw [loc_mul]
      by_cases h : w = v
      · subst h; rw [loc_liftMat_self, loc_liftMat_self, loc_liftMat_self]
      · rw [loc_liftMat_of_ne h, loc_liftMat_of_ne h, loc_liftMat_of_ne h, one_mul] }

def liftGL (v : Place) : GL (Fin n) (Loc v) →* GL (Fin n) FiniteAdeles :=
  Units.map (liftHom v)

end Selberg.Automorphic.Reduce
