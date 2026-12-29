module

public import B0183.Series.ColumnRelations
public import B0183.ProP.MagnusLift
public import B0183.LinearAlgebra.TriangularRank
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.LinearAlgebra.TensorProduct.Basis

@[expose] public section

open B0176 B0176.Series

noncomputable section

namespace B0183.Series

open LinearMap Module

universe u w

structure FiniteAction (k : Type u) [Field k] (X : Type w) where
  V : Type u
  [add : AddCommGroup V]
  [mod : Module k V]
  [finite : FiniteDimensional k V]
  [nontrivial : Nontrivial V]
  action : Series k X →+* Module.End k V
  scalar : ∀ s z, action (C s) z = s • z
  length : ℕ
  vanish : ∀ f, (∀ w : List X, w.length < length → f.coeff w = 0) → action f = 0

namespace FiniteAction

attribute [instance] add mod finite nontrivial

variable {k : Type u} [Field k] {X : Type w} (P : FiniteAction k X) {a c : ℕ}

abbrev dim := finrank k P.V

theorem dim_pos : 0 < P.dim := finrank_pos

def rank (A : Mat (Series k X) a c) :=
  finrank k (range (operatorMatrixMap (A.map P.action)))

def ratio (A : Mat (Series k X) a c) : ℝ := (P.rank A : ℝ) / P.dim

theorem ratio_nonneg (A : Mat (Series k X) a c) : 0 ≤ P.ratio A := by
  unfold ratio
  positivity

theorem ratio_le (A : Mat (Series k X) a c) : P.ratio A ≤ a := by
  rw [ratio, div_le_iff₀ (by exact_mod_cast P.dim_pos : (0 : ℝ) < P.dim)]
  have he : P.rank A ≤ a * P.dim := by
    simpa [Module.finrank_pi_fintype, dim, rank] using
      (range (operatorMatrixMap (A.map P.action))).finrank_le
  exact_mod_cast he

def trivial (k : Type u) [Field k] (X : Type w) : FiniteAction k X where
  V := k
  action := (algebraMap k (Module.End k k)).comp constantCoeff
  scalar s z := by rw [RingHom.comp_apply, constantCoeff_C]; rfl
  length := 1
  vanish f hf := by
    rw [RingHom.comp_apply, constantCoeff_apply, hf [] (by simp), map_zero]

def generator (x : X) := P.action (letter x)

theorem nilpotent (w : List X) (hw : P.length ≤ w.length) :
    (w.map P.generator).prod = 0 := by
  classical
  have he : P.action (w.map letter).prod = (w.map P.generator).prod := by
    rw [map_list_prod, List.map_map]
    rfl
  rw [← he]
  exact P.vanish _ fun v hv => by
    rw [coeff_prod_letter, ite_eq_right (show v ≠ w from fun h => by subst v; omega)]

variable [Fintype X]

theorem expansion (N : ℕ) (hN : P.length ≤ N) (f : Series k X) :
    P.action f = ∑ n ∈ Finset.range N, ∑ w ∈ words Finset.univ n,
      f.coeff w • (w.map P.generator).prod := by
  classical
  have he : P.action f = P.action (∑ n ∈ Finset.range N, ∑ w ∈ words Finset.univ n,
      C (f.coeff w) * (w.map letter).prod) := by
    rw [← sub_eq_zero, ← map_sub]
    refine P.vanish _ fun v hv => ?_
    rw [coeff_sub, coeff_sum, Finset.sum_eq_single_of_mem v.length
      (Finset.mem_range.mpr (hv.trans_le hN)), coeff_sum,
      Finset.sum_eq_single_of_mem v (mem_words.mpr ⟨rfl, fun _ _ => Finset.mem_univ _⟩)]
    · simp [coeff_C_mul, coeff_prod_letter]
    · intro w _ hw
      simp [coeff_C_mul, coeff_prod_letter, Ne.symm hw]
    · intro n _ hn
      rw [coeff_sum]
      refine Finset.sum_eq_zero fun w hw => ?_
      have h : v ≠ w := fun h => hn ((mem_words.mp hw).1.symm.trans (congrArg List.length h.symm))
      simp [coeff_C_mul, coeff_prod_letter, h]
  rw [he, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_mul, map_list_prod, List.map_map]
  exact LinearMap.ext fun z => P.scalar _ _

def extend {t : ℕ} (z : Fin t → X → P.V) : FiniteAction k X where
  V := P.V × (Fin t → k)
  action := triangularExtension P.action P.scalar (extensionColumns z)
  scalar := triangularAction_C P.action P.scalar (extensionColumns z)
  length := P.length + 1
  vanish := triangularExtension_zero P.action P.scalar _ _ P.vanish

theorem dim_extend {t : ℕ} (z : Fin t → X → P.V) : (P.extend z).dim = P.dim + t := by
  change finrank k (P.V × (Fin t → k)) = _
  rw [Module.finrank_prod, Module.finrank_fin_fun]

end FiniteAction

end B0183.Series
