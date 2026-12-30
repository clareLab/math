module

public import B0187.Rank.LinearSofic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

namespace B0187

noncomputable section

open Statements Filter Topology

abbrev MatrixSequence (k : Type*) (n : ℕ → ℕ) :=
  (i : ℕ) → Matrix (Fin (n i)) (Fin (n i)) k

variable {k : Type*} [Field k] {n : ℕ → ℕ} {ω : Ultrafilter ℕ}

theorem IsNegligible.mul_left {X : MatrixSequence k n} (h : IsNegligible ω X)
    (Y : MatrixSequence k n) : IsNegligible ω (Y * X) :=
  squeeze_zero (expandedRank_nonneg _) (fun i =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Matrix.rank_mul_le_right (Y i) (X i)))
      (Nat.cast_nonneg _)) h

theorem IsNegligible.mul_right {X : MatrixSequence k n} (h : IsNegligible ω X)
    (Y : MatrixSequence k n) : IsNegligible ω (X * Y) :=
  squeeze_zero (expandedRank_nonneg _) (fun i =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Matrix.rank_mul_le_left (X i) (Y i)))
      (Nat.cast_nonneg _)) h

def negligibleIdeal (k : Type*) [Field k] (n : ℕ → ℕ) (ω : Ultrafilter ℕ) :
    Ideal (MatrixSequence k n) where
  carrier := {X | IsNegligible ω X}
  zero_mem' := isNegligible_zero
  add_mem' := fun {_a _b} h h' => IsNegligible.add h h'
  smul_mem' := fun c _ h => IsNegligible.mul_left h c

instance : (negligibleIdeal k n ω).IsTwoSided where
  mul_mem_of_left Y h := IsNegligible.mul_right h Y

abbrev RankUltraproduct (k : Type*) [Field k] (n : ℕ → ℕ) (ω : Ultrafilter ℕ) :=
  MatrixSequence k n ⧸ negligibleIdeal k n ω

def projection (k : Type*) [Field k] (n : ℕ → ℕ) (ω : Ultrafilter ℕ) :
    MatrixSequence k n →ₐ[k] RankUltraproduct k n ω :=
  Ideal.Quotient.mkₐ k _

theorem projection_eq_zero_iff (X : MatrixSequence k n) :
    projection k n ω X = 0 ↔ IsNegligible ω X :=
  Ideal.Quotient.eq_zero_iff_mem

theorem projection_eq_of_eventuallyEq {X Y : MatrixSequence k n} (h : ∀ᶠ i in ω, X i = Y i) :
    projection k n ω X = projection k n ω Y := by
  rw [← sub_eq_zero, ← map_sub, projection_eq_zero_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h] with i hi
  simp [expandedRank, hi]

def representative (x : RankUltraproduct k n ω) : MatrixSequence k n :=
  (Ideal.Quotient.mk_surjective x).choose

@[simp]
theorem projection_representative (x : RankUltraproduct k n ω) :
    projection k n ω (representative x) = x :=
  (Ideal.Quotient.mk_surjective x).choose_spec

theorem representative_add (a b : RankUltraproduct k n ω) :
    IsNegligible ω (representative (a + b) - representative a - representative b) := by
  rw [← projection_eq_zero_iff]
  simp

theorem representative_mul (a b : RankUltraproduct k n ω) :
    IsNegligible ω (representative (a * b) - representative a * representative b) := by
  rw [← projection_eq_zero_iff]
  simp

theorem representative_smul (c : k) (a : RankUltraproduct k n ω) :
    IsNegligible ω (representative (c • a) - c • representative a) := by
  rw [← projection_eq_zero_iff]
  simp

theorem representative_one :
    IsNegligible ω (representative (1 : RankUltraproduct k n ω) - 1) := by
  rw [← projection_eq_zero_iff]
  simp

theorem isLinearSoficAlgebra_rankUltraproduct (hn : ∀ i, 0 < n i) :
    IsLinearSoficAlgebra k (RankUltraproduct k n ω) := by
  refine ⟨ω, n, representative, hn, representative_add, representative_mul,
    representative_smul, representative_one, fun a ha h => ha ?_⟩
  simpa using (projection_eq_zero_iff (ω := ω) (representative a)).mpr h

variable {A : Type*} [Ring A] {θ : A → MatrixSequence k n}

def modelRingHom (ω : Ultrafilter ℕ) (θ : A → MatrixSequence k n)
    (ha : ∀ a b, IsNegligible ω (θ (a + b) - θ a - θ b))
    (hm : ∀ a b, IsNegligible ω (θ (a * b) - θ a * θ b))
    (h1 : IsNegligible ω (θ 1 - 1)) : A →+* RankUltraproduct k n ω where
  toFun x := projection k n ω (θ x)
  map_one' := by simpa [sub_eq_zero] using (projection_eq_zero_iff _).mpr h1
  map_zero' := by simpa using (projection_eq_zero_iff _).mpr (isNegligible_zero_of_add ha)
  map_add' x y := by
    have h := (projection_eq_zero_iff _).mpr (ha x y)
    rw [map_sub, map_sub, sub_eq_zero, sub_eq_iff_eq_add'] at h
    exact h
  map_mul' x y := by simpa [sub_eq_zero] using (projection_eq_zero_iff _).mpr (hm x y)

end

end B0187
