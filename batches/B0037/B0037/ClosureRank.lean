module

public import B0037.QuotRank
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Algebraic.Cardinality
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

@[expose] public section

namespace B0037

open Module Statements Filter Topology Cardinal

noncomputable section

universe u

variable (K : Type u) [Field K] [Fintype K]

abbrev Tf := AlgebraicClosure K

instance countable_Tf : Countable (Tf K) := by
  have h := Algebra.IsAlgebraic.cardinalMk_le_max K (Tf K)
  have hK : #K ≤ ℵ₀ := Cardinal.mk_le_aleph0
  rw [max_eq_right hK] at h
  exact Cardinal.mk_le_aleph0_iff.mp h

def tEnum : ℕ → Tf K := (exists_surjective_nat (Tf K)).choose

theorem tEnum_surj : Function.Surjective (tEnum K) :=
  (exists_surjective_nat (Tf K)).choose_spec

def tField (n : ℕ) : Subalgebra K (Tf K) := Algebra.adjoin K (tEnum K '' Set.Iic n)

abbrev tSpace (n : ℕ) : Submodule K (Tf K) := (tField K n).toSubmodule

theorem tSpace_fg (n : ℕ) : (tSpace K n).FG :=
  fg_adjoin_of_finite ((Set.finite_Iic n).image _) fun x _ => Algebra.IsIntegral.isIntegral x

instance finiteDimensional_tSpace (n : ℕ) : FiniteDimensional K (tSpace K n) :=
  Module.Finite.iff_fg.mpr (tSpace_fg K n)

theorem tField_mono : Monotone (tField K) := fun _ _ h =>
  Algebra.adjoin_mono (Set.image_mono (Set.Iic_subset_Iic.mpr h))

theorem tSpace_mono : Monotone (tSpace K) := fun _ _ h _ hx => tField_mono K h hx

theorem tEnum_mem {i n : ℕ} (h : i ≤ n) : tEnum K i ∈ tField K n :=
  Algebra.subset_adjoin ⟨i, Set.mem_Iic.mpr h, rfl⟩

theorem exists_mem_tField (x : Tf K) : ∃ n, x ∈ tField K n := by
  obtain ⟨i, rfl⟩ := tEnum_surj K x
  exact ⟨i, tEnum_mem K le_rfl⟩

theorem finrank_tSpace_mono : Monotone fun n => finrank K (tSpace K n) :=
  fun _ _ h => Submodule.finrank_mono (tSpace_mono K h)

theorem tendsto_finrank_tSpace :
    Tendsto (fun n => finrank K (tSpace K n)) atTop atTop := by
  classical
  refine tendsto_atTop_atTop_of_monotone (finrank_tSpace_mono K) fun B => ?_
  by_contra hcon
  push Not at hcon
  obtain ⟨F, hF⟩ := Infinite.exists_subset_card_eq (Tf K) (Fintype.card K ^ B + 1)
  choose f hf using tEnum_surj K
  let N := F.sup f
  have hFN : ∀ x ∈ F, x ∈ tSpace K N := fun x hx => by
    have h1 : tEnum K (f x) ∈ tField K N := tEnum_mem K (Finset.le_sup hx)
    rw [hf x] at h1
    exact h1
  have : Finite (tSpace K N) := Module.finite_of_finite K
  let _ : Fintype (tSpace K N) := Fintype.ofFinite _
  let g : Tf K → tSpace K N := fun x => if h : x ∈ tSpace K N then ⟨x, h⟩ else 0
  have hle := Finset.card_le_card_of_injOn g (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) (fun x hx y hy hxy => by
      have hx' := hFN x hx
      have hy' := hFN y hy
      simp only [g, dite_eq_left hx', dite_eq_left hy'] at hxy
      exact congrArg Subtype.val hxy)
  rw [Finset.card_univ, Module.card_eq_pow_finrank (K := K), hF] at hle
  have hlt : Fintype.card K ^ finrank K (tSpace K N) ≤ Fintype.card K ^ B :=
    Nat.pow_le_pow_right Fintype.card_pos (hcon N).le
  omega

def selfMod : FinMod.{u, u, u} (Tf K) (Tf K) := ⟨Tf K⟩

omit [Fintype K] in
theorem selfMod_dim : (selfMod K).dim = 1 := Module.finrank_self (Tf K)

def rankT : Mat (Tf K) → ℝ := normRank (selfMod K)

omit [Fintype K] in
theorem rankT_isRankFn : IsRankFn (rankT K) :=
  isRankFn_normRank (selfMod K) (by rw [selfMod_dim]; exact Nat.one_pos)

omit [Fintype K] in
theorem rankT_faithful (A : Mat (Tf K)) (h : rankT K A = 0) : A.2.2 = 0 := by
  obtain ⟨a, b, A⟩ := A
  show A = 0
  refine Matrix.ext fun i j => ?_
  show A i j = 0
  have hr := rankT_isRankFn K
  have h1 : rank1 (rankT K) (A i j) = 0 :=
    le_antisymm ((hr.entry_le A i j).trans (le_of_eq h)) (hr.rank1_nonneg _)
  by_contra hne
  have h2 : rank1 (rankT K) (A i j * (A i j)⁻¹) ≤ rank1 (rankT K) (A i j) :=
    hr.rank1_mul_le_right _ _
  rw [mul_inv_cancel₀ hne] at h2
  have h3 : rank1 (rankT K) 1 = 1 := by
    unfold rank1
    rw [of1_one]
    exact hr.syl.1
  linarith

omit [Fintype K] in
theorem Tf_regular (x : Tf K) : ∃ y : Tf K, x * y * x = x := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  · exact ⟨x⁻¹, by rw [mul_inv_cancel₀ hx, one_mul]⟩

end

end B0037
