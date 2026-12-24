module

public import B0103.Basic.Degree
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace B0103

open Finset MvPolynomial

variable {p n : ℕ} {e : Fin n → ℕ} {B : Type*} [AddCommGroup B]

noncomputable def groupElementPoly (p : ℕ) (e : Fin n → ℕ) (x : CyclicProduct p e) :
    MvPolynomial (Fin n) ℤ :=
  ∏ i, (1 + X i) ^ (x i).val

noncomputable def monomialPoly (α : Fin n → ℕ) : MvPolynomial (Fin n) ℤ :=
  ∏ i, X i ^ α i

noncomputable def periodRelation (p : ℕ) (e : Fin n → ℕ) (i : Fin n) : MvPolynomial (Fin n) ℤ :=
  (1 + X i) ^ (p ^ e i) - 1

def VanishesOnPeriodRelations (p : ℕ) (e : Fin n → ℕ) (ψ : MvPolynomial (Fin n) ℤ →+ B) : Prop :=
  ∀ i g, ψ (g * periodRelation p e i) = 0

noncomputable def mapOfFunctional (p : ℕ) (e : Fin n → ℕ) (ψ : MvPolynomial (Fin n) ℤ →+ B) :
    CyclicProduct p e → B :=
  fun x => ψ (groupElementPoly p e x)

theorem groupElementPoly_zero (hp : p ≠ 0) : groupElementPoly p e 0 = 1 := by
  simp only [groupElementPoly]
  refine Finset.prod_eq_one fun i _ => ?_
  have : NeZero (p ^ e i) := ⟨pow_ne_zero _ hp⟩
  simp

theorem monomialPoly_zero : monomialPoly (0 : Fin n → ℕ) = 1 := by
  simp [monomialPoly]

theorem monomialPoly_single_add (i : Fin n) (β : Fin n → ℕ) :
    monomialPoly (Pi.single i 1 + β) = X i * monomialPoly β := by
  simp only [monomialPoly, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem exists_groupElementPoly_add_generator (hp : p ≠ 0) (x : CyclicProduct p e) (i : Fin n) :
    ∃ c : MvPolynomial (Fin n) ℤ, (1 + X i) * groupElementPoly p e x =
      groupElementPoly p e (x + generator p e i) + c * periodRelation p e i := by
  have : NeZero (p ^ e i) := ⟨pow_ne_zero _ hp⟩
  have hR : ∏ j ∈ univ \ {i}, (1 + X j : MvPolynomial (Fin n) ℤ) ^ ((x + generator p e i) j).val =
      ∏ j ∈ univ \ {i}, (1 + X j) ^ (x j).val := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := by simpa using hj
    simp [generator, Pi.single_eq_of_ne hji]
  simp only [groupElementPoly]
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ i)
      (fun j => (1 + X j : MvPolynomial (Fin n) ℤ) ^ (x j).val),
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ i)
      (fun j => (1 + X j : MvPolynomial (Fin n) ℤ) ^ ((x + generator p e i) j).val), hR]
  have hval : ((x + generator p e i) i).val = ((x i).val + 1) % p ^ e i := by
    simp only [Pi.add_apply, generator, Pi.single_eq_same]
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod]
    rcases Nat.lt_or_ge 1 (p ^ e i) with h | h
    · rw [Nat.mod_eq_of_lt h]
    · have h1 : p ^ e i = 1 := by have := Nat.pos_of_ne_zero (pow_ne_zero (e i) hp); omega
      simp [h1]
  rw [hval]
  have hlt := ZMod.val_lt (x i)
  rcases Nat.lt_or_ge ((x i).val + 1) (p ^ e i) with h | h
  · refine ⟨0, ?_⟩
    rw [Nat.mod_eq_of_lt h, zero_mul, add_zero]
    ring
  · have h1 : (x i).val + 1 = p ^ e i := by omega
    refine ⟨∏ j ∈ univ \ {i}, (1 + X j) ^ (x j).val, ?_⟩
    have h2 : ((x i).val + 1) % p ^ e i = 0 := by rw [h1, Nat.mod_self]
    have h3 : (1 + X i : MvPolynomial (Fin n) ℤ) ^ p ^ e i = (1 + X i) ^ ((x i).val + 1) := by
      rw [h1]
    rw [h2, pow_zero, periodRelation, h3]
    ring

theorem fwdDiff_mul_groupElementPoly (hp : p ≠ 0) {ψ : MvPolynomial (Fin n) ℤ →+ B}
    (hψ : VanishesOnPeriodRelations p e ψ) (g : MvPolynomial (Fin n) ℤ) (i : Fin n) :
    fwdDiff (generator p e i) (fun x => ψ (g * groupElementPoly p e x)) =
      fun x => ψ (g * X i * groupElementPoly p e x) := by
  funext x
  obtain ⟨c, hc⟩ := exists_groupElementPoly_add_generator hp x i
  have h1 : g * groupElementPoly p e (x + generator p e i) =
      g * X i * groupElementPoly p e x + g * groupElementPoly p e x -
        (g * c) * periodRelation p e i := by
    have : g * ((1 + X i) * groupElementPoly p e x) =
        g * (groupElementPoly p e (x + generator p e i) + c * periodRelation p e i) := by
      rw [hc]
    linear_combination -this
  simp only [fwdDiff]
  rw [h1, map_sub, map_add, hψ, sub_zero, add_sub_cancel_right]

theorem multiFwdDiff_mul_groupElementPoly (hp : p ≠ 0) {ψ : MvPolynomial (Fin n) ℤ →+ B}
    (hψ : VanishesOnPeriodRelations p e ψ) (g : MvPolynomial (Fin n) ℤ) (α : Fin n → ℕ) :
    multiFwdDiff p e α (fun x => ψ (g * groupElementPoly p e x)) =
      fun x => ψ (g * monomialPoly α * groupElementPoly p e x) := by
  suffices h : ∀ m (α : Fin n → ℕ), ∑ i, α i = m →
      multiFwdDiff p e α (fun x => ψ (g * groupElementPoly p e x)) =
        fun x => ψ (g * monomialPoly α * groupElementPoly p e x) from h _ α rfl
  intro m
  induction m with
  | zero =>
    intro α hα
    have : α = 0 := funext fun i => (Finset.sum_eq_zero_iff.1 hα) i (mem_univ _)
    subst this
    simp [multiFwdDiff_zero_index, monomialPoly_zero]
  | succ m ih =>
    intro α hα
    obtain ⟨i, β, rfl, hβ⟩ := exists_single_add hα
    rw [multiFwdDiff_add_index, ih β hβ, multiFwdDiff_single,
      fwdDiff_mul_groupElementPoly hp hψ, monomialPoly_single_add]
    funext x
    congr 1
    ring

theorem multiFwdDiff_mapOfFunctional (hp : p ≠ 0) {ψ : MvPolynomial (Fin n) ℤ →+ B}
    (hψ : VanishesOnPeriodRelations p e ψ) (α : Fin n → ℕ) (x : CyclicProduct p e) :
    multiFwdDiff p e α (mapOfFunctional p e ψ) x = ψ (monomialPoly α * groupElementPoly p e x) := by
  have := multiFwdDiff_mul_groupElementPoly hp hψ 1 α
  simp only [one_mul] at this
  exact congrFun this x

theorem multiFwdDiff_mapOfFunctional_zero (hp : p ≠ 0) {ψ : MvPolynomial (Fin n) ℤ →+ B}
    (hψ : VanishesOnPeriodRelations p e ψ) (α : Fin n → ℕ) :
    multiFwdDiff p e α (mapOfFunctional p e ψ) 0 = ψ (monomialPoly α) := by
  rw [multiFwdDiff_mapOfFunctional hp hψ, groupElementPoly_zero hp, mul_one]

theorem mapOfFunctional_zero (hp : p ≠ 0) (ψ : MvPolynomial (Fin n) ℤ →+ B) :
    mapOfFunctional p e ψ 0 = ψ 1 := by
  simp [mapOfFunctional, groupElementPoly_zero hp]

theorem hasDegreeAtMost_mapOfFunctional (hp : p ≠ 0) {ψ : MvPolynomial (Fin n) ℤ →+ B}
    (hψ : VanishesOnPeriodRelations p e ψ) {d : ℕ}
    (hd : ∀ α : Fin n → ℕ, d + 1 ≤ ∑ i, α i → ψ (monomialPoly α) = 0) :
    HasDegreeAtMost d (mapOfFunctional p e ψ) := by
  rw [hasDegreeAtMost_iff_basisDiffsVanish hp]
  apply basisDiffsVanish_of_diffs hp
  intro α hα
  rw [multiFwdDiff_mapOfFunctional_zero hp hψ]
  exact hd α hα

end B0103
