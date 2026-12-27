module

public import B0162.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

namespace B0162

open Finset

theorem zmod_two_eq_iff {a b : ZMod 2} : a = b ↔ (a = 1 ↔ b = 1) := by
  revert a b; decide

theorem zmod_two_mul_eq_one {a b : ZMod 2} : a * b = 1 ↔ a = 1 ∧ b = 1 := by
  revert a b; decide

theorem zmod_two_add_eq_one {a b : ZMod 2} : a + b = 1 ↔ ¬ (a = 1 ↔ b = 1) := by
  revert a b; decide

section

variable {J K : Type*}

def monomialFunction (T : Finset J) (x : J → ZMod 2) : ZMod 2 := ∏ j ∈ T, x j

theorem monomialFunction_eq_one_iff (T : Finset J) (x : J → ZMod 2) :
    monomialFunction T x = 1 ↔ ∀ j ∈ T, x j = 1 := by
  refine ⟨fun h j hj => ?_, fun h => Finset.prod_eq_one h⟩
  by_contra hx
  rw [monomialFunction, Finset.prod_eq_zero hj (zmod_two_eq_zero_of_ne_one hx)] at h
  exact zero_ne_one h

theorem monomialFunction_mul [DecidableEq J] (T U : Finset J) :
    monomialFunction T * monomialFunction U = monomialFunction (T ∪ U) := by
  funext x
  rw [Pi.mul_apply, zmod_two_eq_iff, zmod_two_mul_eq_one, monomialFunction_eq_one_iff,
    monomialFunction_eq_one_iff, monomialFunction_eq_one_iff]
  simp only [mem_union, or_imp, forall_and]

@[simp]
theorem monomialFunction_empty (x : J → ZMod 2) : monomialFunction ∅ x = 1 := by
  simp [monomialFunction]

variable (J) in
def reedMuller (d : ℕ) : Submodule (ZMod 2) ((J → ZMod 2) → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range fun T : {T : Finset J // T.card ≤ d} => monomialFunction T.1)

theorem monomialFunction_mem {d : ℕ} {T : Finset J} (h : T.card ≤ d) :
    monomialFunction T ∈ reedMuller J d :=
  Submodule.subset_span ⟨⟨T, h⟩, rfl⟩

theorem reedMuller_mono {d e : ℕ} (h : d ≤ e) : reedMuller J d ≤ reedMuller J e := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨T, rfl⟩
  exact monomialFunction_mem (T.2.trans h)

theorem const_mem (d : ℕ) (a : ZMod 2) : (fun _ : J → ZMod 2 => a) ∈ reedMuller J d := by
  have : (fun _ : J → ZMod 2 => a) = a • monomialFunction ∅ := by
    funext x
    simp
  rw [this]
  exact Submodule.smul_mem _ _ (monomialFunction_mem (by simp))

theorem coordinate_mem (j : J) : (fun x : J → ZMod 2 => x j) ∈ reedMuller J 1 := by
  have : (fun x : J → ZMod 2 => x j) = monomialFunction {j} := by
    funext x
    simp [monomialFunction]
  rw [this]
  exact monomialFunction_mem (by simp)

theorem linear_mem [Fintype J] [DecidableEq J] (l : (J → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    ⇑l ∈ reedMuller J 1 := by
  have : ⇑l = ∑ j, l (Pi.single j 1) • fun x : J → ZMod 2 => x j := by
    funext x
    rw [LinearMap.pi_apply_eq_sum_univ l x, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : (fun i => if j = i then (1 : ZMod 2) else 0) = Pi.single j 1 := by
      funext i
      simp [Pi.single_apply, eq_comm]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [e, mul_comm]
  rw [this]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (coordinate_mem j)

theorem mul_mem [DecidableEq J] {d e : ℕ} {g h : (J → ZMod 2) → ZMod 2} (hg : g ∈ reedMuller J d)
    (hh : h ∈ reedMuller J e) : g * h ∈ reedMuller J (d + e) := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨T, rfl⟩ := hg
    induction hh using Submodule.span_induction with
    | mem h hh =>
      obtain ⟨U, rfl⟩ := hh
      rw [monomialFunction_mul]
      exact monomialFunction_mem ((card_union_le _ _).trans (add_le_add T.2 U.2))
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hx
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hx

theorem prod_mem [DecidableEq J] {ι : Type*} {d : ℕ} (s : Finset ι)
    {g : ι → (J → ZMod 2) → ZMod 2} (hg : ∀ i ∈ s, g i ∈ reedMuller J d) :
    ∏ i ∈ s, g i ∈ reedMuller J (d * s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : (∏ i ∈ (∅ : Finset ι), g i) = fun _ => 1 := by funext x; simp
    rw [this]
    exact const_mem _ 1
  | insert a s ha ih =>
    rw [prod_insert ha, card_insert_of_notMem ha, mul_add, mul_one, add_comm]
    exact mul_mem (hg a (mem_insert_self a s)) (ih fun i hi => hg i (mem_insert_of_mem hi))

theorem comp_mem [DecidableEq J] {d : ℕ} (φ : (K → ZMod 2) → J → ZMod 2)
    (hφ : ∀ j, (fun y => φ y j) ∈ reedMuller K 1) {g : (J → ZMod 2) → ZMod 2}
    (hg : g ∈ reedMuller J d) : (fun y => g (φ y)) ∈ reedMuller K d := by
  classical
  have key : reedMuller J d ≤ (reedMuller K d).comap (LinearMap.funLeft (ZMod 2) (ZMod 2) φ) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨T, rfl⟩
    have e : LinearMap.funLeft (ZMod 2) (ZMod 2) φ (monomialFunction T.1) =
        ∏ j ∈ T.1, fun y => φ y j := by
      funext y
      simp [LinearMap.funLeft, monomialFunction, Finset.prod_apply]
    change LinearMap.funLeft (ZMod 2) (ZMod 2) φ (monomialFunction T.1) ∈ reedMuller K d
    rw [e]
    refine reedMuller_mono ?_ (prod_mem T.1 fun j _ => hφ j)
    simpa using T.2
  exact key hg

theorem affine_comp_mem [Fintype K] [DecidableEq K] [DecidableEq J] {d : ℕ}
    (B : (K → ZMod 2) →ₗ[ZMod 2] J → ZMod 2) (x : J → ZMod 2) {g : (J → ZMod 2) → ZMod 2}
    (hg : g ∈ reedMuller J d) : (fun z => g (x + B z)) ∈ reedMuller K d := by
  refine comp_mem (fun z => x + B z) (fun j => ?_) hg
  have : (fun z : K → ZMod 2 => (x + B z) j) =
      (fun _ => x j) + ⇑((LinearMap.proj j).comp B) := by
    funext z
    simp
  rw [this]
  exact add_mem (const_mem 1 (x j)) (linear_mem _)

theorem hasDegreeAtMost_iff [Fintype J] {d : ℕ} {g : (J → ZMod 2) → ZMod 2} :
    HasDegreeAtMost d g ↔ g ∈ reedMuller J d := by
  constructor
  · rintro ⟨c, hc, hg⟩
    have : g = ∑ T, c T • monomialFunction T := by
      funext x
      rw [hg x, Finset.sum_apply]
      rfl
    rw [this]
    refine Submodule.sum_mem _ fun T _ => ?_
    by_cases hT : T.card ≤ d
    · exact Submodule.smul_mem _ _ (monomialFunction_mem hT)
    · rw [hc T (not_le.1 hT), zero_smul]
      exact Submodule.zero_mem _
  · intro hg
    classical
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨T, rfl⟩ := hg
      refine ⟨fun U => if U = T.1 then 1 else 0, fun U hU => ?_, fun x => ?_⟩
      · have hne : U ≠ T.1 := by rintro rfl; exact absurd T.2 (not_le.2 hU)
        simp [hne]
      · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', mem_univ, ite_true]
        rfl
    | zero => exact ⟨0, fun _ _ => rfl, fun x => by simp⟩
    | add g h _ _ hg hh =>
      obtain ⟨c, hc, hg⟩ := hg
      obtain ⟨c', hc', hh⟩ := hh
      refine ⟨c + c', fun T hT => by simp [hc T hT, hc' T hT], fun x => ?_⟩
      simp only [Pi.add_apply, hg x, hh x, add_mul, Finset.sum_add_distrib]
    | smul a g _ hg =>
      obtain ⟨c, hc, hg⟩ := hg
      refine ⟨a • c, fun T hT => by simp [hc T hT], fun x => ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, hg x, Finset.mul_sum, mul_assoc]

theorem card_finset_card_le [Fintype J] (d : ℕ) [Fintype {T : Finset J // T.card ≤ d}] :
    Fintype.card {T : Finset J // T.card ≤ d} = reedMullerDim (Fintype.card J) d := by
  classical
  rw [Fintype.card_of_subtype (univ.filter fun T : Finset J => T.card ≤ d) (by simp)]
  have h1 : (univ.filter fun T : Finset J => T.card ≤ d) =
      (range (min (Fintype.card J) d + 1)).biUnion fun j => powersetCard j univ := by
    ext T
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range, mem_powersetCard,
      subset_univ]
    constructor
    · intro h
      exact ⟨T.card, by have := card_le_univ T; omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  rw [h1, card_biUnion]
  · simp [reedMullerDim, card_powersetCard]
  · intro i _ j _ hij
    exact disjoint_left.2 fun T hi hj => hij ((mem_powersetCard.1 hi).2.symm.trans
      (mem_powersetCard.1 hj).2)

theorem finrank_reedMuller_le [Fintype J] (d : ℕ) :
    Module.finrank (ZMod 2) (reedMuller J d) ≤ reedMullerDim (Fintype.card J) d := by
  classical
  exact (finrank_range_le_card (R := ZMod 2)
    fun T : {T : Finset J // T.card ≤ d} => monomialFunction T.1).trans_eq (card_finset_card_le d)

def indicatorVector [DecidableEq J] (U : Finset J) : J → ZMod 2 := fun j => if j ∈ U then 1 else 0

theorem monomialFunction_indicatorVector [DecidableEq J] (T U : Finset J) :
    monomialFunction T (indicatorVector U) = if T ⊆ U then 1 else 0 := by
  by_cases h : T ⊆ U
  · rw [ite_eq_left h, monomialFunction_eq_one_iff]
    intro j hj
    simp [indicatorVector, h hj]
  · rw [ite_eq_right h]
    refine zmod_two_eq_zero_of_ne_one fun h1 => h fun j hj => ?_
    have := (monomialFunction_eq_one_iff T _).1 h1 j hj
    by_contra hU
    simp [indicatorVector, hU] at this

theorem eq_zero_of_coeff_sum_eq_zero [Fintype J] [DecidableEq J] (d : ℕ)
    (c : Finset J → ZMod 2) (hc : ∀ U : Finset J, U.card ≤ d → ∑ V ∈ U.powerset, c V = 0) :
    ∀ U : Finset J, U.card ≤ d → c U = 0 := by
  intro U
  induction hk : U.card using Nat.strong_induction_on generalizing U with
  | _ k ih =>
    intro hU
    have h := hc U (by omega)
    rw [← Finset.sum_erase_add _ _ (mem_powerset_self U)] at h
    rw [Finset.sum_eq_zero fun V hV => ?_, zero_add] at h
    · exact h
    · obtain ⟨hne, hsub⟩ := mem_erase.1 hV
      have hlt : V.card < U.card := card_lt_card (ssubset_of_subset_of_ne (mem_powerset.1 hsub) hne)
      exact ih V.card (by omega) V rfl (by omega)

theorem eq_zero_of_mem_reedMuller_of_vanishes [Fintype J] [DecidableEq J] {d : ℕ}
    {g : (J → ZMod 2) → ZMod 2} (hg : g ∈ reedMuller J d)
    (h0 : ∀ U : Finset J, U.card ≤ d → g (indicatorVector U) = 0) : g = 0 := by
  obtain ⟨c, hc, hgc⟩ := hasDegreeAtMost_iff.2 hg
  have hval : ∀ U, g (indicatorVector U) = ∑ V ∈ U.powerset, c V := by
    intro U
    rw [hgc]
    have e : ∀ T : Finset J, ∏ j ∈ T, indicatorVector U j = if T ⊆ U then 1 else 0 :=
      fun T => monomialFunction_indicatorVector T U
    simp only [e, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    congr 1
    ext V
    simp
  have hz := eq_zero_of_coeff_sum_eq_zero d c fun U hU => (hval U).symm.trans (h0 U hU)
  funext x
  rw [hgc x, Pi.zero_apply]
  refine Finset.sum_eq_zero fun T _ => ?_
  by_cases hT : T.card ≤ d
  · rw [hz T hT, zero_mul]
  · rw [hc T (not_le.1 hT), zero_mul]

theorem eq_of_mem_reedMuller_zero {g : (J → ZMod 2) → ZMod 2} (hg : g ∈ reedMuller J 0)
    (x y : J → ZMod 2) : g x = g y := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨T, rfl⟩ := hg
    have : T.1 = ∅ := card_eq_zero.1 (Nat.le_zero.1 T.2)
    simp [this]
  | zero => rfl
  | add g h _ _ hg hh => simp [hg, hh]
  | smul a g _ hg => simp [hg]

end

section Density

variable {n : ℕ}

theorem monomialFunction_cons (T : Finset (Fin (n + 1))) (a : ZMod 2) (y : Fin n → ZMod 2) :
    monomialFunction T (Fin.cons a y : Fin (n + 1) → ZMod 2) =
      (if (0 : Fin (n + 1)) ∈ T then a else 1) *
        monomialFunction (T.preimage Fin.succ (Fin.succ_injective _).injOn) y := by
  rw [zmod_two_eq_iff, zmod_two_mul_eq_one, monomialFunction_eq_one_iff,
    monomialFunction_eq_one_iff, Fin.forall_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, mem_preimage]
  split_ifs with h <;> simp [h]

theorem card_preimage_succ_le {T : Finset (Fin (n + 1))} (h : (0 : Fin (n + 1)) ∈ T) :
    (T.preimage Fin.succ (Fin.succ_injective _).injOn).card + 1 ≤ T.card := by
  have hsub : (T.preimage Fin.succ (Fin.succ_injective _).injOn).map (Fin.succEmb n) ⊆
      T.erase 0 := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_map.1 hj
    exact mem_erase.2 ⟨Fin.succ_ne_zero i, mem_preimage.1 hi⟩
  have := card_le_card hsub
  rw [card_map, card_erase_of_mem h] at this
  have : 0 < T.card := card_pos.2 ⟨0, h⟩
  omega

theorem cons_coordinate_mem (a : ZMod 2) (j : Fin (n + 1)) :
    (fun y : Fin n → ZMod 2 => (Fin.cons a y : Fin (n + 1) → ZMod 2) j) ∈
      reedMuller (Fin n) 1 := by
  cases j using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using const_mem 1 a
  | succ i => simpa only [Fin.cons_succ] using coordinate_mem i

theorem cons_comp_mem {d : ℕ} (a : ZMod 2) {g : (Fin (n + 1) → ZMod 2) → ZMod 2}
    (hg : g ∈ reedMuller (Fin (n + 1)) d) :
    (fun y : Fin n → ZMod 2 => g (Fin.cons a y)) ∈ reedMuller (Fin n) d :=
  comp_mem _ (cons_coordinate_mem a) hg

theorem derivative_mem {d : ℕ} {g : (Fin (n + 1) → ZMod 2) → ZMod 2}
    (hg : g ∈ reedMuller (Fin (n + 1)) (d + 1)) :
    (fun y : Fin n → ZMod 2 => g (Fin.cons 1 y) + g (Fin.cons 0 y)) ∈ reedMuller (Fin n) d := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨T, rfl⟩ := hg
    simp only [monomialFunction_cons]
    by_cases h0 : (0 : Fin (n + 1)) ∈ T.1
    · simp only [h0, ite_true, one_mul, zero_mul, add_zero]
      exact monomialFunction_mem (by have := card_preimage_succ_le h0; have := T.2; omega)
    · simp only [h0, ite_false, one_mul, CharTwo.add_self_eq_zero]
      exact Submodule.zero_mem _
  | zero =>
    convert Submodule.zero_mem (reedMuller (Fin n) d) using 1
    funext y
    simp
  | add g h _ _ hg hh =>
    convert add_mem hg hh using 1
    funext y
    simp only [Pi.add_apply]
    ring
  | smul a g _ hg =>
    convert Submodule.smul_mem _ a hg using 1
    funext y
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

theorem card_filter_cons (g : (Fin (n + 1) → ZMod 2) → ZMod 2) :
    (univ.filter fun x => g x = 1).card =
      (univ.filter fun y : Fin n → ZMod 2 => g (Fin.cons 0 y) = 1).card +
        (univ.filter fun y : Fin n → ZMod 2 => g (Fin.cons 1 y) = 1).card := by
  classical
  simp only [card_filter]
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => ZMod 2)
    (fun p => if g (Fin.cons p.1 p.2) = 1 then 1 else 0) (fun x => if g x = 1 then 1 else 0)
    fun p => rfl, Fintype.sum_prod_type]
  rw [show (univ : Finset (ZMod 2)) = {0, 1} by decide, sum_pair zero_ne_one]

theorem card_univ_fun : (univ : Finset (Fin n → ZMod 2)).card = 2 ^ n := by
  simp

theorem two_pow_le_mul_card {b : ℕ} {g : (Fin n → ZMod 2) → ZMod 2} (hg : g ∈ reedMuller (Fin n) b)
    (h0 : g ≠ 0) : 2 ^ n ≤ 2 ^ b * (univ.filter fun x => g x = 1).card := by
  induction n generalizing b with
  | zero =>
    obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
    have : 0 < (univ.filter fun x => g x = 1).card :=
      card_pos.2 ⟨x, mem_filter.2 ⟨mem_univ x, zmod_two_eq_one_of_ne_zero hx⟩⟩
    have := Nat.one_le_two_pow (n := b)
    simp only [pow_zero]
    nlinarith
  | succ n ih =>
    cases b with
    | zero =>
      obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
      have hall : (univ.filter fun y => g y = 1) = univ := by
        refine filter_true_of_mem fun y _ => ?_
        rw [eq_of_mem_reedMuller_zero hg y x]
        exact zmod_two_eq_one_of_ne_zero hx
      rw [hall, card_univ_fun, pow_zero, one_mul]
    | succ b =>
      set g0 := fun y : Fin n → ZMod 2 => g (Fin.cons 0 y)
      set g1 := fun y : Fin n → ZMod 2 => g (Fin.cons 1 y)
      have hg0 : g0 ∈ reedMuller (Fin n) (b + 1) := cons_comp_mem 0 hg
      have hg1 : g1 ∈ reedMuller (Fin n) (b + 1) := cons_comp_mem 1 hg
      have hD : g1 + g0 ∈ reedMuller (Fin n) b := derivative_mem hg
      rw [card_filter_cons]
      change 2 ^ (n + 1) ≤ 2 ^ (b + 1) * ((univ.filter fun y => g0 y = 1).card +
        (univ.filter fun y => g1 y = 1).card)
      have hne : g0 ≠ 0 ∨ g1 ≠ 0 := by
        by_contra hc
        push Not at hc
        refine h0 (funext fun x => ?_)
        rw [← Fin.cons_self_tail x]
        rcases zmod_two_cases (x 0) with h | h
        · rw [h]; exact congrFun hc.1 (Fin.tail x)
        · rw [h]; exact congrFun hc.2 (Fin.tail x)
      by_cases h0' : g0 = 0
      · have h1' : g1 ≠ 0 := hne.resolve_left (not_not.2 h0')
        have hD' : g1 ∈ reedMuller (Fin n) b := by simpa [h0'] using hD
        have := ih hD' h1'
        have h2 : 2 ^ b * (univ.filter fun y => g1 y = 1).card ≤ 2 ^ b *
            ((univ.filter fun y => g0 y = 1).card + (univ.filter fun y => g1 y = 1).card) :=
          Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
        rw [pow_succ, pow_succ]
        nlinarith
      by_cases h1' : g1 = 0
      · have hD' : g0 ∈ reedMuller (Fin n) b := by simpa [h1'] using hD
        have := ih hD' h0'
        have h2 : 2 ^ b * (univ.filter fun y => g0 y = 1).card ≤ 2 ^ b *
            ((univ.filter fun y => g0 y = 1).card + (univ.filter fun y => g1 y = 1).card) :=
          Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
        rw [pow_succ, pow_succ]
        nlinarith
      have e0 := ih hg0 h0'
      have e1 := ih hg1 h1'
      rw [pow_succ]
      nlinarith

end Density

end B0162
