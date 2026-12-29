module

public import B0183.Series.WordPolynomial
public import B0176.Series.Map
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

open B0176 B0176.Series

noncomputable section

namespace B0183.Series

universe u v w

variable {k : Type u} [Field k] {K : Type v} [Field K] {X : Type w}

def weightedShift (m : ℕ) (g : ℕ × X → K) (x : X) : Module.End K (Fin m → K) where
  toFun z i := if h : i.val + 1 < m then g (i.val, x) * z ⟨i.val + 1, h⟩ else 0
  map_add' z y := by
    funext i
    simp only [Pi.add_apply]
    split <;> simp [mul_add]
  map_smul' c z := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split <;> simp [mul_left_comm]

theorem prod_weightedShift (m : ℕ) (g : ℕ × X → K) (l : List X) (z : Fin m → K) (i : Fin m) :
    (l.map (weightedShift m g)).prod z i =
      if h : i.val + l.length < m then
        MvPolynomial.eval g (wordPolynomial K i.val l) * z ⟨i.val + l.length, h⟩ else 0 := by
  induction l generalizing i with
  | nil => simp [wordPolynomial]
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    simp only [weightedShift, LinearMap.coe_mk, AddHom.coe_mk, List.length_cons]
    split_ifs with h h' h'
    · have h1 := ih ⟨i.val + 1, h⟩
      simp only [show i.val + 1 + l.length = i.val + (l.length + 1) by omega,
        dite_eq_left h'] at h1
      rw [h1, wordPolynomial, map_mul, MvPolynomial.eval_X, mul_assoc]
    · have h1 := ih ⟨i.val + 1, h⟩
      rw [dite_eq_right (show ¬(i.val + 1 + l.length < m) by omega)] at h1
      rw [h1, mul_zero]
    · omega
    · rfl

open scoped Classical in
def shiftFamily (m : ℕ) (J : Finset X) (g : ℕ × X → K) :
    NilpotentFamily (⊥ : Ideal K) (Module.End K (Fin m → K)) X where
  elem x := if x ∈ J then weightedShift m g x else 0
  support := J
  eq_zero x hx := ite_eq_right hx
  nilpotent h := by
    refine ⟨m, fun l hl => ?_⟩
    suffices (l.map fun x => if x ∈ J then weightedShift m g x else 0).prod = 0 by
      rw [this]
      exact zero_mem _
    by_cases hJ : ∀ x ∈ l, x ∈ J
    · rw [List.map_congr_left (g := weightedShift m g) fun x hx => ite_eq_left (hJ x hx)]
      exact LinearMap.ext fun z => funext fun i => by
        rw [prod_weightedShift, dite_eq_right (by omega)]
        rfl
    push Not at hJ
    obtain ⟨x, hx, hn⟩ := hJ
    exact List.prod_eq_zero (List.mem_map.mpr ⟨x, hx, ite_eq_right hn⟩)

variable [Algebra k K] (m : ℕ) (J : Finset X) (g : ℕ × X → K)

def shiftEvaluation : Series k X →+* Module.End K (Fin m → K) :=
  (shiftFamily m J g).eval.comp (mapRingHom (algebraMap k K))

theorem shiftEvaluation_C (c : k) (z : Fin m → K) :
    shiftEvaluation m J g (C c) z = algebraMap k K c • z := by
  have he : mapRingHom (algebraMap k K) (C c : Series k X) = C (algebraMap k K c) :=
    map_C _ _
  rw [shiftEvaluation, RingHom.comp_apply, he, NilpotentFamily.eval_C]
  rfl

theorem shiftEvaluation_apply (f : Series k X) (z : Fin m → K) (i : Fin m) :
    shiftEvaluation m J g f z i =
      ∑ n ∈ Finset.range ((shiftFamily m J g).bound 1 + m),
        if h : i.val + n < m then
          MvPolynomial.aeval g (homogeneousPolynomial J f i.val n) *
            z ⟨i.val + n, h⟩ else 0 := by
  classical
  let y := shiftFamily m J g
  let F := mapRingHom (algebraMap k K) f
  have he := y.eval_sub_partialSum_mem (h := 1) (N := y.bound 1 + m)
    (Nat.le_add_right _ _) F
  rw [adicLevel, pow_one] at he
  have he : y.eval F = y.partialSum (y.bound 1 + m) F := by
    refine sub_eq_zero.mp (Submodule.smul_induction_on he (fun r hr s _ => ?_)
      fun _ _ ha hb => by rw [ha, hb, add_zero])
    rw [Ideal.mem_bot.mp hr, zero_smul]
  change y.eval F z i = _
  rw [he, NilpotentFamily.partialSum, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [NilpotentFamily.term, LinearMap.sum_apply, Finset.sum_apply, homogeneousPolynomial,
    map_sum]
  split_ifs with h
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl => ?_
    obtain ⟨hl', hJ⟩ := mem_words.mp hl
    have hmap : l.map y.elem = l.map (weightedShift m g) :=
      List.map_congr_left fun x hx => ite_eq_left (hJ x hx)
    have hw : ∀ j, MvPolynomial.eval g (wordPolynomial K j l) =
        MvPolynomial.aeval g (wordPolynomial k j l) := by
      clear hmap hJ hl' hl
      induction l with
      | nil => simp [wordPolynomial]
      | cons x l ih =>
        intro j
        rw [wordPolynomial, wordPolynomial, map_mul, map_mul, MvPolynomial.eval_X,
          MvPolynomial.aeval_X, ih]
    rw [hmap, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, prod_weightedShift, hw]
    subst n
    rw [dite_eq_left h, map_mul, MvPolynomial.aeval_C, mul_assoc]
    rfl
  · refine Finset.sum_eq_zero fun l hl => ?_
    obtain ⟨hl', hJ⟩ := mem_words.mp hl
    have hmap : l.map y.elem = l.map (weightedShift m g) :=
      List.map_congr_left fun x hx => ite_eq_left (hJ x hx)
    rw [hmap, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, prod_weightedShift,
      dite_eq_right (by omega), mul_zero]

end B0183.Series
