module

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace B0163

open MvPolynomial

variable {k : Type*} [Field k] {σ : Type*} {K : Type*} [Field K]
  [Algebra (MvPolynomial σ k) K] [IsFractionRing (MvPolynomial σ k) K]

theorem algebraMap_ne_zero_of_eval_ne_zero {c : σ → k} {q : MvPolynomial σ k}
    (hq : eval c q ≠ 0) : algebraMap (MvPolynomial σ k) K q ≠ 0 := by
  intro h
  have : q = 0 := IsFractionRing.injective (MvPolynomial σ k) K (by rw [h, map_zero])
  rw [this, map_zero] at hq
  exact hq rfl

variable (K) in
def regularAt (c : σ → k) : Subring K where
  carrier := {x | ∃ p q : MvPolynomial σ k, eval c q ≠ 0 ∧
    x = algebraMap (MvPolynomial σ k) K p / algebraMap (MvPolynomial σ k) K q}
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨p, q, hq, rfl⟩ ⟨p', q', hq', rfl⟩
    refine ⟨p * q' + p' * q, q * q', by simp [hq, hq'], ?_⟩
    have h1 := algebraMap_ne_zero_of_eval_ne_zero (K := K) hq
    have h2 := algebraMap_ne_zero_of_eval_ne_zero (K := K) hq'
    rw [div_add_div _ _ h1 h2]
    simp only [map_add, map_mul]
    ring
  mul_mem' := by
    rintro _ _ ⟨p, q, hq, rfl⟩ ⟨p', q', hq', rfl⟩
    refine ⟨p * p', q * q', by simp [hq, hq'], ?_⟩
    simp only [map_mul]
    rw [div_mul_div_comm]
  neg_mem' := by
    rintro _ ⟨p, q, hq, rfl⟩
    exact ⟨-p, q, hq, by simp [neg_div]⟩

theorem mem_regularAt {c : σ → k} {x : K} : x ∈ regularAt K c ↔ ∃ p q : MvPolynomial σ k,
    eval c q ≠ 0 ∧ x = algebraMap (MvPolynomial σ k) K p / algebraMap (MvPolynomial σ k) K q :=
  Iff.rfl

theorem algebraMap_mem_regularAt (c : σ → k) (p : MvPolynomial σ k) :
    algebraMap (MvPolynomial σ k) K p ∈ regularAt K c :=
  ⟨p, 1, by simp, by simp⟩

theorem eval_div_eq_of_eq {c : σ → k} {p q p' q' : MvPolynomial σ k} (hq : eval c q ≠ 0)
    (hq' : eval c q' ≠ 0)
    (h : algebraMap (MvPolynomial σ k) K p / algebraMap (MvPolynomial σ k) K q =
      algebraMap (MvPolynomial σ k) K p' / algebraMap (MvPolynomial σ k) K q') :
    eval c p / eval c q = eval c p' / eval c q' := by
  have h1 := algebraMap_ne_zero_of_eval_ne_zero (K := K) hq
  have h2 := algebraMap_ne_zero_of_eval_ne_zero (K := K) hq'
  rw [div_eq_div_iff h1 h2, ← map_mul, ← map_mul] at h
  have h3 := congrArg (eval c) (IsFractionRing.injective (MvPolynomial σ k) K h)
  simp only [map_mul] at h3
  rw [div_eq_div_iff hq hq', h3]

open Classical in
variable (K) in
noncomputable def evalAt (c : σ → k) (x : K) : k :=
  if h : x ∈ regularAt K c then eval c h.choose / eval c h.choose_spec.choose else 0

theorem evalAt_eq {c : σ → k} {x : K} {p q : MvPolynomial σ k} (hq : eval c q ≠ 0)
    (hx : x = algebraMap (MvPolynomial σ k) K p / algebraMap (MvPolynomial σ k) K q) :
    evalAt K c x = eval c p / eval c q := by
  have hmem : x ∈ regularAt K c := ⟨p, q, hq, hx⟩
  unfold evalAt
  rw [dite_eq_left hmem]
  obtain ⟨hq', hx'⟩ := hmem.choose_spec.choose_spec
  exact eval_div_eq_of_eq hq' hq (hx'.symm.trans hx)

theorem evalAt_algebraMap (c : σ → k) (p : MvPolynomial σ k) :
    evalAt K c (algebraMap (MvPolynomial σ k) K p) = eval c p := by
  rw [evalAt_eq (p := p) (q := 1) (by simp) (by simp)]
  simp

variable (K) in
noncomputable def evalAtHom (c : σ → k) : regularAt K c →+* k where
  toFun x := evalAt K c x
  map_one' := by
    rw [Subring.coe_one, ← map_one (algebraMap (MvPolynomial σ k) K), evalAt_algebraMap, map_one]
  map_mul' x y := by
    obtain ⟨p, q, hq, hx⟩ := mem_regularAt.1 x.2
    obtain ⟨p', q', hq', hy⟩ := mem_regularAt.1 y.2
    have hxy : ((x * y : regularAt K c) : K) = algebraMap (MvPolynomial σ k) K (p * p') /
        algebraMap (MvPolynomial σ k) K (q * q') := by
      rw [Subring.coe_mul, hx, hy, map_mul, map_mul, div_mul_div_comm]
    rw [evalAt_eq (by simp [hq, hq']) hxy, evalAt_eq hq hx, evalAt_eq hq' hy, map_mul, map_mul,
      div_mul_div_comm]
  map_zero' := by
    rw [Subring.coe_zero, ← map_zero (algebraMap (MvPolynomial σ k) K), evalAt_algebraMap, map_zero]
  map_add' x y := by
    obtain ⟨p, q, hq, hx⟩ := mem_regularAt.1 x.2
    obtain ⟨p', q', hq', hy⟩ := mem_regularAt.1 y.2
    have h1 := algebraMap_ne_zero_of_eval_ne_zero (K := K) hq
    have h2 := algebraMap_ne_zero_of_eval_ne_zero (K := K) hq'
    have hxy : ((x + y : regularAt K c) : K) = algebraMap (MvPolynomial σ k) K (p * q' + q * p') /
        algebraMap (MvPolynomial σ k) K (q * q') := by
      rw [Subring.coe_add, hx, hy, div_add_div _ _ h1 h2]
      simp only [map_add, map_mul]
    rw [evalAt_eq (by simp [hq, hq']) hxy, evalAt_eq hq hx, evalAt_eq hq' hy,
      div_add_div _ _ hq hq']
    simp only [map_add, map_mul]

theorem evalAtHom_apply (c : σ → k) (x : regularAt K c) : evalAtHom K c x = evalAt K c x :=
  rfl

theorem exists_eval_ne_zero [Infinite k] (s : Finset (MvPolynomial σ k)) (hs : ∀ q ∈ s, q ≠ 0) :
    ∃ c : σ → k, ∀ q ∈ s, eval c q ≠ 0 := by
  classical
  have hprod : s.prod id ≠ 0 := Finset.prod_ne_zero_iff.2 hs
  by_contra hcon
  push Not at hcon
  apply hprod
  apply MvPolynomial.funext
  intro c
  obtain ⟨q, hq, hqc⟩ := hcon c
  rw [map_zero, map_prod]
  exact Finset.prod_eq_zero hq hqc

end B0163
