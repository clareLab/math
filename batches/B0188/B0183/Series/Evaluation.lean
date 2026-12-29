module

public import B0176.Series.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic

@[expose] public section

open B0176 B0176.Series

noncomputable section

namespace B0183

namespace Series

universe u v w

section Words

variable {X : Type w}

def consEmbedding : X × List X ↪ List X :=
  ⟨fun p => p.1 :: p.2, fun p q h => by
    obtain ⟨a, b⟩ := p
    obtain ⟨c, d⟩ := q
    simp only [List.cons.injEq] at h
    rw [h.1, h.2]⟩

def words (J : Finset X) : ℕ → Finset (List X)
  | 0 => {[]}
  | n + 1 => (J ×ˢ words J n).map consEmbedding

theorem mem_words {J : Finset X} : ∀ {n : ℕ} {w : List X},
    w ∈ words J n ↔ w.length = n ∧ ∀ x ∈ w, x ∈ J
  | 0, w => by cases w <;> simp [words]
  | n + 1, [] => by simp [words, consEmbedding]
  | n + 1, x :: w => by
    have ih := mem_words (J := J) (n := n) (w := w)
    rw [words, Finset.mem_map]
    constructor
    · rintro ⟨⟨a, b⟩, hab, he⟩
      obtain ⟨rfl, rfl⟩ := List.cons.inj (show a :: b = x :: w from he)
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      refine ⟨by simp [(ih.mp hb).1], fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ha
      · exact (ih.mp hb).2 z hz
    · rintro ⟨hl, hJ⟩
      refine ⟨(x, w), Finset.mem_product.mpr ⟨hJ x (by simp), ih.mpr ⟨by simpa using hl,
        fun z hz => hJ z (List.mem_cons_of_mem x hz)⟩⟩, rfl⟩

end Words

variable {R : Type u} [CommRing R] (I : Ideal R) {S : Type v} [Ring S] [Algebra R S]
  {X : Type w}

def adicLevel (h : ℕ) : Submodule R S := I ^ h • ⊤

variable {I}

theorem adicLevel_mono {h h' : ℕ} (hh : h ≤ h') :
    adicLevel (S := S) I h' ≤ adicLevel I h :=
  Submodule.smul_mono_left (Ideal.pow_le_pow_right hh)

theorem mul_mem_adicLevel_left {h : ℕ} (s : S) {x : S} (hx : x ∈ adicLevel I h) :
    s * x ∈ adicLevel I h := by
  refine Submodule.smul_induction_on hx (fun r hr t _ => ?_) (fun a b ha hb => ?_)
  · rw [mul_smul_comm]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  · rw [mul_add]
    exact add_mem ha hb

theorem mul_mem_adicLevel_right {h : ℕ} (s : S) {x : S} (hx : x ∈ adicLevel I h) :
    x * s ∈ adicLevel I h := by
  refine Submodule.smul_induction_on hx (fun r hr t _ => ?_) (fun a b ha hb => ?_)
  · rw [smul_mul_assoc]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  · rw [add_mul]
    exact add_mem ha hb

variable (I S X) in
structure NilpotentFamily where
  elem : X → S
  support : Finset X
  eq_zero : ∀ x ∉ support, elem x = 0
  nilpotent : ∀ h : ℕ, ∃ N : ℕ, ∀ w : List X, N ≤ w.length →
    (w.map elem).prod ∈ adicLevel I h

namespace NilpotentFamily

variable (y : NilpotentFamily I S X)

def term (n : ℕ) (f : Series R X) : S :=
  ∑ w ∈ words y.support n, f.coeff w • (w.map y.elem).prod

def partialSum (N : ℕ) (f : Series R X) : S :=
  ∑ n ∈ Finset.range N, y.term n f

def bound (h : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (h + 1), Classical.choose (y.nilpotent i)

theorem le_bound (h : ℕ) : Classical.choose (y.nilpotent h) ≤ y.bound h :=
  Finset.single_le_sum (f := fun i => Classical.choose (y.nilpotent i)) (fun _ _ => Nat.zero_le _)
    (Finset.self_mem_range_succ h)

theorem bound_mono {h h' : ℕ} (hh : h ≤ h') : y.bound h ≤ y.bound h' :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ hh))

theorem prod_mem {h : ℕ} {w : List X} (hw : y.bound h ≤ w.length) :
    (w.map y.elem).prod ∈ adicLevel I h :=
  Classical.choose_spec (y.nilpotent h) w ((y.le_bound h).trans hw)

theorem term_mem {h n : ℕ} (hn : y.bound h ≤ n) (f : Series R X) :
    y.term n f ∈ adicLevel I h := by
  refine Submodule.sum_mem _ fun w hw => Submodule.smul_mem _ _ (y.prod_mem ?_)
  rw [(mem_words.mp hw).1]
  exact hn

theorem partialSum_sub_mem {h N N' : ℕ} (hN : y.bound h ≤ N) (hN' : N ≤ N') (f : Series R X) :
    y.partialSum N' f - y.partialSum N f ∈ adicLevel I h := by
  unfold partialSum
  rw [← Finset.sum_range_add_sum_Ico _ hN', add_sub_cancel_left]
  exact Submodule.sum_mem _ fun n hn => y.term_mem (hN.trans (Finset.mem_Ico.mp hn).1) f

theorem term_add (n : ℕ) (f g : Series R X) : y.term n (f + g) = y.term n f + y.term n g := by
  simp only [term, coeff_add, add_smul, Finset.sum_add_distrib]

theorem partialSum_add (N : ℕ) (f g : Series R X) :
    y.partialSum N (f + g) = y.partialSum N f + y.partialSum N g := by
  simp only [partialSum, term_add, Finset.sum_add_distrib]

theorem term_mul (n : ℕ) (f g : Series R X) :
    y.term n (f * g) = ∑ i ∈ Finset.range (n + 1), y.term i f * y.term (n - i) g := by
  simp only [term, coeff_mul, Finset.sum_smul]
  rw [Finset.sum_comm' (t' := Finset.range (n + 1)) (s' := fun _ => words y.support n)
    (h := by
      intro w i
      constructor
      · rintro ⟨hw, hi⟩
        exact ⟨hw, by rwa [(mem_words.mp hw).1] at hi⟩
      · rintro ⟨hw, hi⟩
        exact ⟨hw, by rwa [(mem_words.mp hw).1]⟩)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun w => (w.take i, w.drop i)) (fun p => p.1 ++ p.2) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    obtain ⟨hl, hJ⟩ := mem_words.mp hw
    refine Finset.mem_product.mpr ⟨mem_words.mpr ⟨?_, ?_⟩, mem_words.mpr ⟨?_, ?_⟩⟩
    · rw [List.length_take, hl, Nat.min_eq_left hi']
    · exact fun x hx => hJ x (List.mem_of_mem_take hx)
    · rw [List.length_drop, hl]
    · exact fun x hx => hJ x (List.mem_of_mem_drop hx)
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    obtain ⟨l1, J1⟩ := mem_words.mp h1
    obtain ⟨l2, J2⟩ := mem_words.mp h2
    refine mem_words.mpr ⟨?_, ?_⟩
    · rw [List.length_append, l1, l2]
      omega
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact J1 x hx
      · exact J2 x hx
  · intro w _
    exact List.take_append_drop i w
  · intro p hp
    obtain ⟨h1, _⟩ := Finset.mem_product.mp hp
    have l1 := (mem_words.mp h1).1
    ext1
    · exact List.take_left' l1
    · exact List.drop_left' l1
  · intro w _
    have hprod : (w.map y.elem).prod =
        ((w.take i).map y.elem).prod * ((w.drop i).map y.elem).prod := by
      rw [← List.prod_append, ← List.map_append, List.take_append_drop]
    dsimp only
    rw [hprod, smul_mul_smul_comm]

theorem partialSum_mul (N : ℕ) (f g : Series R X) :
    y.partialSum N (f * g) =
      ∑ j ∈ Finset.range N, y.term j f * y.partialSum (N - j) g := by
  rcases N with _ | N
  · simp [partialSum]
  simp only [partialSum, term_mul, Finset.mul_sum]
  rw [sum_range_triangle N (fun j i => y.term j f * y.term (i - j) g)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [show N + 1 - j = N - j + 1 by omega]
  exact Finset.sum_congr rfl fun k _ => by rw [Nat.add_sub_cancel_left]

theorem term_one_zero : y.term 0 (1 : Series R X) = 1 := by
  simp [term, words, coeff_one]

theorem term_one_succ (n : ℕ) : y.term (n + 1) (1 : Series R X) = 0 := by
  refine Finset.sum_eq_zero fun w hw => ?_
  rw [coeff_one, (mem_words.mp hw).1]
  simp

theorem partialSum_one {N : ℕ} (hN : 1 ≤ N) : y.partialSum N (1 : Series R X) = 1 := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [partialSum, Finset.sum_range_succ', Finset.sum_eq_zero fun n _ => y.term_one_succ n,
    zero_add, term_one_zero]

theorem term_C_zero (r : R) : y.term 0 (C r : Series R X) = algebraMap R S r := by
  simp [term, words, coeff_C, Algebra.algebraMap_eq_smul_one]

theorem term_C_succ (n : ℕ) (r : R) : y.term (n + 1) (C r : Series R X) = 0 := by
  refine Finset.sum_eq_zero fun w hw => ?_
  rw [coeff_C, (mem_words.mp hw).1]
  simp

theorem partialSum_C {N : ℕ} (hN : 1 ≤ N) (r : R) :
    y.partialSum N (C r : Series R X) = algebraMap R S r := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [partialSum, Finset.sum_range_succ', Finset.sum_eq_zero fun n _ => y.term_C_succ n r,
    zero_add, term_C_zero]

variable [IsAdicComplete I S]

theorem exists_limit (f : Series R X) :
    ∃ L : S, ∀ h, L - y.partialSum (y.bound h) f ∈ adicLevel I h := by
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := I) (M := S) inferInstance
    (f := fun h => y.partialSum (y.bound h) f) (by
      intro m n hmn
      rw [SModEq.sub_mem, ← neg_sub, neg_mem_iff]
      exact y.partialSum_sub_mem le_rfl (y.bound_mono hmn) f)
  refine ⟨L, fun h => ?_⟩
  rw [← neg_sub, neg_mem_iff, ← SModEq.sub_mem]
  exact hL h

def evalFun (f : Series R X) : S := Classical.choose (y.exists_limit f)

theorem evalFun_sub_mem {h N : ℕ} (hN : y.bound h ≤ N) (f : Series R X) :
    y.evalFun f - y.partialSum N f ∈ adicLevel I h := by
  have h1 := Classical.choose_spec (y.exists_limit f) h
  have h2 := y.partialSum_sub_mem le_rfl hN f
  rw [← sub_sub_sub_cancel_right _ _ (y.partialSum (y.bound h) f)]
  exact sub_mem h1 h2

theorem eq_evalFun {z : S} {f : Series R X}
    (hz : ∀ h, ∃ N, y.bound h ≤ N ∧ z - y.partialSum N f ∈ adicLevel I h) :
    z = y.evalFun f := by
  rw [← sub_eq_zero]
  refine IsHausdorff.haus (I := I) inferInstance _ fun h => ?_
  obtain ⟨N, hN, hzN⟩ := hz h
  rw [SModEq.sub_mem, sub_zero, ← sub_sub_sub_cancel_right _ _ (y.partialSum N f)]
  exact sub_mem hzN (y.evalFun_sub_mem hN f)

theorem evalFun_mul (f g : Series R X) :
    y.evalFun (f * g) = y.evalFun f * y.evalFun g := by
  symm
  refine y.eq_evalFun fun h => ⟨2 * y.bound h, by omega, ?_⟩
  set M := y.bound h
  rw [partialSum_mul]
  have hE : y.evalFun f * y.evalFun g -
      ∑ j ∈ Finset.range (2 * M), y.term j f * y.evalFun g ∈ adicLevel I h := by
    rw [← Finset.sum_mul, ← sub_mul]
    exact mul_mem_adicLevel_right _ (y.evalFun_sub_mem (h := h) (N := 2 * M) (by omega) f)
  rw [← sub_sub_sub_cancel_right _ _ (∑ j ∈ Finset.range (2 * M), y.term j f * y.evalFun g)]
  refine sub_mem hE ?_
  rw [← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun j hj => ?_
  rw [← mul_sub, ← neg_sub, mul_neg, neg_mem_iff]
  have hj' := Finset.mem_range.mp hj
  by_cases hjM : j < M
  · exact mul_mem_adicLevel_left _ (y.evalFun_sub_mem (h := h) (N := 2 * M - j) (by omega) g)
  · exact mul_mem_adicLevel_right _ (y.term_mem (h := h) (n := j) (by omega) f)

theorem evalFun_add (f g : Series R X) :
    y.evalFun (f + g) = y.evalFun f + y.evalFun g := by
  symm
  refine y.eq_evalFun fun h => ⟨y.bound h, le_rfl, ?_⟩
  rw [partialSum_add, add_sub_add_comm]
  exact add_mem (y.evalFun_sub_mem le_rfl f) (y.evalFun_sub_mem le_rfl g)

theorem evalFun_C (r : R) : y.evalFun (C r : Series R X) = algebraMap R S r := by
  symm
  refine y.eq_evalFun fun h => ⟨y.bound h + 1, by omega, ?_⟩
  rw [partialSum_C _ (by omega), sub_self]
  exact zero_mem _

theorem evalFun_one : y.evalFun (1 : Series R X) = 1 := by
  symm
  refine y.eq_evalFun fun h => ⟨y.bound h + 1, by omega, ?_⟩
  rw [partialSum_one _ (by omega), sub_self]
  exact zero_mem _

def eval : Series R X →+* S where
  toFun := y.evalFun
  map_one' := y.evalFun_one
  map_mul' := y.evalFun_mul
  map_zero' := by
    symm
    refine y.eq_evalFun fun h => ⟨y.bound h, le_rfl, ?_⟩
    rw [show y.partialSum (y.bound h) (0 : Series R X) = 0 by simp [partialSum, term],
      sub_zero]
    exact zero_mem _
  map_add' := y.evalFun_add

theorem eval_apply (f : Series R X) : y.eval f = y.evalFun f := rfl

theorem eval_C (r : R) : y.eval (C r : Series R X) = algebraMap R S r := y.evalFun_C r

theorem eval_sub_partialSum_mem {h N : ℕ} (hN : y.bound h ≤ N) (f : Series R X) :
    y.eval f - y.partialSum N f ∈ adicLevel I h :=
  y.evalFun_sub_mem hN f


end NilpotentFamily

theorem words_mono {J J' : Finset X} (h : J ⊆ J') (n : ℕ) : words J n ⊆ words J' n :=
  fun _ hw => mem_words.mpr ⟨(mem_words.mp hw).1, fun x hx => h ((mem_words.mp hw).2 x hx)⟩

theorem map_mem_adicLevel {S' : Type*} [Ring S'] [Algebra R S'] (φ : S →ₐ[R] S') {h : ℕ}
    {x : S} (hx : x ∈ adicLevel I h) : φ x ∈ adicLevel I h := by
  refine Submodule.smul_induction_on hx (fun r hr t _ => ?_) (fun a b ha hb => ?_)
  · rw [map_smul]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  · rw [map_add]
    exact add_mem ha hb

namespace NilpotentFamily

def withSupport [DecidableEq X] (y : NilpotentFamily I S X) (J : Finset X) :
    NilpotentFamily I S X where
  elem := y.elem
  support := y.support ∪ J
  eq_zero x hx := y.eq_zero x fun h => hx (Finset.mem_union_left J h)
  nilpotent := y.nilpotent

theorem term_eq_of_subset {y y' : NilpotentFamily I S X} (he : y.elem = y'.elem)
    (hs : y.support ⊆ y'.support) (n : ℕ) (f : Series R X) : y.term n f = y'.term n f := by
  unfold term
  rw [he]
  refine Finset.sum_subset (words_mono hs n) fun w hw hnot => ?_
  have hx : ∃ x ∈ w, x ∉ y.support := by
    by_contra hc
    exact hnot (mem_words.mpr ⟨(mem_words.mp hw).1, fun x hx => by
      by_contra h'
      exact hc ⟨x, hx, h'⟩⟩)
  obtain ⟨x, hxw, hxs⟩ := hx
  have h0 : y'.elem x = 0 := by rw [← he]; exact y.eq_zero x hxs
  rw [List.prod_eq_zero (List.mem_map.mpr ⟨x, hxw, h0⟩), smul_zero]

theorem partialSum_withSupport [DecidableEq X] (y : NilpotentFamily I S X) (J : Finset X)
    (N : ℕ) (f : Series R X) : (y.withSupport J).partialSum N f = y.partialSum N f := by
  unfold partialSum
  exact Finset.sum_congr rfl fun n _ =>
    (term_eq_of_subset (y := y) (y' := y.withSupport J) rfl Finset.subset_union_left n f).symm

theorem bound_withSupport [DecidableEq X] (y : NilpotentFamily I S X) (J : Finset X) (h : ℕ) :
    (y.withSupport J).bound h = y.bound h := rfl

theorem map_partialSum {S' : Type*} [Ring S'] [Algebra R S'] (φ : S →ₐ[R] S')
    (y : NilpotentFamily I S X) (y' : NilpotentFamily I S' X) (he : y'.elem = φ ∘ y.elem)
    (hs : y'.support = y.support) (N : ℕ) (f : Series R X) :
    φ (y.partialSum N f) = y'.partialSum N f := by
  simp only [partialSum, term, map_sum, map_smul, map_list_prod, List.map_map, he, hs]

variable [IsAdicComplete I S]

theorem eval_withSupport [DecidableEq X] (y : NilpotentFamily I S X) (J : Finset X)
    (f : Series R X) : (y.withSupport J).eval f = y.eval f := by
  refine y.eq_evalFun fun h => ⟨y.bound h, le_rfl, ?_⟩
  rw [← y.partialSum_withSupport J]
  exact (y.withSupport J).eval_sub_partialSum_mem le_rfl f

theorem eval_congr {y y' : NilpotentFamily I S X} (he : y.elem = y'.elem) (f : Series R X) :
    y.eval f = y'.eval f := by
  classical
  rw [← y.eval_withSupport y'.support, ← y'.eval_withSupport y.support]
  refine (y'.withSupport y.support).eq_evalFun fun h => ⟨y.bound h + y'.bound h, by
    rw [bound_withSupport]; omega, ?_⟩
  have hp : (y.withSupport y'.support).partialSum (y.bound h + y'.bound h) f =
      (y'.withSupport y.support).partialSum (y.bound h + y'.bound h) f := by
    unfold partialSum
    refine Finset.sum_congr rfl fun n _ => term_eq_of_subset (y := y.withSupport y'.support)
      (y' := y'.withSupport y.support) he ?_ n f
    exact (Finset.union_comm _ _).subset
  rw [← hp]
  exact (y.withSupport y'.support).eval_sub_partialSum_mem (by rw [bound_withSupport]; omega) f

theorem map_eval {S' : Type*} [Ring S'] [Algebra R S'] [IsAdicComplete I S']
    (φ : S →ₐ[R] S') (y : NilpotentFamily I S X) (y' : NilpotentFamily I S' X)
    (he : y'.elem = φ ∘ y.elem) (f : Series R X) : φ (y.eval f) = y'.eval f := by
  classical
  rw [← y.eval_withSupport y'.support, ← y'.eval_withSupport y.support]
  refine (y'.withSupport y.support).eq_evalFun fun h => ⟨y.bound h + y'.bound h, by
    rw [bound_withSupport]; omega, ?_⟩
  rw [← map_partialSum φ (y.withSupport y'.support) (y'.withSupport y.support) he
    (Finset.union_comm y'.support y.support), ← map_sub]
  exact map_mem_adicLevel φ
    ((y.withSupport y'.support).eval_sub_partialSum_mem (by rw [bound_withSupport]; omega) f)

end NilpotentFamily

end Series

end B0183
