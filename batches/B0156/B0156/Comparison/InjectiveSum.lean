module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace B0156

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {M : Type*} [AddCommGroup M] [Module ℂ M]
  {k : ℕ}

noncomputable def injectiveSum (w : (Fin k → V) → ℂ) (G : (Fin k → V) → M) : M :=
  ∑ f : Fin k → V, if Function.Injective f then w f • G f else 0

lemma injectiveSum_comp (σ : Equiv.Perm (Fin k)) (w : (Fin k → V) → ℂ)
    (G : (Fin k → V) → M) :
    injectiveSum (fun f => w (f ∘ σ)) (fun f => G (f ∘ σ)) = injectiveSum w G := by
  unfold injectiveSum
  refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl V)) _ _ fun f => ?_
  have e : (Equiv.arrowCongr σ.symm (Equiv.refl V)) f = f ∘ σ := by
    ext i
    simp [Equiv.arrowCongr_apply]
  rw [e]
  simp only [Equiv.injective_comp]

lemma injectiveSum_congr {w w' : (Fin k → V) → ℂ} {G G' : (Fin k → V) → M}
    (h : ∀ f, Function.Injective f → w f • G f = w' f • G' f) :
    injectiveSum w G = injectiveSum w' G' := by
  unfold injectiveSum
  refine sum_congr rfl fun f _ => ?_
  split_ifs with hf
  · exact h f hf
  · rfl

lemma injectiveSum_add (w : (Fin k → V) → ℂ) (G₁ G₂ : (Fin k → V) → M) :
    injectiveSum w (fun f => G₁ f + G₂ f) = injectiveSum w G₁ + injectiveSum w G₂ := by
  unfold injectiveSum
  rw [← sum_add_distrib]
  refine sum_congr rfl fun f _ => ?_
  split_ifs <;> simp [smul_add]

lemma injectiveSum_sub (w : (Fin k → V) → ℂ) (G₁ G₂ : (Fin k → V) → M) :
    injectiveSum w (fun f => G₁ f - G₂ f) = injectiveSum w G₁ - injectiveSum w G₂ := by
  unfold injectiveSum
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun f _ => ?_
  split_ifs <;> simp [smul_sub]

lemma injectiveSum_smul (w : (Fin k → V) → ℂ) (a : ℂ) (G : (Fin k → V) → M) :
    injectiveSum w (fun f => a • G f) = a • injectiveSum w G := by
  unfold injectiveSum
  rw [smul_sum]
  refine sum_congr rfl fun f _ => ?_
  split_ifs <;> simp [smul_comm a]

lemma injectiveSum_weight_add (w₁ w₂ : (Fin k → V) → ℂ) (G : (Fin k → V) → M) :
    injectiveSum (fun f => w₁ f + w₂ f) G = injectiveSum w₁ G + injectiveSum w₂ G := by
  unfold injectiveSum
  rw [← sum_add_distrib]
  refine sum_congr rfl fun f _ => ?_
  split_ifs <;> simp [add_smul]

lemma injectiveSum_weight_smul (w : (Fin k → V) → ℂ) (a : ℂ) (G : (Fin k → V) → M) :
    injectiveSum (fun f => a * w f) G = a • injectiveSum w G := by
  unfold injectiveSum
  rw [smul_sum]
  refine sum_congr rfl fun f _ => ?_
  split_ifs <;> simp [mul_smul]

omit [DecidableEq V] in
lemma sum_fin_succ_arrow {N : Type*} [AddCommMonoid N] (F : (Fin (k + 1) → V) → N) :
    ∑ f, F f = ∑ t, ∑ g : Fin k → V, F (Fin.cons t g) := by
  rw [← (Fin.consEquiv fun _ => V).sum_comp, Fintype.sum_prod_type]
  rfl

lemma injectiveSum_weight_sub (w₁ w₂ : (Fin k → V) → ℂ) (G : (Fin k → V) → M) :
    injectiveSum (fun f => w₁ f - w₂ f) G = injectiveSum w₁ G - injectiveSum w₂ G := by
  unfold injectiveSum
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun f _ => ?_
  split_ifs <;> simp [sub_smul]

lemma sum_eq_sum_add_sum_ite_mem_image (c : V → ℂ) {g : Fin k → V} (hg : Function.Injective g) :
    ∑ t, c t = ∑ i, c (g i) + ∑ t, (if t ∈ univ.image g then 0 else c t) := by
  have h1 : ∑ t, (if t ∈ univ.image g then c t else 0) = ∑ i, c (g i) := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_image fun a _ b _ h => hg h]
  rw [← h1, ← sum_add_distrib]
  exact sum_congr rfl fun t _ => by split_ifs <;> simp

lemma sum_ite_mem_image_eq (c : V → ℂ) (hc : ∑ t, c t = 0) {g : Fin k → V}
    (hg : Function.Injective g) :
    ∑ t, (if t ∈ univ.image g then 0 else c t) = -∑ i, c (g i) := by
  have h2 := sum_eq_sum_add_sum_ite_mem_image c hg
  rw [hc] at h2
  linear_combination -h2

omit [Fintype V] in
lemma injective_cons_iff {t : V} {g : Fin k → V} :
    Function.Injective (Fin.cons t g : Fin (k + 1) → V) ↔
      t ∉ univ.image g ∧ Function.Injective g := by
  rw [Fin.cons_injective_iff]
  simp

lemma injectiveSum_tail_eq (c : V → ℂ) (G : (Fin k → V) → M) :
    injectiveSum (fun f : Fin (k + 1) → V => ∏ i, c (f i)) (fun f => G (Fin.tail f)) =
      injectiveSum (fun g => ∏ i, c (g i))
        (fun g => (∑ t, if t ∈ univ.image g then 0 else c t) • G g) := by
  unfold injectiveSum
  rw [sum_fin_succ_arrow, sum_comm]
  refine sum_congr rfl fun g _ => ?_
  simp only [injective_cons_iff, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail_cons]
  by_cases hg : Function.Injective g
  · simp only [hg, and_true, ↓reduceIte]
    have e : ∀ t, (if t ∉ univ.image g then (c t * ∏ i, c (g i)) • G g else 0) =
        (if t ∈ univ.image g then 0 else c t) • (∏ i, c (g i)) • G g := by
      intro t
      split_ifs <;> simp_all [mul_smul]
    rw [sum_congr rfl fun t _ => e t, ← sum_smul, smul_comm]
  · simp [hg]

lemma injectiveSum_tail (c : V → ℂ) (hc : ∑ t, c t = 0) (G : (Fin k → V) → M) :
    injectiveSum (fun f : Fin (k + 1) → V => ∏ i, c (f i)) (fun f => G (Fin.tail f)) =
      -injectiveSum (fun g => ∏ i, c (g i)) (fun g => (∑ i, c (g i)) • G g) := by
  rw [injectiveSum_tail_eq, ← neg_one_smul ℂ (injectiveSum _ _), ← injectiveSum_smul]
  refine injectiveSum_congr fun g hg => ?_
  rw [sum_ite_mem_image_eq c hc hg, neg_one_smul, neg_smul]

lemma injectiveSum_tail_add (c : V → ℂ) (G : (Fin k → V) → M) :
    (∑ t, c t) • injectiveSum (fun g => ∏ i, c (g i)) G =
      injectiveSum (fun g => ∏ i, c (g i)) (fun g => (∑ i, c (g i)) • G g) +
        injectiveSum (fun f : Fin (k + 1) → V => ∏ i, c (f i)) (fun f => G (Fin.tail f)) := by
  rw [injectiveSum_tail_eq, ← injectiveSum_add, ← injectiveSum_smul]
  refine injectiveSum_congr fun g hg => ?_
  rw [sum_eq_sum_add_sum_ite_mem_image c hg, add_smul]

lemma injectiveSum_head (c : V → ℂ) {x : V} (hx : c x = 0) (D : ℂ) (G : (Fin (k + 1) → V) → M) :
    injectiveSum (fun f : Fin (k + 1) → V => (if f 0 = x then D else 0) *
      ∏ i : Fin k, c (f i.succ)) G =
      D • injectiveSum (fun g => ∏ i, c (g i)) (fun g => G (Fin.cons x g)) := by
  unfold injectiveSum
  rw [sum_fin_succ_arrow, smul_sum, Finset.sum_eq_single x]
  · refine sum_congr rfl fun g _ => ?_
    simp only [Fin.cons_zero, Fin.cons_succ, ↓reduceIte, injective_cons_iff]
    by_cases hg : Function.Injective g
    · by_cases hxg : x ∈ univ.image g
      · obtain ⟨i, -, hi⟩ := mem_image.mp hxg
        have h0 : ∏ j, c (g j) = 0 := prod_eq_zero (mem_univ i) (by rw [hi, hx])
        simp [h0]
      · simp [hxg, hg, mul_smul]
    · simp [hg]
  · intro t _ ht
    exact sum_eq_zero fun g _ => by simp [ht]
  · simp

lemma injectiveSum_one (w : (Fin 1 → V) → ℂ) (G : (Fin 1 → V) → M) :
    injectiveSum w G = ∑ t, w ![t] • G ![t] := by
  unfold injectiveSum
  rw [sum_fin_succ_arrow]
  refine sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_unique]
  have e : (Fin.cons t (default : Fin 0 → V) : Fin 1 → V) = ![t] := by
    funext a
    fin_cases a
    rfl
  have hi : Function.Injective ![t] := fun a b _ => Subsingleton.elim a b
  rw [e]
  simp only [hi, ↓reduceIte]

lemma injectiveSum_two (w : (Fin 2 → V) → ℂ) (G : (Fin 2 → V) → M) :
    injectiveSum w G = ∑ i, ∑ j, if i = j then 0 else w ![i, j] • G ![i, j] := by
  unfold injectiveSum
  rw [sum_fin_succ_arrow]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_fin_succ_arrow]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_unique]
  have e : (Fin.cons i (Fin.cons j (default : Fin 0 → V)) : Fin 2 → V) = ![i, j] := by
    funext a
    fin_cases a <;> rfl
  rw [e]
  have hinj : Function.Injective ![i, j] ↔ ¬i = j := by
    constructor
    · intro h hij
      exact absurd (@h 0 1 (by simp [hij])) (by decide)
    · intro hij a b hab
      fin_cases a <;> fin_cases b <;> simp_all
  simp only [hinj, ite_not]

omit [Fintype V] [DecidableEq V] in
lemma injective_three_iff {i j l : V} :
    Function.Injective ![i, j, l] ↔ ¬(i = j ∨ l = i ∨ l = j) := by
  constructor
  · intro h hc
    rcases hc with e | e | e
    · exact absurd (@h 0 1 (by simp [e])) (by decide)
    · exact absurd (@h 2 0 (by simp [e])) (by decide)
    · exact absurd (@h 2 1 (by simp [e])) (by decide)
  · intro hc a b hab
    simp only [not_or] at hc
    fin_cases a <;> fin_cases b <;> simp_all

omit [Fintype V] [DecidableEq V] in
lemma injective_four_iff {i j k l : V} :
    Function.Injective ![i, j, k, l] ↔
      ¬(i = j ∨ k = i ∨ k = j ∨ l = i ∨ l = j ∨ k = l) := by
  constructor
  · intro h hc
    rcases hc with e | e | e | e | e | e
    · exact absurd (@h 0 1 (by simp [e])) (by decide)
    · exact absurd (@h 2 0 (by simp [e])) (by decide)
    · exact absurd (@h 2 1 (by simp [e])) (by decide)
    · exact absurd (@h 3 0 (by simp [e])) (by decide)
    · exact absurd (@h 3 1 (by simp [e])) (by decide)
    · exact absurd (@h 2 3 (by simp [e])) (by decide)
  · intro hc a b hab
    simp only [not_or] at hc
    fin_cases a <;> fin_cases b <;> simp_all

lemma injectiveSum_three (w : (Fin 3 → V) → ℂ) (G : (Fin 3 → V) → M) :
    injectiveSum w G = ∑ i, ∑ j, ∑ l,
      if i = j ∨ l = i ∨ l = j then 0 else w ![i, j, l] • G ![i, j, l] := by
  unfold injectiveSum
  rw [sum_fin_succ_arrow]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_fin_succ_arrow]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_fin_succ_arrow]
  refine sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_unique]
  have e : (Fin.cons i (Fin.cons j (Fin.cons l (default : Fin 0 → V))) : Fin 3 → V) =
      ![i, j, l] := by
    funext a
    fin_cases a <;> rfl
  rw [e]
  simp only [injective_three_iff, ite_not]

lemma injectiveSum_four (w : (Fin 4 → V) → ℂ) (G : (Fin 4 → V) → M) :
    injectiveSum w G = ∑ i, ∑ j, ∑ k, ∑ l,
      if i = j ∨ k = i ∨ k = j ∨ l = i ∨ l = j ∨ k = l then 0
        else w ![i, j, k, l] • G ![i, j, k, l] := by
  unfold injectiveSum
  rw [sum_fin_succ_arrow]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_fin_succ_arrow]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_fin_succ_arrow]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_fin_succ_arrow]
  refine sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_unique]
  have e : (Fin.cons i (Fin.cons j (Fin.cons k (Fin.cons l (default : Fin 0 → V)))) :
      Fin 4 → V) = ![i, j, k, l] := by
    funext a
    fin_cases a <;> rfl
  rw [e]
  simp only [injective_four_iff, ite_not]

end B0156
