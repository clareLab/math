module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Tauto

@[expose] public section

namespace B0198.Moment.Arith

open Finset
open scoped Classical

variable {α : Type*}

noncomputable def listsUpTo (A : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | L + 1 => insert [] ((A ×ˢ listsUpTo A L).image fun x => x.1 :: x.2)

theorem mem_listsUpTo (A : Finset α) :
    ∀ (L : ℕ) (l : List α), l.length ≤ L → (∀ x ∈ l, x ∈ A) → l ∈ listsUpTo A L
  | 0, l, hl, _ => by
    rw [Nat.le_zero, List.length_eq_zero_iff] at hl
    simp [listsUpTo, hl]
  | L + 1, [], _, _ => by simp [listsUpTo]
  | L + 1, x :: l, hl, hA => by
    simp only [listsUpTo, mem_insert, reduceCtorEq, mem_image, mem_product, Prod.exists,
      List.cons.injEq, false_or]
    refine ⟨x, l, ⟨hA x List.mem_cons_self, mem_listsUpTo A L l ?_ ?_⟩, rfl, rfl⟩
    · simpa using hl
    · exact fun y hy => hA y (List.mem_cons_of_mem x hy)

theorem sum_listsUpTo_le (A : Finset α) (g : α → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∀ L : ℕ, ∑ l ∈ listsUpTo A L, (l.map g).prod ≤ ∑ i ∈ range (L + 1), (∑ x ∈ A, g x) ^ i
  | 0 => by simp [listsUpTo]
  | L + 1 => by
    have hn : [] ∉ (A ×ˢ listsUpTo A L).image fun x : α × List α => x.1 :: x.2 := by
      simp
    have hi : Set.InjOn (fun x : α × List α => x.1 :: x.2) ↑(A ×ˢ listsUpTo A L) :=
      fun x _ y _ h => Prod.ext (List.cons.inj h).1 (List.cons.inj h).2
    rw [listsUpTo, sum_insert hn, sum_image hi, sum_product, sum_range_succ']
    simp only [List.map_cons, List.prod_cons, List.map_nil, List.prod_nil, pow_zero]
    have ih := sum_listsUpTo_le A g hg L
    suffices key : ∑ x ∈ A, ∑ l ∈ listsUpTo A L, g x * (l.map g).prod ≤
        ∑ i ∈ range (L + 1), (∑ x ∈ A, g x) ^ (i + 1) by linarith
    calc ∑ x ∈ A, ∑ l ∈ listsUpTo A L, g x * (l.map g).prod
        = (∑ x ∈ A, g x) * ∑ l ∈ listsUpTo A L, (l.map g).prod := by
          rw [sum_mul]
          exact sum_congr rfl fun x _ => (mul_sum _ _ _).symm
      _ ≤ (∑ x ∈ A, g x) * ∑ i ∈ range (L + 1), (∑ x ∈ A, g x) ^ i :=
          mul_le_mul_of_nonneg_left ih (sum_nonneg fun x _ => hg x)
      _ = ∑ i ∈ range (L + 1), (∑ x ∈ A, g x) ^ (i + 1) := by
          rw [mul_sum]
          exact sum_congr rfl fun i _ => (pow_succ' _ _).symm

theorem sum_range_pow_le {G : ℝ} (hG : 1 ≤ G) (L : ℕ) :
    ∑ i ∈ range (L + 1), G ^ i ≤ (L + 1) * G ^ L := by
  calc ∑ i ∈ range (L + 1), G ^ i ≤ ∑ _i ∈ range (L + 1), G ^ L :=
        sum_le_sum fun i hi => pow_le_pow_right₀ hG (Nat.lt_succ_iff.mp (mem_range.mp hi))
    _ = (L + 1) * G ^ L := by simp

theorem list_eq_of_map_eq {β : Type*} (f : α → β) {p q : List α} (h : p.map f = q.map f)
    (hi : ∀ x ∈ p, ∀ y ∈ q, f x = f y → x = y) : p = q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x p ih =>
    cases q with
    | nil => simp at h
    | cons y q =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [hi x List.mem_cons_self y List.mem_cons_self h.1,
        ih h.2 fun a ha b hb => hi a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem y hb)]

theorem injOn_of_pairwise_lt (f : α → ℤ) {p : List α} (hp : p.Pairwise fun x y => f x < f y) :
    ∀ x ∈ p, ∀ y ∈ p, f x = f y → x = y := by
  induction p with
  | nil => simp
  | cons a p ih =>
    rw [List.pairwise_cons] at hp
    intro x hx y hy he
    rcases List.mem_cons.mp hx with h1 | h1 <;> rcases List.mem_cons.mp hy with h2 | h2
    · rw [h1, h2]
    · rw [h1] at he ⊢
      exact absurd he (hp.1 y h2).ne
    · rw [h2] at he ⊢
      exact absurd he (hp.1 x h1).ne'
    · exact ih hp.2 x h1 y h2 he

theorem nodup_of_pairwise_lt (f : α → ℤ) {p : List α} (hp : p.Pairwise fun x y => f x < f y) :
    p.Nodup :=
  hp.imp fun h e => by
    subst e
    exact lt_irrefl _ h

theorem list_eq_of_pairwise_lt (f : α → ℤ) {p q : List α}
    (hp : p.Pairwise fun x y => f x < f y) (hq : q.Pairwise fun x y => f x < f y)
    (hm : ∀ x, x ∈ p ↔ x ∈ q) : p = q := by
  have hs : p.map f = q.map f := by
    refine List.SortedLT.eq_of_mem_iff ?_ ?_ fun c => ?_
    · exact (List.pairwise_map.mpr hp).sortedLT
    · exact (List.pairwise_map.mpr hq).sortedLT
    · simp only [List.mem_map, hm]
  refine list_eq_of_map_eq f hs fun x hx y hy he => ?_
  exact injOn_of_pairwise_lt f hp x hx y ((hm y).mpr hy) he

theorem exists_list_pairwise_lt (f : α → ℤ) (A : Finset α) (hA : Set.InjOn f ↑A) :
    ∃ p : List α, (∀ x, x ∈ p ↔ x ∈ A) ∧ p.Pairwise fun x y => f x < f y := by
  rcases isEmpty_or_nonempty α with hα | hα
  · exact ⟨[], fun x => isEmptyElim x, List.Pairwise.nil⟩
  let g : ℤ → α := fun c => Classical.epsilon fun x => x ∈ A ∧ f x = c
  have hg : ∀ c ∈ A.image f, g c ∈ A ∧ f (g c) = c := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
    exact Classical.epsilon_spec (p := fun y => y ∈ A ∧ f y = f x) ⟨x, hx, rfl⟩
  refine ⟨((A.image f).sort).map g, fun x => ?_, ?_⟩
  · simp only [List.mem_map, mem_sort]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact (hg c hc).1
    · intro hx
      have hc : f x ∈ A.image f := mem_image_of_mem f hx
      exact ⟨f x, hc, hA (hg _ hc).1 hx (hg _ hc).2⟩
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ ((A.image f).sortedLT_sort.pairwise)
    intro a c ha hc h
    rw [mem_sort] at ha hc
    rw [(hg a ha).2, (hg c hc).2]
    exact h

theorem forall₂_iff_map {β : Type*} {R : α → β → Prop} (P : α → Prop) (φ : α → β)
    (hR : ∀ q x, R q x ↔ P q ∧ x = φ q) {p : List α} {e : List β} :
    List.Forall₂ R p e ↔ e = p.map φ ∧ ∀ q ∈ p, P q := by
  induction p generalizing e with
  | nil => cases e <;> simp
  | cons a p ih =>
    cases e with
    | nil => simp
    | cons x e =>
      rw [List.forall₂_cons, hR, ih]
      simp only [List.map_cons, List.cons.injEq, List.forall_mem_cons]
      tauto

theorem ncard_mem {p : List α} (hp : p.Nodup) : {x | x ∈ p}.ncard = p.length := by
  have hs : {x | x ∈ p} = ↑p.toFinset := by
    ext x
    simp
  rw [hs, Set.ncard_coe_finset, List.toFinset_card_of_nodup hp]

theorem one_le_prod : ∀ l : List ℝ, (∀ y ∈ l, 1 ≤ y) → 1 ≤ l.prod
  | [], _ => by simp
  | y :: l, h => by
    rw [List.prod_cons]
    have h1 := h y List.mem_cons_self
    have h2 := one_le_prod l fun z hz => h z (List.mem_cons_of_mem y hz)
    nlinarith

theorem le_prod_of_mem : ∀ l : List ℝ, (∀ y ∈ l, 1 ≤ y) → ∀ x ∈ l, x ≤ l.prod
  | [], _, x, hx => by simp at hx
  | y :: l, h, x, hx => by
    rw [List.prod_cons]
    have h1 := h y List.mem_cons_self
    have h2 := one_le_prod l fun z hz => h z (List.mem_cons_of_mem y hz)
    rcases List.mem_cons.mp hx with h3 | h3
    · rw [h3]
      nlinarith
    · have h4 := le_prod_of_mem l (fun z hz => h z (List.mem_cons_of_mem y hz)) x h3
      nlinarith

theorem prod_map_le_prod_map (f g : α → ℝ) :
    ∀ l : List α, (∀ x ∈ l, 0 ≤ f x ∧ f x ≤ g x) → (l.map f).prod ≤ (l.map g).prod
  | [], _ => le_rfl
  | x :: l, h => by
    simp only [List.map_cons, List.prod_cons]
    have hx := h x List.mem_cons_self
    have hl : ∀ y ∈ l, 0 ≤ f y ∧ f y ≤ g y := fun y hy => h y (List.mem_cons_of_mem x hy)
    have h0 : 0 ≤ (l.map f).prod := by
      refine List.prod_nonneg fun a ha => ?_
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
      exact (hl y hy).1
    exact mul_le_mul hx.2 (prod_map_le_prod_map f g l hl) h0 (hx.1.trans hx.2)

theorem prod_map_const_mul (c : ℝ) (h : α → ℝ) :
    ∀ l : List α, (l.map fun x => c * h x).prod = c ^ l.length * (l.map h).prod
  | [] => by simp
  | x :: l => by
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ,
      prod_map_const_mul c h l]
    ring

theorem prod_map_const (c : ℝ) : ∀ l : List α, (l.map fun _ => c).prod = c ^ l.length
  | [] => by simp
  | x :: l => by
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ, prod_map_const c l]
    ring

theorem ncard_setOf_mem {p : List α} (hp : p.Nodup) (P : α → Prop) [DecidablePred P] :
    {x | x ∈ p ∧ P x}.ncard = p.countP fun x => decide (P x) := by
  have hs : {x | x ∈ p ∧ P x} = ↑(p.filter fun x => decide (P x)).toFinset := by
    ext x
    simp
  rw [hs, Set.ncard_coe_finset, List.toFinset_card_of_nodup (hp.filter _),
    List.countP_eq_length_filter]

theorem ncard_union_mem (t : Finset α) {p : List α} (hp : p.Nodup) (hd : ∀ q ∈ p, q ∉ t) :
    ((↑t : Set α) ∪ {q | q ∈ p}).ncard = t.card + p.length := by
  rw [Set.ncard_union_eq _ (Finset.finite_toSet _) (List.finite_toSet p), Set.ncard_coe_finset,
    ncard_mem hp]
  exact Set.disjoint_left.mpr fun q hq hq' => hd q hq' hq

theorem ncard_union_filter (t : Finset α) {p : List α} (hp : p.Nodup) (hd : ∀ q ∈ p, q ∉ t)
    (Q : α → Prop) [DecidablePred Q] :
    {q | q ∈ ((↑t : Set α) ∪ {q | q ∈ p}) ∧ Q q}.ncard =
      (t.filter Q).card + p.countP fun q => decide (Q q) := by
  have hs : {q | q ∈ ((↑t : Set α) ∪ {q | q ∈ p}) ∧ Q q} =
      ↑(t.filter Q) ∪ {q | q ∈ p ∧ Q q} := by
    ext q
    simp only [Set.mem_union, Finset.mem_coe, Set.mem_ofPred_eq, Finset.coe_filter]
    tauto
  have hf : {q | q ∈ p ∧ Q q}.Finite := (List.finite_toSet p).subset fun q hq => hq.1
  rw [hs, Set.ncard_union_eq _ (Finset.finite_toSet _) hf, Set.ncard_coe_finset,
    ncard_setOf_mem hp Q]
  refine Set.disjoint_left.mpr fun q hq hq' => hd q hq'.1 ?_
  exact (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).1

theorem finprod_setOf_mem {M : Type*} [CommMonoid M] {p : List α} (hp : p.Nodup) (g : α → M) :
    ∏ᶠ x ∈ {x | x ∈ p}, g x = (p.map g).prod := by
  have hs : {x | x ∈ p} = ↑p.toFinset := by
    ext x
    simp
  rw [hs, finprod_mem_coe_finset, List.prod_toFinset g hp]

end B0198.Moment.Arith
