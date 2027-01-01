module

public import B0199.Moment.Arith.UpperCount
public import B0198.Moment.Arith.GridLists
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finsupp.Defs

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic NumberField
open scoped Classical

theorem forall₂_and {α β : Type*} {R R' : α → β → Prop} {x : List α} {l : List β}
    (h : List.Forall₂ R x l) (h' : List.Forall₂ R' x l) :
    List.Forall₂ (fun a b => R a b ∧ R' a b) x l := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih =>
    cases h' with
    | cons hab' t' => exact List.Forall₂.cons ⟨hab, hab'⟩ (ih t')

theorem forall₂_exists_mem {α β : Type*} {R : α → β → Prop} {x : List α} {l : List β}
    (h : List.Forall₂ R x l) : ∀ a ∈ x, ∃ b ∈ l, R a b := by
  induction h with
  | nil => simp
  | @cons a b x l hab _ ih =>
    intro c hc
    rcases List.mem_cons.mp hc with hc | hc
    · exact ⟨b, List.mem_cons_self, hc ▸ hab⟩
    · obtain ⟨d, hd, hcd⟩ := ih c hc
      exact ⟨d, List.mem_cons_of_mem b hd, hcd⟩

theorem map_eq_of_forall₂ {α β γ : Type*} {f : α → γ} {g : β → γ} {x : List α} {l : List β}
    (h : List.Forall₂ (fun a b => f a = g b) x l) : x.map f = l.map g := by
  induction h with
  | nil => rfl
  | cons hab _ ih => simp only [List.map_cons, hab, ih]

theorem sum_ite_ne_zero (p : ℕ) [NeZero p] (c : ℝ) :
    ∑ a : ZMod p, (if a ≠ 0 then c else 1) = 1 + ((p : ℝ) - 1) * c := by
  have e : ∀ a : ZMod p, (if a ≠ 0 then c else 1) = c + (if a = 0 then 1 - c else 0) := by
    intro a
    by_cases h : a = 0 <;> simp [h]
  simp only [e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

variable {F : Type} [Field F] [NumberField F]

theorem sum_inv_setNorm_support (p : ℕ) [NeZero p] (P : Finset (PrimeIdeal F)) :
    ∃ G : Finset (PrimeIdeal F →₀ ZMod p),
      (∀ g : PrimeIdeal F →₀ ZMod p, g.support ⊆ P → g ∈ G) ∧
      ∑ g ∈ G, (setNorm g.support)⁻¹ = ∏ q ∈ P, (1 + ((p : ℝ) - 1) / primeNorm q) := by
  let v : (P → ZMod p) → PrimeIdeal F → ZMod p := fun f q => if h : q ∈ P then f ⟨q, h⟩ else 0
  have hv : ∀ f q, v f q ≠ 0 → q ∈ P := by
    intro f q hq
    by_contra h
    exact hq (dite_eq_right h)
  let e : (P → ZMod p) → (PrimeIdeal F →₀ ZMod p) := fun f => Finsupp.onFinset P (v f) (hv f)
  have he : ∀ f (q : P), e f q = f q := by
    intro f q
    show v f q = f q
    exact dite_eq_left q.2
  have hinj : Function.Injective e := by
    intro f f' h
    funext q
    rw [← he f q, ← he f' q, h]
  refine ⟨Finset.univ.image e, fun g hg => ?_, ?_⟩
  · refine Finset.mem_image.mpr ⟨fun q => g q, Finset.mem_univ _, Finsupp.ext fun q => ?_⟩
    show v (fun q => g q) q = g q
    by_cases hq : q ∈ P
    · exact dite_eq_left hq
    · rw [show v (fun q => g q) q = 0 from dite_eq_right hq, eq_comm,
        ← Finsupp.notMem_support_iff]
      exact fun h => hq (hg h)
  rw [Finset.sum_image fun f _ f' _ h => hinj h]
  have hterm : ∀ f : P → ZMod p, (setNorm (e f).support)⁻¹ =
      ∏ q : P, (if f q ≠ 0 then (primeNorm q.1)⁻¹ else 1) := by
    intro f
    have hs : (e f).support = P.filter fun q => v f q ≠ 0 := Finsupp.support_onFinset (hv f)
    rw [hs, setNorm, ← Finset.prod_inv_distrib, Finset.prod_filter, ← Finset.prod_coe_sort P]
    refine Finset.prod_congr rfl fun q _ => ?_
    have hq : v f q = f q := dite_eq_left q.2
    rw [hq]
  simp only [hterm]
  have hps := Fintype.prod_sum
    (fun (q : P) (a : ZMod p) => if a ≠ 0 then (primeNorm q.1)⁻¹ else (1 : ℝ))
  rw [← hps, ← Finset.prod_coe_sort P]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [sum_ite_ne_zero, div_eq_mul_inv]

end B0199.Moment.Arith
