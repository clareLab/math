module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0141
open Finset
open scoped Classical
noncomputable section

variable {α : Type*} {P : Finset ℕ} {g : ℕ → ℝ} {ξ : ℝ}

def selbergTerm (g : ℕ → ℝ) (p : ℕ) : ℝ := g p / (1 - g p)

def divisorsBelow (P : Finset ℕ) (ξ : ℝ) : Finset (Finset ℕ) :=
  P.powerset.filter fun T => ∏ p ∈ T, (p : ℝ) < ξ

def selbergSum (P : Finset ℕ) (g : ℕ → ℝ) (ξ : ℝ) : ℝ :=
  ∑ T ∈ divisorsBelow P ξ, ∏ p ∈ T, selbergTerm g p

def selbergWeight (P : Finset ℕ) (g : ℕ → ℝ) (ξ : ℝ) (T : Finset ℕ) : ℝ :=
  (-1) ^ T.card * (∏ p ∈ T, (1 - g p))⁻¹ *
    (∑ M ∈ (P \ T).powerset.filter (fun M => ∏ p ∈ T ∪ M, (p : ℝ) < ξ),
      ∏ p ∈ M, selbergTerm g p) / selbergSum P g ξ

theorem one_le_prod_of_subset (hP : ∀ p ∈ P, 1 ≤ p) {T : Finset ℕ} (h : T ⊆ P) :
    1 ≤ ∏ p ∈ T, (p : ℝ) :=
  one_le_prod₀ fun p hp => by exact_mod_cast hP p (h hp)

theorem prod_le_prod_of_subset_of_le (hP : ∀ p ∈ P, 1 ≤ p) {T U : Finset ℕ} (h : T ⊆ U)
    (hU : U ⊆ P) : ∏ p ∈ T, (p : ℝ) ≤ ∏ p ∈ U, (p : ℝ) :=
  prod_le_prod_of_subset_of_one_le₀ h (fun _ _ => by positivity)
    (fun p hp _ => by exact_mod_cast hP p (hU hp))

theorem selbergTerm_pos (hg : ∀ p ∈ P, 0 < g p ∧ g p < 1) {p : ℕ} (hp : p ∈ P) :
    0 < selbergTerm g p :=
  div_pos (hg p hp).1 (by linarith [(hg p hp).2])

theorem prod_selbergTerm_pos (hg : ∀ p ∈ P, 0 < g p ∧ g p < 1) {T : Finset ℕ} (h : T ⊆ P) :
    0 < ∏ p ∈ T, selbergTerm g p :=
  prod_pos fun _ hp => selbergTerm_pos hg (h hp)

theorem one_sub_mul_one_add_selbergTerm {p : ℕ} (h : g p < 1) :
    (1 - g p) * (1 + selbergTerm g p) = 1 := by
  have : 1 - g p ≠ 0 := by linarith
  unfold selbergTerm
  field_simp
  ring

theorem empty_mem_divisorsBelow (hξ : 1 < ξ) : ∅ ∈ divisorsBelow P ξ := by
  simp [divisorsBelow, hξ]

theorem one_le_selbergSum (hg : ∀ p ∈ P, 0 < g p ∧ g p < 1) (hξ : 1 < ξ) :
    1 ≤ selbergSum P g ξ := by
  unfold selbergSum
  calc (1 : ℝ) = ∏ p ∈ (∅ : Finset ℕ), selbergTerm g p := by rw [prod_empty]
    _ ≤ _ := single_le_sum (f := fun T => ∏ p ∈ T, selbergTerm g p)
      (fun T hT => (prod_selbergTerm_pos hg
        (mem_powerset.mp (mem_filter.mp hT).1)).le) (empty_mem_divisorsBelow (P := P) hξ)

theorem selbergWeight_empty (hg : ∀ p ∈ P, 0 < g p ∧ g p < 1) (hξ : 1 < ξ) :
    selbergWeight P g ξ ∅ = 1 := by
  have G := one_le_selbergSum hg hξ
  unfold selbergWeight
  simp only [card_empty, pow_zero, prod_empty, inv_one, one_mul, sdiff_empty, empty_union]
  unfold selbergSum divisorsBelow at *
  exact div_self (by linarith)

theorem selbergWeight_eq_zero (hP : ∀ p ∈ P, 1 ≤ p) {T : Finset ℕ} (hT : T ⊆ P)
    (h : ξ ≤ ∏ p ∈ T, (p : ℝ)) : selbergWeight P g ξ T = 0 := by
  unfold selbergWeight
  rw [filter_false_of_mem, sum_empty, mul_zero, zero_div]
  intro M hM
  have hM' : M ⊆ P := (mem_powerset.mp hM).trans sdiff_subset
  exact not_lt.mpr (h.trans (prod_le_prod_of_subset_of_le hP subset_union_left
    (union_subset hT hM')))

theorem union_injective {T E M E' M' : Finset ℕ} (hE : E ⊆ T) (hM : M ⊆ P \ T)
    (hE' : E' ⊆ T) (hM' : M' ⊆ P \ T) (h : E ∪ M = E' ∪ M') : E = E' ∧ M = M' := by
  have split : ∀ E M : Finset ℕ, E ⊆ T → M ⊆ P \ T → E = (E ∪ M) ∩ T ∧ M = (E ∪ M) \ T := by
    intro E M hE hM
    have hx : ∀ x ∈ M, x ∉ T := fun x hx => (mem_sdiff.mp (hM hx)).2
    constructor
    · ext x
      simp only [mem_inter, mem_union]
      constructor
      · intro h
        exact ⟨Or.inl h, hE h⟩
      · rintro ⟨h | h, t⟩
        · exact h
        · exact absurd t (hx x h)
    · ext x
      simp only [mem_sdiff, mem_union]
      constructor
      · intro h
        exact ⟨Or.inr h, hx x h⟩
      · rintro ⟨h | h, t⟩
        · exact absurd (hE h) t
        · exact h
  obtain ⟨a, b⟩ := split E M hE hM
  obtain ⟨c, d⟩ := split E' M' hE' hM'
  rw [h] at a b
  exact ⟨a.trans c.symm, b.trans d.symm⟩

theorem abs_selbergWeight_le (hP : ∀ p ∈ P, 1 ≤ p) (hg : ∀ p ∈ P, 0 < g p ∧ g p < 1)
    (hξ : 1 < ξ) {T : Finset ℕ} (hT : T ⊆ P) : |selbergWeight P g ξ T| ≤ 1 := by
  set S := (P \ T).powerset.filter (fun M => ∏ p ∈ T ∪ M, (p : ℝ) < ξ) with hS
  have G := one_le_selbergSum hg hξ
  have inv : (∏ p ∈ T, (1 - g p))⁻¹ = ∏ p ∈ T, (1 + selbergTerm g p) := by
    rw [← prod_inv_distrib]
    exact prod_congr rfl fun p hp =>
      inv_eq_of_mul_eq_one_right (one_sub_mul_one_add_selbergTerm (hg p (hT hp)).2)
  have memS : ∀ M ∈ S, M ⊆ P \ T ∧ ∏ p ∈ T ∪ M, (p : ℝ) < ξ := fun M hM => by
    rw [hS, mem_filter, mem_powerset] at hM
    exact hM
  have key : (∏ p ∈ T, (1 + selbergTerm g p)) * ∑ M ∈ S, ∏ p ∈ M, selbergTerm g p ≤
      selbergSum P g ξ := by
    rw [prod_one_add, sum_mul_sum, ← sum_product']
    refine sum_le_sum_of_injOn (fun z => z.1 ∪ z.2) ?_ ?_ ?_ ?_
    · rintro ⟨E, M⟩ hz ⟨E', M'⟩ hz' h
      simp only [coe_product, Set.mem_prod, mem_coe, mem_powerset] at hz hz'
      obtain ⟨a, b⟩ := union_injective hz.1 (memS M hz.2).1 hz'.1 (memS M' hz'.2).1 h
      rw [a, b]
    · intro K hK
      obtain ⟨⟨E, M⟩, hz, rfl⟩ := mem_image.mp hK
      rw [mem_product, mem_powerset] at hz
      obtain ⟨hM, lt⟩ := memS M hz.2
      have hM' : M ⊆ P := hM.trans sdiff_subset
      refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset (hz.1.trans hT) hM'), ?_⟩
      exact lt_of_le_of_lt (prod_le_prod_of_subset_of_le hP (union_subset_union hz.1 subset_rfl)
        (union_subset hT hM')) lt
    · rintro ⟨E, M⟩ hz
      rw [mem_product, mem_powerset] at hz
      have dis : Disjoint E M := disjoint_sdiff.mono hz.1 (memS M hz.2).1
      exact (prod_union dis).ge
    · intro K hK _
      exact (prod_selbergTerm_pos hg (mem_powerset.mp (mem_filter.mp hK).1)).le
  have pos : 0 ≤ ∑ M ∈ S, ∏ p ∈ M, selbergTerm g p := sum_nonneg fun M hM =>
    (prod_selbergTerm_pos hg ((memS M hM).1.trans sdiff_subset)).le
  have ipos : 0 ≤ ∏ p ∈ T, (1 + selbergTerm g p) :=
    prod_nonneg fun p hp => by linarith [selbergTerm_pos hg (hT hp)]
  unfold selbergWeight
  rw [← hS, inv, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg ipos, abs_of_nonneg pos, abs_of_pos (by linarith), div_le_one (by linarith)]
  exact key

theorem selbergWeight_mul_prod (hg : ∀ p ∈ P, 0 < g p ∧ g p < 1) {T : Finset ℕ} (hT : T ⊆ P) :
    selbergWeight P g ξ T * ∏ p ∈ T, g p = (-1) ^ T.card *
      ((∑ M ∈ (P \ T).powerset.filter (fun M => ∏ p ∈ T ∪ M, (p : ℝ) < ξ),
        ∏ p ∈ T ∪ M, selbergTerm g p) / selbergSum P g ξ) := by
  have e : ∀ M ∈ (P \ T).powerset.filter (fun M => ∏ p ∈ T ∪ M, (p : ℝ) < ξ),
      ∏ p ∈ T ∪ M, selbergTerm g p = (∏ p ∈ T, selbergTerm g p) * ∏ p ∈ M, selbergTerm g p := by
    intro M hM
    rw [mem_filter, mem_powerset] at hM
    exact prod_union (disjoint_sdiff.mono_right hM.1)
  rw [sum_congr rfl e, ← mul_sum]
  unfold selbergWeight selbergTerm
  rw [prod_div_distrib]
  have : ∀ p ∈ T, 1 - g p ≠ 0 := fun p hp => by linarith [(hg p (hT hp)).2]
  have ne : ∏ p ∈ T, (1 - g p) ≠ 0 := prod_ne_zero_iff.mpr this
  field_simp

theorem sum_neg_one_pow_card {L K : Finset ℕ} (h : L ⊆ K) :
    ∑ T ∈ K.powerset.filter (L ⊆ ·), ((-1 : ℝ)) ^ T.card = if K = L then (-1) ^ L.card else 0 := by
  have e : ∑ T ∈ K.powerset.filter (L ⊆ ·), ((-1 : ℝ)) ^ T.card =
      ∑ U ∈ (K \ L).powerset, (-1 : ℝ) ^ L.card * (-1) ^ U.card := by
    refine sum_nbij' (fun T => T \ L) (fun U => L ∪ U) ?_ ?_ ?_ ?_ ?_
    · intro T hT
      rw [mem_filter, mem_powerset] at hT
      exact mem_powerset.mpr (sdiff_subset_sdiff hT.1 subset_rfl)
    · intro U hU
      rw [mem_powerset] at hU
      exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset h (hU.trans sdiff_subset)),
        subset_union_left⟩
    · intro T hT
      rw [mem_filter] at hT
      exact union_sdiff_of_subset hT.2
    · intro U hU
      rw [mem_powerset] at hU
      exact union_sdiff_cancel_left (disjoint_sdiff.mono_right hU)
    · intro T hT
      rw [mem_filter] at hT
      rw [← pow_add, ← card_union_of_disjoint disjoint_sdiff, union_sdiff_of_subset hT.2]
  rw [e, ← mul_sum]
  have c := congrArg (Int.cast : ℤ → ℝ) (sum_powerset_neg_one_pow_card (x := K \ L))
  push_cast at c
  rw [c]
  by_cases kl : K = L
  · subst kl
    simp
  · have : K \ L ≠ ∅ := fun e => kl (Subset.antisymm (sdiff_eq_empty_iff_subset.mp e) h)
    simp [kl, this]

theorem sum_selbergWeight_mul_prod (_hP : ∀ p ∈ P, 1 ≤ p) (hg : ∀ p ∈ P, 0 < g p ∧ g p < 1)
    {L : Finset ℕ} (_hL : L ⊆ P) :
    ∑ T ∈ P.powerset.filter (L ⊆ ·), selbergWeight P g ξ T * ∏ p ∈ T, g p =
      if L ∈ divisorsBelow P ξ then
        (-1) ^ L.card * (∏ p ∈ L, selbergTerm g p) / selbergSum P g ξ else 0 := by
  have reindex : ∀ T ∈ P.powerset.filter (L ⊆ ·),
      ∑ M ∈ (P \ T).powerset.filter (fun M => ∏ p ∈ T ∪ M, (p : ℝ) < ξ),
        ∏ p ∈ T ∪ M, selbergTerm g p =
      ∑ K ∈ (divisorsBelow P ξ).filter (T ⊆ ·), ∏ p ∈ K, selbergTerm g p := by
    intro T hT
    rw [mem_filter, mem_powerset] at hT
    refine sum_nbij' (fun M => T ∪ M) (fun K => K \ T) ?_ ?_ ?_ ?_ ?_
    · intro M hM
      rw [mem_filter, mem_powerset] at hM
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
        (union_subset hT.1 (hM.1.trans sdiff_subset)), hM.2⟩, subset_union_left⟩
    · intro K hK
      rw [mem_filter, divisorsBelow, mem_filter, mem_powerset] at hK
      refine mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset_sdiff hK.1.1 subset_rfl), ?_⟩
      rw [union_sdiff_of_subset hK.2]
      exact hK.1.2
    · intro M hM
      rw [mem_filter, mem_powerset] at hM
      exact union_sdiff_cancel_left (disjoint_sdiff.mono_right hM.1)
    · intro K hK
      rw [mem_filter] at hK
      exact union_sdiff_of_subset hK.2
    · intro M _
      rfl
  have step1 : ∑ T ∈ P.powerset.filter (L ⊆ ·), selbergWeight P g ξ T * ∏ p ∈ T, g p =
      (∑ T ∈ P.powerset.filter (L ⊆ ·), ∑ K ∈ (divisorsBelow P ξ).filter (T ⊆ ·),
        (-1) ^ T.card * ∏ p ∈ K, selbergTerm g p) / selbergSum P g ξ := by
    rw [sum_div]
    refine sum_congr rfl fun T hT => ?_
    rw [selbergWeight_mul_prod hg (mem_powerset.mp (mem_filter.mp hT).1), reindex T hT,
      ← mul_sum, mul_div_assoc]
  have step2 : ∑ T ∈ P.powerset.filter (L ⊆ ·), ∑ K ∈ (divisorsBelow P ξ).filter (T ⊆ ·),
        (-1) ^ T.card * ∏ p ∈ K, selbergTerm g p =
      ∑ K ∈ (divisorsBelow P ξ).filter (L ⊆ ·), ∑ T ∈ K.powerset.filter (L ⊆ ·),
        (-1) ^ T.card * ∏ p ∈ K, selbergTerm g p := by
    refine sum_comm' fun T K => ?_
    simp only [mem_filter, mem_powerset, divisorsBelow]
    constructor
    · rintro ⟨⟨_, hL⟩, ⟨hK, lt⟩, hT⟩
      exact ⟨⟨hT, hL⟩, ⟨hK, lt⟩, hL.trans hT⟩
    · rintro ⟨⟨hT, hL⟩, ⟨hK, lt⟩, _⟩
      exact ⟨⟨hT.trans hK, hL⟩, ⟨hK, lt⟩, hT⟩
  have step3 : ∑ K ∈ (divisorsBelow P ξ).filter (L ⊆ ·), ∑ T ∈ K.powerset.filter (L ⊆ ·),
        (-1) ^ T.card * ∏ p ∈ K, selbergTerm g p =
      ∑ K ∈ (divisorsBelow P ξ).filter (L ⊆ ·),
        if K = L then (-1) ^ L.card * ∏ p ∈ L, selbergTerm g p else 0 := by
    refine sum_congr rfl fun K hK => ?_
    rw [← sum_mul, sum_neg_one_pow_card (mem_filter.mp hK).2]
    split_ifs with h
    · rw [h]
    · rw [zero_mul]
  rw [step1, step2, step3, sum_ite_eq']
  by_cases m : L ∈ divisorsBelow P ξ
  · have m' : L ∈ (divisorsBelow P ξ).filter (L ⊆ ·) := mem_filter.mpr ⟨m, subset_rfl⟩
    simp only [m, m', ↓reduceIte]
  · have m' : L ∉ (divisorsBelow P ξ).filter (L ⊆ ·) := fun h => m (mem_filter.mp h).1
    simp only [m, m', ↓reduceIte, zero_div]

theorem sum_sum_inter (c k : Finset ℕ → ℝ) :
    ∑ T₁ ∈ P.powerset, ∑ T₂ ∈ P.powerset, c T₁ * c T₂ * ∑ L ∈ (T₁ ∩ T₂).powerset, k L =
      ∑ L ∈ P.powerset, k L * (∑ T ∈ P.powerset.filter (L ⊆ ·), c T) ^ 2 := by
  have inner : ∀ T₁ ∈ P.powerset, ∀ T₂ ∈ P.powerset,
      c T₁ * c T₂ * ∑ L ∈ (T₁ ∩ T₂).powerset, k L =
      ∑ L ∈ P.powerset, (if L ⊆ T₁ then c T₁ else 0) * (if L ⊆ T₂ then c T₂ else 0) * k L := by
    intro T₁ h₁ T₂ _
    rw [mem_powerset] at h₁
    have e : (T₁ ∩ T₂).powerset = P.powerset.filter (fun L => L ⊆ T₁ ∧ L ⊆ T₂) := by
      ext L
      simp only [mem_powerset, mem_filter, subset_inter_iff]
      constructor
      · intro h
        exact ⟨h.1.trans h₁, h⟩
      · intro h
        exact h.2
    rw [e, sum_filter, mul_sum]
    refine sum_congr rfl fun L _ => ?_
    split_ifs with a b b <;> simp_all
  rw [sum_congr rfl fun T₁ h₁ => sum_congr rfl fun T₂ h₂ => inner T₁ h₁ T₂ h₂]
  rw [sum_congr rfl fun T₁ _ => sum_comm, sum_comm]
  refine sum_congr rfl fun L _ => ?_
  rw [sq, sum_filter, sum_mul_sum, mul_sum]
  refine sum_congr rfl fun T₁ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun T₂ _ => ?_
  ring

theorem selberg_main_term (hP : ∀ p ∈ P, 1 ≤ p) (hg : ∀ p ∈ P, 0 < g p ∧ g p < 1)
    (hξ : 1 < ξ) :
    ∑ T₁ ∈ P.powerset, ∑ T₂ ∈ P.powerset,
      selbergWeight P g ξ T₁ * selbergWeight P g ξ T₂ * ∏ p ∈ T₁ ∪ T₂, g p =
        1 / selbergSum P g ξ := by
  set c := fun T => selbergWeight P g ξ T * ∏ p ∈ T, g p with hc
  set k := fun L : Finset ℕ => ∏ p ∈ L, (1 - g p) / g p with hk
  have G := one_le_selbergSum hg hξ
  have e : ∀ T₁ ∈ P.powerset, ∀ T₂ ∈ P.powerset,
      selbergWeight P g ξ T₁ * selbergWeight P g ξ T₂ * ∏ p ∈ T₁ ∪ T₂, g p =
      c T₁ * c T₂ * ∑ L ∈ (T₁ ∩ T₂).powerset, k L := by
    intro T₁ h₁ T₂ h₂
    rw [mem_powerset] at h₁ h₂
    have hi : T₁ ∩ T₂ ⊆ P := inter_subset_left.trans h₁
    have sk : ∑ L ∈ (T₁ ∩ T₂).powerset, k L = (∏ p ∈ T₁ ∩ T₂, g p)⁻¹ := by
      rw [hk, ← prod_one_add, ← prod_inv_distrib]
      refine prod_congr rfl fun p hp => ?_
      have := (hg p (hi hp)).1
      field_simp
      ring
    have ui := prod_union_inter (s₁ := T₁) (s₂ := T₂) (f := g)
    have ne : ∏ p ∈ T₁ ∩ T₂, g p ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hg p (hi hp)).1.ne'
    rw [sk, hc]
    simp only
    field_simp
    linear_combination (selbergWeight P g ξ T₁ * selbergWeight P g ξ T₂) * ui
  rw [sum_congr rfl fun T₁ h₁ => sum_congr rfl fun T₂ h₂ => e T₁ h₁ T₂ h₂, sum_sum_inter]
  have y : ∀ L ∈ P.powerset, k L * (∑ T ∈ P.powerset.filter (L ⊆ ·), c T) ^ 2 =
      if L ∈ divisorsBelow P ξ then (∏ p ∈ L, selbergTerm g p) / selbergSum P g ξ ^ 2
      else 0 := by
    intro L hL
    rw [mem_powerset] at hL
    rw [hc]
    simp only
    rw [sum_selbergWeight_mul_prod hP hg hL]
    split_ifs
    · have kh : k L * ∏ p ∈ L, selbergTerm g p = 1 := by
        rw [hk, ← prod_mul_distrib]
        refine prod_eq_one fun p hp => ?_
        have := (hg p (hL hp)).1
        have : 1 - g p ≠ 0 := by linarith [(hg p (hL hp)).2]
        unfold selbergTerm
        field_simp
      have sq1 : ((-1 : ℝ) ^ L.card) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]
        simp
      calc k L * ((-1) ^ L.card * (∏ p ∈ L, selbergTerm g p) / selbergSum P g ξ) ^ 2
          = (k L * ∏ p ∈ L, selbergTerm g p) * ((-1 : ℝ) ^ L.card) ^ 2 *
              (∏ p ∈ L, selbergTerm g p) / selbergSum P g ξ ^ 2 := by ring
        _ = (∏ p ∈ L, selbergTerm g p) / selbergSum P g ξ ^ 2 := by rw [kh, sq1]; ring
    · simp
  rw [sum_congr rfl y, ← sum_filter]
  have : P.powerset.filter (· ∈ divisorsBelow P ξ) = divisorsBelow P ξ := by
    ext T
    simp only [mem_filter, divisorsBelow, mem_powerset]
    tauto
  rw [this, ← sum_div]
  unfold selbergSum at *
  field_simp

theorem selberg_upper_bound (hP : ∀ p ∈ P, 1 ≤ p) (hg : ∀ p ∈ P, 0 < g p ∧ g p < 1)
    (hξ : 1 < ξ) (I : Finset α) (D : α → Finset ℕ) (hD : ∀ i ∈ I, D i ⊆ P) (X : ℝ) :
    ((I.filter fun i => D i = ∅).card : ℝ) ≤ X / selbergSum P g ξ +
      ∑ T₁ ∈ divisorsBelow P ξ, ∑ T₂ ∈ divisorsBelow P ξ,
        |((I.filter fun i => T₁ ∪ T₂ ⊆ D i).card : ℝ) - X * ∏ p ∈ T₁ ∪ T₂, g p| := by
  set w := selbergWeight P g ξ with hw
  have w0 : w ∅ = 1 := selbergWeight_empty hg hξ
  have step1 : ((I.filter fun i => D i = ∅).card : ℝ) ≤
      ∑ i ∈ I, (∑ T ∈ (D i).powerset, w T) ^ 2 := by
    rw [natCast_card_filter]
    refine sum_le_sum fun i _ => ?_
    split_ifs with h
    · rw [h, powerset_empty, sum_singleton, w0]
      norm_num
    · positivity
  have step2 : ∑ i ∈ I, (∑ T ∈ (D i).powerset, w T) ^ 2 =
      ∑ T₁ ∈ P.powerset, ∑ T₂ ∈ P.powerset,
        w T₁ * w T₂ * ((I.filter fun i => T₁ ∪ T₂ ⊆ D i).card : ℝ) := by
    have e : ∀ i ∈ I, (∑ T ∈ (D i).powerset, w T) ^ 2 =
        ∑ T₁ ∈ P.powerset, ∑ T₂ ∈ P.powerset,
          if T₁ ∪ T₂ ⊆ D i then w T₁ * w T₂ else 0 := by
      intro i hi
      have pe : (D i).powerset = P.powerset.filter (· ⊆ D i) := by
        ext T
        simp only [mem_powerset, mem_filter]
        exact ⟨fun t => ⟨t.trans (hD i hi), t⟩, fun t => t.2⟩
      rw [pe, sum_filter, sq, sum_mul_sum]
      refine sum_congr rfl fun T₁ _ => sum_congr rfl fun T₂ _ => ?_
      by_cases h1 : T₁ ⊆ D i <;> by_cases h2 : T₂ ⊆ D i <;> simp [h1, h2, union_subset_iff]
    rw [sum_congr rfl e, sum_comm]
    refine sum_congr rfl fun T₁ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun T₂ _ => ?_
    rw [natCast_card_filter, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have step3 : ∑ T₁ ∈ P.powerset, ∑ T₂ ∈ P.powerset,
        w T₁ * w T₂ * ((I.filter fun i => T₁ ∪ T₂ ⊆ D i).card : ℝ) =
      X * (∑ T₁ ∈ P.powerset, ∑ T₂ ∈ P.powerset, w T₁ * w T₂ * ∏ p ∈ T₁ ∪ T₂, g p) +
      ∑ T₁ ∈ P.powerset, ∑ T₂ ∈ P.powerset, w T₁ * w T₂ *
        (((I.filter fun i => T₁ ∪ T₂ ⊆ D i).card : ℝ) - X * ∏ p ∈ T₁ ∪ T₂, g p) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun T₁ _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun T₂ _ => ?_
    ring
  have zero : ∀ T ∈ P.powerset, T ∉ divisorsBelow P ξ → w T = 0 := by
    intro T hT hn
    rw [mem_powerset] at hT
    have : ¬ ∏ p ∈ T, (p : ℝ) < ξ := fun h => hn (mem_filter.mpr ⟨mem_powerset.mpr hT, h⟩)
    exact selbergWeight_eq_zero hP hT (not_lt.mp this)
  have sub : divisorsBelow P ξ ⊆ P.powerset := filter_subset _ _
  have step4 : ∑ T₁ ∈ P.powerset, ∑ T₂ ∈ P.powerset, w T₁ * w T₂ *
        (((I.filter fun i => T₁ ∪ T₂ ⊆ D i).card : ℝ) - X * ∏ p ∈ T₁ ∪ T₂, g p) ≤
      ∑ T₁ ∈ divisorsBelow P ξ, ∑ T₂ ∈ divisorsBelow P ξ,
        |((I.filter fun i => T₁ ∪ T₂ ⊆ D i).card : ℝ) - X * ∏ p ∈ T₁ ∪ T₂, g p| := by
    rw [← sum_subset sub fun T₁ h₁ hn => sum_eq_zero fun T₂ _ => by rw [zero T₁ h₁ hn]; ring]
    refine sum_le_sum fun T₁ h₁ => ?_
    rw [← sum_subset sub fun T₂ h₂ hn => by rw [zero T₂ h₂ hn]; ring]
    refine sum_le_sum fun T₂ h₂ => ?_
    have a₁ := abs_selbergWeight_le hP hg hξ (mem_powerset.mp (sub h₁))
    have a₂ := abs_selbergWeight_le hP hg hξ (mem_powerset.mp (sub h₂))
    rw [← hw] at a₁ a₂
    set r := ((I.filter fun i => T₁ ∪ T₂ ⊆ D i).card : ℝ) - X * ∏ p ∈ T₁ ∪ T₂, g p
    calc w T₁ * w T₂ * r ≤ |w T₁ * w T₂ * r| := le_abs_self _
      _ = |w T₁| * |w T₂| * |r| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * 1 * |r| := by gcongr
      _ = |r| := by ring
  have main := selberg_main_term hP hg hξ
  rw [← hw] at main
  rw [step2, step3, main] at step1
  rw [div_eq_mul_one_div X]
  linarith

theorem sum_inv_prod_le (hP : ∀ p ∈ P, p.Prime) (hξ : 1 ≤ ξ) :
    ∑ T ∈ divisorsBelow P ξ, (∏ p ∈ T, (p : ℝ))⁻¹ ≤ 1 + Real.log ξ := by
  have hP1 : ∀ p ∈ P, 1 ≤ p := fun p hp => (hP p hp).one_lt.le
  have cast : ∀ T : Finset ℕ, ∏ p ∈ T, (p : ℝ) = ((∏ p ∈ T, p : ℕ) : ℝ) := fun T => by
    push_cast
    rfl
  have one : ∀ T ∈ divisorsBelow P ξ, 1 ≤ ∏ p ∈ T, p := fun T hT => by
    have := one_le_prod_of_subset hP1 (mem_powerset.mp (mem_filter.mp hT).1)
    rw [cast] at this
    exact_mod_cast this
  calc ∑ T ∈ divisorsBelow P ξ, (∏ p ∈ T, (p : ℝ))⁻¹
      ≤ ∑ i ∈ range ⌊ξ⌋₊, ((i : ℝ) + 1)⁻¹ := by
        refine sum_le_sum_of_injOn (fun T => ∏ p ∈ T, p - 1) ?_ ?_ ?_ ?_
        · intro T hT T' hT' h
          simp only [mem_coe] at hT hT'
          have h' : ∏ p ∈ T, p = ∏ p ∈ T', p := by
            have := one T hT
            have := one T' hT'
            simp only at h
            omega
          have pT : ∀ p ∈ T, p.Prime := fun p hp =>
            hP p (mem_powerset.mp (mem_filter.mp hT).1 hp)
          have pT' : ∀ p ∈ T', p.Prime := fun p hp =>
            hP p (mem_powerset.mp (mem_filter.mp hT').1 hp)
          rw [← Nat.primeFactors_prod pT, ← Nat.primeFactors_prod pT', h']
        · intro i hi
          obtain ⟨T, hT, rfl⟩ := mem_image.mp hi
          have lt := (mem_filter.mp hT).2
          rw [cast] at lt
          have le : ∏ p ∈ T, p ≤ ⌊ξ⌋₊ := Nat.le_floor lt.le
          have := one T hT
          rw [mem_range]
          omega
        · intro T hT
          have := one T hT
          rw [cast, Nat.cast_sub this]
          simp
        · intro i _ _
          positivity
    _ = harmonic ⌊ξ⌋₊ := by
        simp only [harmonic]
        push_cast
        rfl
    _ ≤ 1 + Real.log ξ := harmonic_floor_le_one_add_log ξ hξ

theorem sum_pow_card_div_prod_le (hP : ∀ p ∈ P, p.Prime) (hξ : 1 ≤ ξ) (k : ℕ) :
    ∑ T ∈ divisorsBelow P ξ, (k : ℝ) ^ T.card / ∏ p ∈ T, (p : ℝ) ≤ (1 + Real.log ξ) ^ k := by
  have hP1 : ∀ p ∈ P, 1 ≤ p := fun p hp => (hP p hp).one_lt.le
  have lpos : 0 ≤ Real.log ξ := Real.log_nonneg hξ
  induction k with
  | zero =>
    calc ∑ T ∈ divisorsBelow P ξ, ((0 : ℕ) : ℝ) ^ T.card / ∏ p ∈ T, (p : ℝ)
        ≤ ∑ T ∈ divisorsBelow P ξ, if T = ∅ then 1 else 0 := by
          refine sum_le_sum fun T _ => ?_
          split_ifs with h
          · simp [h]
          · have : T.card ≠ 0 := fun c => h (card_eq_zero.mp c)
            simp [this]
      _ ≤ (1 + Real.log ξ) ^ 0 := by
          rw [sum_ite_eq']
          split_ifs <;> norm_num
  | succ k ih =>
    have expand : ∀ T ∈ divisorsBelow P ξ, ((k + 1 : ℕ) : ℝ) ^ T.card / ∏ p ∈ T, (p : ℝ) =
        ∑ U ∈ T.powerset, ((k : ℝ) ^ U.card / ∏ p ∈ U, (p : ℝ)) *
          (∏ p ∈ T \ U, (p : ℝ))⁻¹ := by
      intro T _
      have b := sum_pow_mul_eq_add_pow (k : ℝ) 1 T
      simp only [one_pow, mul_one] at b
      push_cast
      rw [← b, sum_div]
      refine sum_congr rfl fun U hU => ?_
      rw [← prod_sdiff (mem_powerset.mp hU)]
      ring
    have memU : ∀ T ∈ divisorsBelow P ξ, ∀ U ⊆ T, U ∈ divisorsBelow P ξ := by
      intro T hT U hU
      rw [divisorsBelow, mem_filter, mem_powerset] at hT ⊢
      exact ⟨hU.trans hT.1, lt_of_le_of_lt (prod_le_prod_of_subset_of_le hP1 hU hT.1) hT.2⟩
    rw [sum_congr rfl expand]
    rw [sum_comm' (t' := divisorsBelow P ξ) (s' := fun U => (divisorsBelow P ξ).filter (U ⊆ ·))
      (fun T U => by
        simp only [mem_filter, mem_powerset]
        constructor
        · rintro ⟨hT, hU⟩
          exact ⟨⟨hT, hU⟩, memU T hT U hU⟩
        · rintro ⟨⟨hT, hU⟩, _⟩
          exact ⟨hT, hU⟩)]
    calc ∑ U ∈ divisorsBelow P ξ, ∑ T ∈ (divisorsBelow P ξ).filter (U ⊆ ·),
          ((k : ℝ) ^ U.card / ∏ p ∈ U, (p : ℝ)) * (∏ p ∈ T \ U, (p : ℝ))⁻¹
        ≤ ∑ U ∈ divisorsBelow P ξ, ((k : ℝ) ^ U.card / ∏ p ∈ U, (p : ℝ)) *
            ∑ V ∈ divisorsBelow P ξ, (∏ p ∈ V, (p : ℝ))⁻¹ := by
          refine sum_le_sum fun U _ => ?_
          rw [mul_sum]
          refine sum_le_sum_of_injOn (fun T => T \ U) ?_ ?_ ?_ ?_
          · intro T hT T' hT' h
            simp only [mem_coe, mem_filter] at hT hT'
            simp only at h
            rw [← sdiff_union_of_subset hT.2, ← sdiff_union_of_subset hT'.2, h]
          · intro V hV
            obtain ⟨T, hT, rfl⟩ := mem_image.mp hV
            exact memU T (mem_filter.mp hT).1 _ sdiff_subset
          · intro T _
            exact le_rfl
          · intro V hV _
            have := one_le_prod_of_subset hP1 (mem_powerset.mp (mem_filter.mp hV).1)
            have : 0 ≤ (k : ℝ) ^ U.card / ∏ p ∈ U, (p : ℝ) := by positivity
            positivity
      _ = (∑ U ∈ divisorsBelow P ξ, (k : ℝ) ^ U.card / ∏ p ∈ U, (p : ℝ)) *
            ∑ V ∈ divisorsBelow P ξ, (∏ p ∈ V, (p : ℝ))⁻¹ := by rw [sum_mul]
      _ ≤ (1 + Real.log ξ) ^ k * (1 + Real.log ξ) := by
          refine mul_le_mul ih (sum_inv_prod_le hP hξ) ?_ (by positivity)
          exact sum_nonneg fun V hV => by
            have := one_le_prod_of_subset hP1 (mem_powerset.mp (mem_filter.mp hV).1)
            positivity
      _ = (1 + Real.log ξ) ^ (k + 1) := by ring

theorem sum_pow_card_le (hP : ∀ p ∈ P, p.Prime) (hξ : 1 ≤ ξ) (k : ℕ) :
    ∑ T ∈ divisorsBelow P ξ, (k : ℝ) ^ T.card ≤ ξ * (1 + Real.log ξ) ^ k := by
  have hP1 : ∀ p ∈ P, 1 ≤ p := fun p hp => (hP p hp).one_lt.le
  calc ∑ T ∈ divisorsBelow P ξ, (k : ℝ) ^ T.card
      ≤ ∑ T ∈ divisorsBelow P ξ, ξ * ((k : ℝ) ^ T.card / ∏ p ∈ T, (p : ℝ)) := by
        refine sum_le_sum fun T hT => ?_
        have one := one_le_prod_of_subset hP1 (mem_powerset.mp (mem_filter.mp hT).1)
        have lt := (mem_filter.mp hT).2
        rw [mul_div_assoc', le_div_iff₀ (by linarith)]
        have : 0 ≤ (k : ℝ) ^ T.card := by positivity
        nlinarith
    _ = ξ * ∑ T ∈ divisorsBelow P ξ, (k : ℝ) ^ T.card / ∏ p ∈ T, (p : ℝ) := by rw [mul_sum]
    _ ≤ ξ * (1 + Real.log ξ) ^ k := by
        gcongr
        exact sum_pow_card_div_prod_le hP hξ k

theorem selberg_error_le (hP : ∀ p ∈ P, p.Prime) (hξ : 1 ≤ ξ) {C : ℝ} (hC : 0 ≤ C)
    (r : Finset ℕ → ℝ) (hr : ∀ U ⊆ P, |r U| ≤ C * 4 ^ U.card) :
    ∑ T₁ ∈ divisorsBelow P ξ, ∑ T₂ ∈ divisorsBelow P ξ, |r (T₁ ∪ T₂)| ≤
      C * (ξ * (1 + Real.log ξ) ^ 4) ^ 2 := by
  have s := sum_pow_card_le hP hξ 4
  push_cast at s
  have nn : 0 ≤ ∑ T ∈ divisorsBelow P ξ, (4 : ℝ) ^ T.card := by positivity
  calc ∑ T₁ ∈ divisorsBelow P ξ, ∑ T₂ ∈ divisorsBelow P ξ, |r (T₁ ∪ T₂)|
      ≤ ∑ T₁ ∈ divisorsBelow P ξ, ∑ T₂ ∈ divisorsBelow P ξ,
          C * ((4 : ℝ) ^ T₁.card * 4 ^ T₂.card) := by
        refine sum_le_sum fun T₁ h₁ => sum_le_sum fun T₂ h₂ => ?_
        have u : T₁ ∪ T₂ ⊆ P := union_subset (mem_powerset.mp (mem_filter.mp h₁).1)
          (mem_powerset.mp (mem_filter.mp h₂).1)
        refine (hr _ u).trans ?_
        rw [← pow_add]
        gcongr
        · norm_num
        · exact card_union_le _ _
    _ = C * (∑ T ∈ divisorsBelow P ξ, (4 : ℝ) ^ T.card) ^ 2 := by
        rw [sq, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun T₁ _ => ?_
        rw [mul_sum]
    _ ≤ C * (ξ * (1 + Real.log ξ) ^ 4) ^ 2 := by
        gcongr

end
end B0141
