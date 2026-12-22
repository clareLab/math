module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0014.LayerDeletion

open Finset

variable {α : Type} [DecidableEq α]

def good (V : Finset α) (F : Finset (Finset α)) (i : ℕ) :=
  (V.powersetCard i).filter fun A => ∀ e ∈ F, ¬ e ⊆ A

theorem mem {V : Finset α} {F : Finset (Finset α)} {i : ℕ} {A : Finset α} :
    A ∈ good V F i ↔ (A ⊆ V ∧ A.card = i) ∧ ∀ e ∈ F, ¬ e ⊆ A := by
  simp only [good, mem_filter, mem_powersetCard]

theorem zero (V : Finset α) (F : Finset (Finset α)) (hf : ∀ e ∈ F, 0 < e.card) :
    (good V F 0).card = 1 := by
  have he : good V F 0 = {∅} := by
    ext A
    rw [mem, mem_singleton]
    constructor
    · exact fun h => card_eq_zero.mp h.1.2
    · rintro rfl
      refine ⟨⟨empty_subset _, rfl⟩, ?_⟩
      intro e h hsub
      exact (not_lt.mpr (card_le_card hsub)) (hf e h)
  simp [he]

theorem step (V : Finset α) (F : Finset (Finset α)) (i : ℕ) :
    (V.card-i) * (good V F i).card ≤ (i+1) * (good V F (i+1)).card +
      ∑ e ∈ F.filter (fun e => e.card ≤ i+1),
        e.card * (good V F (i+1-e.card)).card := by
  let next := fun A : Finset α => (V \ A).image (fun x => (A, x))
  let suc := fun T : Finset α => T.image (fun x => (T.erase x, x))
  let bad := fun e : Finset α =>
    (good V F (i+1-e.card)).biUnion fun B => e.image (fun x => (B ∪ e.erase x, x))
  let J := F.filter fun e => e.card ≤ i+1
  have pair : ((good V F i : Finset (Finset α)) : Set (Finset α)).PairwiseDisjoint next := by
    intro A _ B _ h
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨x, _, rfl⟩ := mem_image.mp hz
    obtain ⟨y, _, he⟩ := mem_image.mp hz'
    exact h (congrArg Prod.fst he).symm
  have count : ((good V F i).biUnion next).card = (V.card-i) * (good V F i).card := by
    rw [card_biUnion pair]
    calc
      _ = ∑ _A ∈ good V F i, (V.card-i) := by
        apply sum_congr rfl
        intro A h
        obtain ⟨⟨hs, hc⟩, _⟩ := mem.mp h
        dsimp [next]
        rw [card_image_of_injective _ (fun x y h => congrArg Prod.snd h),
            card_sdiff_of_subset hs, hc]
      _ = _ := by simp [Nat.mul_comm]
  have sub : (good V F i).biUnion next ⊆
      ((good V F (i+1)).biUnion suc) ∪ (J.biUnion bad) := by
    intro z hz
    obtain ⟨A, hA, hz⟩ := mem_biUnion.mp hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    obtain ⟨hv, hn⟩ := mem_sdiff.mp hx
    obtain ⟨⟨hs, hc⟩, avoids⟩ := mem.mp hA
    have hc' : (insert x A).card=i+1 := by rw [card_insert_of_notMem hn, hc]
    by_cases ok : ∀ e ∈ F, ¬ e ⊆ insert x A
    · apply mem_union_left
      refine mem_biUnion.mpr ⟨insert x A, mem.mpr ⟨⟨insert_subset hv hs, hc'⟩, ok⟩, ?_⟩
      exact mem_image.mpr ⟨x, mem_insert_self _ _, by simp [hn]⟩
    · push Not at ok
      obtain ⟨e, he, het⟩ := ok
      have ex : x ∈ e := by
        by_contra no
        apply avoids e he
        intro y hy
        exact (mem_insert.mp (het hy)).resolve_left (by rintro rfl; exact no hy)
      let B := insert x A \ e
      have bsub : B ⊆ A := by
        intro y hy
        obtain ⟨h1, h2⟩ := mem_sdiff.mp hy
        exact (mem_insert.mp h1).resolve_left (by rintro rfl; exact h2 ex)
      have bc : B.card=i+1-e.card := by
        unfold B
        rw [card_sdiff_of_subset het, hc']
      have bg : B ∈ good V F (i+1-e.card) :=
        mem.mpr ⟨⟨bsub.trans hs, bc⟩, fun a ha hab => avoids a ha (hab.trans bsub)⟩
      have eq : B ∪ e.erase x = A := by
        ext y
        by_cases ey : y ∈ e <;> by_cases yx : y=x
        · subst y; simp [B, hn, ex]
        · have ya : y ∈ A := (mem_insert.mp (het ey)).resolve_left yx
          simp [B, ey, yx, ya]
        · subst y; contradiction
        · simp [B, ey, yx]
      apply mem_union_right
      have ec : e.card ≤ i+1 := hc' ▸ card_le_card het
      refine mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨he, ec⟩, ?_⟩
      exact mem_biUnion.mpr ⟨B, bg, mem_image.mpr ⟨x, ex, by simp [eq]⟩⟩
  have left : ((good V F (i+1)).biUnion suc).card ≤ (i+1)*(good V F (i+1)).card := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _T ∈ good V F (i+1), (i+1) := by
        apply sum_le_sum
        intro T h
        exact card_image_le.trans (mem.mp h).1.2.le
      _ = _ := by simp [Nat.mul_comm]
  have right : (J.biUnion bad).card ≤
        ∑ e ∈ J, e.card * (good V F (i+1-e.card)).card := by
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro e _
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _B ∈ good V F (i+1-e.card), e.card := sum_le_sum (fun _ _ => card_image_le)
      _ = _ := by simp [Nat.mul_comm]
  rw [← count]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add left right))

def count (V : Finset α) (F : Finset (Finset α)) (i : ℕ) : ℝ :=
  (good V F i).card

def weightDeriv (F : Finset (Finset α)) (θ : ℝ) :=
  ∑ e ∈ F, (e.card:ℝ) * θ^(e.card-1)

theorem back (a : ℕ → ℝ) (i : ℕ) (θ : ℝ) (pos : 0 ≤ θ)
    (h : ∀ j < i, a j ≤ θ * a (j+1)) (l : ℕ) (small : l ≤ i) :
    a (i-l) ≤ θ^l * a i := by
  induction l with
  | zero => simp
  | succ l ih =>
    have step' := h (i-(l+1)) (by omega)
    rw [show i-(l+1)+1=i-l by omega] at step'
    rw [pow_succ', mul_assoc]
    exact step'.trans (mul_le_mul_of_nonneg_left (ih (by omega)) pos)

theorem step_real (V : Finset α) (F : Finset (Finset α)) {i : ℕ} (hi : i ≤ V.card) :
    ((V.card:ℝ)-i) * count V F i ≤ ((i:ℝ)+1) * count V F (i+1) +
      ∑ e ∈ F.filter (fun e => e.card ≤ i+1),
        (e.card:ℝ) * count V F (i+1-e.card) := by
  have h := (Nat.cast_le (α := ℝ)).mpr (step V F i)
  push_cast [Nat.cast_sub hi] at h
  exact h

theorem one_level (V : Finset α) (F : Finset (Finset α)) (hf : ∀ e ∈ F, 0 < e.card)
    (i : ℕ) (hi : 4*i ≤ V.card)
    (θ δ : ℝ) (pos : 0 ≤ θ) (del : 0 ≤ δ)
    (hderiv : weightDeriv F θ ≤ V.card * δ/2)
    (prev : ∀ j < i, count V F j ≤ θ * count V F (j+1)) :
    ((V.card:ℝ) - i)*(1-δ)*count V F i ≤ ((i:ℝ)+1)*count V F (i+1) := by
  have nonneg : 0 ≤ count V F i := Nat.cast_nonneg _
  have bad :
      ∑ e ∈ F.filter (fun e => e.card ≤ i+1),
       (e.card:ℝ) * count V F (i+1-e.card) ≤ weightDeriv F θ * count V F i := by
    unfold weightDeriv
    rw [sum_mul]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (filter_subset (fun e : Finset α => e.card ≤ i+1) F) (fun e _ _ => by positivity))
    apply sum_le_sum
    intro e he
    have e1 := hf e (mem_filter.mp he).1
    have e2 := (mem_filter.mp he).2
    rw [show i+1-e.card=i-(e.card-1) by omega, mul_assoc]
    exact mul_le_mul_of_nonneg_left (back _ i θ pos prev _ (by omega)) (Nat.cast_nonneg _)
  have hn : (4:ℝ)*i ≤ V.card := by exact_mod_cast hi
  have ll : weightDeriv F θ ≤ ((V.card:ℝ)-i)*δ := by
    apply hderiv.trans
    nlinarith
  have hh := step_real V F (i:=i) (by omega)
  nlinarith [mul_le_mul_of_nonneg_right ll nonneg]

theorem backward (V : Finset α) (F : Finset (Finset α)) (hf : ∀ e ∈ F, 0 < e.card)
    (k : ℕ) (hk : 4*k ≤ V.card)
    (θ δ : ℝ) (pos : 0 ≤ θ) (hθ : 2*(k:ℝ) ≤ θ*V.card)
    (del : 0 ≤ δ) (del' : δ ≤ 1/4) (hderiv : weightDeriv F θ ≤ V.card * δ/2) :
    ∀ i < k, count V F i ≤ θ * count V F (i+1) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro less
    have h := one_level V F hf i (by omega) θ δ pos del hderiv
      (fun j hj => ih j hj (by omega))
    have h4 : 4*(i:ℝ) ≤ V.card := by exact_mod_cast (show 4*i ≤ V.card by omega)
    have h1 : (i:ℝ)+1 ≤ k := by exact_mod_cast less
    have h2 : (V.card:ℝ)/2 ≤ (V.card - (i:ℝ))*(1-δ) := by nlinarith
    have au : 0 ≤ count V F i := Nat.cast_nonneg _
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < i + 1 by positivity)
    have bound : (i:ℝ)+1 ≤ θ*((V.card:ℝ)-i)*(1-δ) := by
      nlinarith [mul_le_mul_of_nonneg_left h2 pos]
    nlinarith [mul_le_mul_of_nonneg_left h pos, mul_le_mul_of_nonneg_right bound au]

theorem binom_step (n i : ℕ) (hi : i < n) :
    (n.choose (i+1):ℝ)*((i:ℝ)+1) = ((n:ℝ)-i)*n.choose i := by
  cases n with
  | zero => omega
  | succ n =>
    have a := (Nat.add_one_mul_choose_eq n i)
    have b := (Nat.choose_mul_succ_eq n i)
    have h : (n+1).choose (i+1)*(i+1) = (n+1-i)*(n+1).choose i := by
      rw [← a, Nat.mul_comm, b, Nat.mul_comm]
    have s := congrArg (fun z : ℕ => (z:ℝ)) h
    simp only [Nat.cast_mul, Nat.cast_sub (show i ≤ n+1 by omega), Nat.cast_add, Nat.cast_one] at s
    simpa only [Nat.cast_add, Nat.cast_one] using s

theorem layers (V : Finset α) (F : Finset (Finset α)) (hf : ∀ e ∈ F, 0 < e.card)
    (k : ℕ) (hk : 4*k ≤ V.card)
    (θ δ : ℝ) (pos : 0 ≤ θ) (hθ : 2*(k:ℝ) ≤ θ*V.card)
    (del : 0 ≤ δ) (del' : δ ≤ 1/4) (hderiv : weightDeriv F θ ≤ V.card * δ/2) :
    (V.card.choose k:ℝ) * (1-δ)^k ≤ count V F k := by
  have back' := backward V F hf k hk θ δ pos hθ del del' hderiv
  have hh : ∀ i ≤ k, (V.card.choose i:ℝ)*(1-δ)^i ≤ count V F i := by
    intro i
    induction i with
    | zero => simp [count, zero V F hf]
    | succ i ih =>
      intro hi
      have h := one_level V F hf i (by omega) θ δ pos del hderiv
        (fun j hj => back' j (by omega))
      have a : ((V.card:ℝ) - i)*(1-δ) ≥ 0 := mul_nonneg
        (sub_nonneg.mpr (by exact_mod_cast (show i≤V.card by omega))) (by linarith)
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < i + 1 by positivity)
      calc
        _ = ((V.card:ℝ)-i)*(1-δ)*((V.card.choose i:ℝ)*(1-δ)^i) := by
          rw [pow_succ, ← mul_assoc, mul_comm ((i:ℝ)+1), binom_step V.card i (by omega)]
          ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left (ih (by omega)) a).trans h
  exact hh k le_rfl

def weight (F : Finset (Finset α)) (q : ℝ) : ℝ :=
  ∑ e ∈ F, q^e.card

omit [DecidableEq α] in
theorem mul_weightDeriv_le_weight (F : Finset (Finset α)) (hf : ∀ e ∈ F, 0 < e.card)
    (θ : ℝ) (pos : 0 ≤ θ) : 2*θ*weightDeriv F θ ≤ weight F (2*θ) := by
  unfold weightDeriv weight
  rw [mul_sum]
  apply sum_le_sum
  intro e he
  have hc := hf e he
  have aux : ∀ l : ℕ, (0:ℕ) < l → 2*θ*(l*θ^(l-1)) ≤ (2*θ)^l := by
    intro l hl
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    have h : (↑(i+1 : ℕ) : ℝ) ≤ 2^i := by
      exact_mod_cast (show i+1 ≤ 2^i from Nat.lt_two_pow_self)
    rw [Nat.succ_sub_one, pow_succ', mul_pow]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h
      (pow_nonneg pos i)) (by positivity)
  exact aux _ hc

theorem exp_neg_two_mul_le (δ : ℝ) (a : 0 ≤ δ) (b : δ ≤ 1/4) :
    Real.exp (-(2*δ)) ≤ 1-δ := by
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  have l := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*δ))
    (show (0:ℝ) ≤ 1-δ by linarith)
  nlinarith

theorem weighted (V : Finset α) (F : Finset (Finset α))
    (hf : ∀ e ∈ F, 0 < e.card) (k : ℕ) (hk : 4*k ≤ V.card) (kp : 0 < k)
    (q : ℝ) (qp : 0 < q) (hq : q * V.card = 4*k)
    (hW : weight F q ≤ k/2) :
    (V.card.choose k:ℝ) * Real.exp (-(weight F q)) ≤ count V F k := by
  let δ := weight F q / (2*(k:ℝ))
  have wk : 0 < (k:ℝ) := by exact_mod_cast kp
  have ww : 0 ≤ weight F q := sum_nonneg (fun _ _ => by positivity)
  have dn : 0 ≤ δ := by unfold δ; positivity
  have kb : 2*(k:ℝ)*δ = weight F q := mul_div_cancel₀ _ (by positivity)
  have du : δ ≤ (1:ℝ)/4 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*(k:ℝ))).mpr
    linarith
  have lb : weightDeriv F (q/2) ≤ V.card * δ/2 := by
    have H := mul_weightDeriv_le_weight F hf (q/2) (by positivity)
    rw [show (2:ℝ)*(q/2) = q by ring] at H
    apply le_of_mul_le_mul_left _ qp
    calc
      _ ≤ weight F q := H
      _ = q * (V.card * δ / 2) := by rw [← kb]; nlinarith [congrArg (fun z : ℝ => z*δ) hq]
  have low := layers V F hf k hk (q/2) δ (by positivity) (by linarith) dn du lb
  apply le_trans _ low
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [show -(weight F q) = (k:ℝ) * (-(2*δ)) by linarith, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_two_mul_le _ dn du) k

end B0014.LayerDeletion
