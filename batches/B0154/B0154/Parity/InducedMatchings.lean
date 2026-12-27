module

public import B0154.Parity.Typical
public import B0154.Sampling.InducedMatchings
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace B0154

open Finset Real Classical

noncomputable section

section Marginals

variable {Ω α β : Type} [Fintype Ω] [Fintype α] [Fintype β] {d : ℕ}

omit [Fintype α] in
theorem sum_law_triple_snd {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → Fin d) (z : Fin d) (x : α) :
    ∑ y, law μ (fun ω => (Z ω, X ω, Y ω)) (z, x, y) = law μ (fun ω => (X ω, Z ω)) (x, z) := by
  rw [← sum_law_pair_univ hμ Y (fun ω => (X ω, Z ω)) (x, z)]
  refine sum_congr rfl fun y _ => law_eq_law fun ω => ?_
  simp only [Prod.mk.injEq]
  tauto

omit [Fintype β] in
theorem sum_law_triple_fst {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → Fin d) (z : Fin d) (y : β) :
    ∑ x, law μ (fun ω => (Z ω, X ω, Y ω)) (z, x, y) = law μ (fun ω => (Y ω, Z ω)) (y, z) := by
  rw [← sum_law_pair_univ hμ X (fun ω => (Y ω, Z ω)) (y, z)]
  refine sum_congr rfl fun x _ => law_eq_law fun ω => ?_
  simp only [Prod.mk.injEq]
  tauto

theorem sum_sum_law_triple {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → Fin d) (z : Fin d) :
    ∑ x, ∑ y, law μ (fun ω => (Z ω, X ω, Y ω)) (z, x, y) = law μ Z z := by
  simp_rw [sum_law_triple_snd hμ X Y Z z]
  exact sum_law_pair_univ hμ X Z z

end Marginals

variable {Ω S T : Type} [Fintype Ω]

theorem law_pos_of_pair_pos_left {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {f : Ω → S} {g : Ω → T}
    {s : S} {t : T} (h : 0 < law μ (fun ω => (f ω, g ω)) (s, t)) : 0 < law μ f s :=
  h.trans_le (law_le_law hμ fun _ h' => congrArg Prod.fst h')

theorem law_pos_of_pair_pos_right {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {f : Ω → S} {g : Ω → T}
    {s : S} {t : T} (h : 0 < law μ (fun ω => (f ω, g ω)) (s, t)) : 0 < law μ g t :=
  h.trans_le (law_le_law hμ fun _ h' => congrArg Prod.snd h')

theorem le_mul_exp_of_log_div_le {p q c : ℝ} (hp : 0 < p) (hq : 0 < q) (h : log (p / q) ≤ c) :
    p ≤ exp c * q := by
  have := (log_le_iff_le_exp (div_pos hp hq)).1 h
  rwa [div_le_iff₀ hq] at this

theorem mul_ite_le {p : Prop} [Decidable p] {a : ℝ} (ha : 0 ≤ a) :
    a * (if p then 1 else 0) ≤ a := by
  split_ifs <;> simp [ha]

theorem mul_ite_nonneg {p : Prop} [Decidable p] {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ a * (if p then 1 else 0) := by
  split_ifs <;> simp [ha]

theorem log_le_mul_add {x c : ℝ} (hx : 0 < x) (hc : 0 < c) : log x ≤ c * x + log (1 / c) - 1 := by
  have h := log_le_sub_one_of_pos (mul_pos hc hx)
  rw [log_mul hc.ne' hx.ne'] at h
  rw [one_div, log_inv]
  linarith

set_option maxHeartbeats 1000000 in
theorem hasInducedMatchings_of_colour_entropy (C₀ c₁ : ℝ) (hC₀ : 0 ≤ C₀) (hc₁ : 0 < c₁) :
    ∃ α₀ L₀ : ℝ, 0 < α₀ ∧ ∀ (Ω α β : Type) [Fintype Ω] [Fintype α] [Fintype β] (d : ℕ)
      (μ : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (Z : Ω → Fin d) (P : α → Finset (Fin d))
      (Q : β → Finset (Fin d)), IsLaw μ → (∀ ω, 0 < μ ω → P (X ω) ∩ Q (Y ω) = {Z ω}) →
      mutualInfo μ X Z ≤ C₀ → mutualInfo μ Y Z ≤ C₀ →
      c₁ * log d ≤ entropy μ Z - mutualInfo μ X Y → L₀ ≤ log d →
      ∃ m : ℕ, c₁ / 2 * log d ≤ log m ∧ log m ≤ 4 * log d + 3 ∧
        HasInducedMatchings (Fin m) (Fin m) ((m : ℝ) ^ (1 / 2 + c₁ / 32)) (α₀ * m) := by
  have hc₁ne : c₁ ≠ 0 := hc₁.ne'
  set C := 32 * (C₀ + 1) / c₁ with hC
  set β₁ := c₁ / 16 with hβ₁
  have hβ₁pos : 0 < β₁ := by rw [hβ₁]; linarith
  set c₃ := (β₁ / 2) ^ 2 / (16 * (exp C + exp (2 * C))) with hc₃
  have hc₃pos : 0 < c₃ := div_pos (pow_pos (by linarith) 2) (by positivity)
  set L₁ := 16 / c₁ * (3 * (1 / 2 + c₁ / 32) + log (16 / c₁) + log (12 / (c₃ * β₁)))
    with hL₁
  refine ⟨c₃ / 2, max (max 1 (16 / c₁)) L₁, half_pos hc₃pos, ?_⟩
  intro Ω α β _ _ _ d μ X Y Z P Q hμ hPQ hXZ hYZ hH hL₀
  have hL1 : 1 ≤ log (d : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL₀
  have hLc : 16 / c₁ ≤ log (d : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL₀
  have hLL₁ : L₁ ≤ log (d : ℝ) := le_trans (le_max_right _ _) hL₀
  have hdpos : (0 : ℝ) < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · rw [h0, Nat.cast_zero, log_zero] at hL1
      linarith
    · exact_mod_cast h0
  set L := log (d : ℝ) with hLdef
  have hLpos : 0 < L := by linarith
  have hhL0 : 0 ≤ c₁ / 2 * L := mul_nonneg (by linarith) hLpos.le
  have hd : (d : ℝ) = exp L := (exp_log hdpos).symm
  have hgood := typical_prob_ge hμ X Y Z hc₁ hC₀ hL1 hLc hd hXZ hYZ hH
  set G : Fin d → ℝ := fun z => ∑ x, ∑ y, law μ (fun ω => (Z ω, X ω, Y ω)) (z, x, y) *
    (if IsTypical μ X Y Z L (c₁ / 2) C x y z then 1 else 0) with hG
  have hGsum : β₁ ≤ ∑ z, G z := by
    refine hgood.trans (le_of_eq ((sum_mul_comp_univ μ (fun ω => (Z ω, X ω, Y ω))
      (fun p => if IsTypical μ X Y Z L (c₁ / 2) C p.2.1 p.2.2 p.1 then 1 else 0)).trans ?_))
    simp only [Fintype.sum_prod_type]
    rfl
  have hG0 : ∀ z, 0 ≤ G z := fun z => by
    simp only [hG]
    exact sum_nonneg fun x _ => sum_nonneg fun y _ => mul_ite_nonneg (law_nonneg hμ.1 _ _)
  have hGle : ∀ z, G z ≤ law μ Z z := by
    intro z
    rw [← sum_sum_law_triple hμ.1 X Y Z z]
    simp only [hG]
    exact sum_le_sum fun x _ => sum_le_sum fun y _ => mul_ite_le (law_nonneg hμ.1 _ _)
  set S := univ.filter (fun z => 0 < G z ∧ β₁ / 2 * law μ Z z ≤ G z) with hS
  have hSmass : β₁ / 2 ≤ ∑ z ∈ S, law μ Z z := by
    have h1 : ∑ z ∈ S, G z ≤ ∑ z ∈ S, law μ Z z := sum_le_sum fun z _ => hGle z
    have h2 : ∑ z ∈ univ.filter (fun z => ¬(0 < G z ∧ β₁ / 2 * law μ Z z ≤ G z)), G z ≤
        ∑ z, β₁ / 2 * law μ Z z := by
      refine (sum_le_sum fun z hz => ?_).trans (sum_le_sum_of_subset_of_nonneg
        (filter_subset _ _) fun z _ _ => mul_nonneg (by linarith) (law_nonneg hμ.1 _ _))
      simp only [mem_filter, mem_univ, true_and, not_and_or, not_lt, not_le] at hz
      rcases hz with h | h
      · linarith [hG0 z, mul_nonneg (by linarith : 0 ≤ β₁ / 2) (law_nonneg hμ.1 Z z)]
      · exact h.le
    have h3 := sum_filter_add_sum_filter_not univ
      (fun z => 0 < G z ∧ β₁ / 2 * law μ Z z ≤ G z) G
    rw [← hS] at h3
    rw [← mul_sum, sum_law_univ hμ Z] at h2
    linarith
  have hSprop : ∀ z ∈ S, 0 < law μ Z z ∧ c₁ / 2 * L ≤ -log (law μ Z z) ∧
      -log (law μ Z z) ≤ 2 * L := by
    intro z hz
    have hz' := (mem_filter.1 hz).2
    obtain ⟨x, y, hpos, htz⟩ : ∃ x y, 0 < law μ (fun ω => (Z ω, X ω, Y ω)) (z, x, y) ∧
        IsTypical μ X Y Z L (c₁ / 2) C x y z := by
      by_contra hc
      push Not at hc
      have : G z = 0 := by
        simp only [hG]
        refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
        by_cases ht : IsTypical μ X Y Z L (c₁ / 2) C x y z
        · have h0 : law μ (fun ω => (Z ω, X ω, Y ω)) (z, x, y) = 0 :=
            le_antisymm (not_lt.1 fun h => hc x y h ht) (law_nonneg hμ.1 _ _)
          rw [h0, zero_mul]
        · rw [ite_eq_right ht, mul_zero]
      linarith [hz'.1]
    have hpz : 0 < law μ Z z := hpos.trans_le (law_le_law hμ.1 fun _ h => congrArg Prod.fst h)
    obtain ⟨h1, h2, -, -⟩ := htz
    exact ⟨hpz, by linarith [le_max_right (log (law μ (fun ω => (X ω, Y ω)) (x, y) /
      (law μ X x * law μ Y y))) 0], h1⟩
  have hmaps : ∀ z ∈ S, ⌊-log (law μ Z z)⌋₊ ∈ range (⌊2 * L⌋₊ + 1) := fun z hz => by
    rw [mem_range]
    exact Nat.lt_succ_of_le (Nat.floor_mono (hSprop z hz).2.2)
  have hn : (0 : ℝ) < ((⌊2 * L⌋₊ + 1 : ℕ) : ℝ) := by positivity
  have hbe : ((⌊2 * L⌋₊ + 1 : ℕ) : ℝ) * (β₁ / 2 / ((⌊2 * L⌋₊ + 1 : ℕ) : ℝ)) = β₁ / 2 := by
    rw [mul_div_assoc']
    exact mul_div_cancel_left₀ _ hn.ne'
  obtain ⟨l, -, hl⟩ := exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum
    (w := fun z => law μ Z z) (b := β₁ / 2 / ((⌊2 * L⌋₊ + 1 : ℕ) : ℝ)) hmaps ⟨0, by simp⟩
    (by rw [card_range, nsmul_eq_mul, hbe]; exact hSmass)
  set J := S.filter (fun z => ⌊-log (law μ Z z)⌋₊ = l) with hJ
  have hl' : β₁ / 2 / ((⌊2 * L⌋₊ + 1 : ℕ) : ℝ) ≤ ∑ z ∈ J, law μ Z z := hl
  have hbpos : 0 < β₁ / 2 / ((⌊2 * L⌋₊ + 1 : ℕ) : ℝ) := div_pos (by linarith) hn
  obtain ⟨z₀, hz₀⟩ : J.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    rw [h, sum_empty] at hl'
    linarith
  have hJS : ∀ z ∈ J, z ∈ S ∧ ⌊-log (law μ Z z)⌋₊ = l := fun z hz => mem_filter.1 hz
  obtain ⟨hp₀, hlow₀, hup₀⟩ := hSprop z₀ (hJS z₀ hz₀).1
  have hlup : (l : ℝ) ≤ 2 * L := by
    rw [← (hJS z₀ hz₀).2]
    exact (Nat.floor_le (hhL0.trans hlow₀)).trans hup₀
  have hllow : c₁ / 2 * L < l + 1 := by
    rw [← (hJS z₀ hz₀).2]
    exact hlow₀.trans_lt (Nat.lt_floor_add_one _)
  have hJcard : β₁ / 2 / ((⌊2 * L⌋₊ + 1 : ℕ) : ℝ) * exp l ≤ J.card := by
    have h1 : ∀ z ∈ J, law μ Z z ≤ exp (-(l : ℝ)) := by
      intro z hz
      obtain ⟨hzS, hfz⟩ := hJS z hz
      obtain ⟨hp, hlo, -⟩ := hSprop z hzS
      have hfl : (l : ℝ) ≤ -log (law μ Z z) := by
        rw [← hfz]
        exact Nat.floor_le (hhL0.trans hlo)
      calc law μ Z z = exp (log (law μ Z z)) := (exp_log hp).symm
        _ ≤ exp (-(l : ℝ)) := exp_le_exp.2 (by linarith)
    have h2 : ∑ z ∈ J, law μ Z z ≤ J.card * exp (-(l : ℝ)) := by
      calc _ ≤ ∑ _z ∈ J, exp (-(l : ℝ)) := sum_le_sum h1
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    have h3 := hl'.trans h2
    rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)] at h3
    exact h3
  have hpk : ∀ k : {z // z ∈ J}, 0 < law μ Z k.1 := fun k => (hSprop k.1 (hJS k.1 k.2).1).1
  have hK1 : 1 ≤ exp (2 * ((l : ℝ) + 1) - c₁ / 2 * L) := one_le_exp (by linarith)
  let q : {z // z ∈ J} → α → β → ℝ := fun k x y =>
    law μ (fun ω => (Z ω, X ω, Y ω)) (k.1, x, y) *
      (if IsTypical μ X Y Z L (c₁ / 2) C x y k.1 then 1 else 0) / law μ Z k.1
  have hq : ∀ k x y, 0 ≤ q k x y := fun k x y =>
    div_nonneg (mul_ite_nonneg (law_nonneg hμ.1 _ _)) (law_nonneg hμ.1 _ _)
  have h1 : ∀ k : {z // z ∈ J}, β₁ / 2 ≤ ∑ x, ∑ y, q k x y := by
    intro k
    have hk := (mem_filter.1 (hJS k.1 k.2).1).2
    have e : ∑ x, ∑ y, q k x y = G k.1 / law μ Z k.1 := by
      simp only [q, hG]
      rw [sum_div]
      exact sum_congr rfl fun x _ => by rw [sum_div]
    rw [e, le_div_iff₀ (hpk k)]
    exact hk.2
  have h2a : ∀ (k : {z // z ∈ J}) (x : α), ∑ y, q k x y ≤ exp C * law μ X x := by
    intro k x
    have hp := hpk k
    have e : ∑ y, q k x y = (∑ y, law μ (fun ω => (Z ω, X ω, Y ω)) (k.1, x, y) *
        (if IsTypical μ X Y Z L (c₁ / 2) C x y k.1 then 1 else 0)) / law μ Z k.1 := by
      simp only [q]
      rw [sum_div]
    rw [e, div_le_iff₀ hp]
    by_cases hC' : log (law μ (fun ω => (X ω, Z ω)) (x, k.1) / (law μ X x * law μ Z k.1)) ≤ C
    · calc ∑ y, law μ (fun ω => (Z ω, X ω, Y ω)) (k.1, x, y) *
            (if IsTypical μ X Y Z L (c₁ / 2) C x y k.1 then 1 else 0)
          ≤ ∑ y, law μ (fun ω => (Z ω, X ω, Y ω)) (k.1, x, y) :=
            sum_le_sum fun y _ => mul_ite_le (law_nonneg hμ.1 _ _)
        _ = law μ (fun ω => (X ω, Z ω)) (x, k.1) := sum_law_triple_snd hμ.1 X Y Z k.1 x
        _ ≤ exp C * law μ X x * law μ Z k.1 := by
            rcases (law_nonneg hμ.1 (fun ω => (X ω, Z ω)) (x, k.1)).eq_or_lt with h0 | h0
            · rw [← h0]
              exact mul_nonneg (mul_nonneg (exp_pos _).le (law_nonneg hμ.1 _ _)) hp.le
            · rw [mul_assoc]
              exact le_mul_exp_of_log_div_le h0
                (mul_pos (law_pos_of_pair_pos_left hμ.1 h0) hp) hC'
    · have hnt : ∀ y, ¬IsTypical μ X Y Z L (c₁ / 2) C x y k.1 := fun y ht => by
        obtain ⟨-, -, h, -⟩ := ht
        exact hC' h
      have h0 : ∑ y, law μ (fun ω => (Z ω, X ω, Y ω)) (k.1, x, y) *
          (if IsTypical μ X Y Z L (c₁ / 2) C x y k.1 then 1 else 0) = 0 :=
        sum_eq_zero fun y _ => by rw [ite_eq_right (hnt y), mul_zero]
      rw [h0]
      exact mul_nonneg (mul_nonneg (exp_pos _).le (law_nonneg hμ.1 _ _)) hp.le
  have h2b : ∀ (k : {z // z ∈ J}) (y : β), ∑ x, q k x y ≤ exp C * law μ Y y := by
    intro k y
    have hp := hpk k
    have e : ∑ x, q k x y = (∑ x, law μ (fun ω => (Z ω, X ω, Y ω)) (k.1, x, y) *
        (if IsTypical μ X Y Z L (c₁ / 2) C x y k.1 then 1 else 0)) / law μ Z k.1 := by
      simp only [q]
      rw [sum_div]
    rw [e, div_le_iff₀ hp]
    by_cases hC' : log (law μ (fun ω => (Y ω, Z ω)) (y, k.1) / (law μ Y y * law μ Z k.1)) ≤ C
    · calc ∑ x, law μ (fun ω => (Z ω, X ω, Y ω)) (k.1, x, y) *
            (if IsTypical μ X Y Z L (c₁ / 2) C x y k.1 then 1 else 0)
          ≤ ∑ x, law μ (fun ω => (Z ω, X ω, Y ω)) (k.1, x, y) :=
            sum_le_sum fun x _ => mul_ite_le (law_nonneg hμ.1 _ _)
        _ = law μ (fun ω => (Y ω, Z ω)) (y, k.1) := sum_law_triple_fst hμ.1 X Y Z k.1 y
        _ ≤ exp C * law μ Y y * law μ Z k.1 := by
            rcases (law_nonneg hμ.1 (fun ω => (Y ω, Z ω)) (y, k.1)).eq_or_lt with h0 | h0
            · rw [← h0]
              exact mul_nonneg (mul_nonneg (exp_pos _).le (law_nonneg hμ.1 _ _)) hp.le
            · rw [mul_assoc]
              exact le_mul_exp_of_log_div_le h0
                (mul_pos (law_pos_of_pair_pos_left hμ.1 h0) hp) hC'
    · have hnt : ∀ x, ¬IsTypical μ X Y Z L (c₁ / 2) C x y k.1 := fun x ht => by
        obtain ⟨-, -, -, h⟩ := ht
        exact hC' h
      have h0 : ∑ x, law μ (fun ω => (Z ω, X ω, Y ω)) (k.1, x, y) *
          (if IsTypical μ X Y Z L (c₁ / 2) C x y k.1 then 1 else 0) = 0 :=
        sum_eq_zero fun x _ => by rw [ite_eq_right (hnt x), mul_zero]
      rw [h0]
      exact mul_nonneg (mul_nonneg (exp_pos _).le (law_nonneg hμ.1 _ _)) hp.le
  have h3 : ∀ (k : {z // z ∈ J}) (x : α) (y : β),
      q k x y ≤ exp (2 * ((l : ℝ) + 1) - c₁ / 2 * L) * (law μ X x * law μ Y y) := by
    intro k x y
    have hp := hpk k
    have hKXY : 0 ≤ exp (2 * ((l : ℝ) + 1) - c₁ / 2 * L) * (law μ X x * law μ Y y) :=
      mul_nonneg (exp_pos _).le (mul_nonneg (law_nonneg hμ.1 _ _) (law_nonneg hμ.1 _ _))
    simp only [q]
    by_cases ht : IsTypical μ X Y Z L (c₁ / 2) C x y k.1
    · rw [ite_eq_left ht, mul_one, div_le_iff₀ hp]
      rcases (law_nonneg hμ.1 (fun ω => (Z ω, X ω, Y ω)) (k.1, x, y)).eq_or_lt with h0 | h0
      · rw [← h0]
        exact mul_nonneg hKXY hp.le
      · have hXY : law μ (fun ω => (Z ω, X ω, Y ω)) (k.1, x, y) ≤
            law μ (fun ω => (X ω, Y ω)) (x, y) :=
          law_le_law hμ.1 fun ω h => congrArg Prod.snd h
        have hXYpos := h0.trans_le hXY
        have hX := law_pos_of_pair_pos_left hμ.1 hXYpos
        have hY := law_pos_of_pair_pos_right hμ.1 hXYpos
        obtain ⟨-, h2, -, -⟩ := ht
        have hj : log (law μ (fun ω => (X ω, Y ω)) (x, y) / (law μ X x * law μ Y y)) ≤
            -log (law μ Z k.1) - c₁ / 2 * L := by
          have := le_max_left (log (law μ (fun ω => (X ω, Y ω)) (x, y) /
            (law μ X x * law μ Y y))) 0
          linarith
        have hb1 := le_mul_exp_of_log_div_le hXYpos (mul_pos hX hY) hj
        have hpk' : law μ Z k.1 = exp (-(-log (law μ Z k.1))) := by rw [neg_neg, exp_log hp]
        have hfl : -log (law μ Z k.1) < l + 1 := by
          have := Nat.lt_floor_add_one (-log (law μ Z k.1))
          rwa [(hJS k.1 k.2).2] at this
        calc law μ (fun ω => (Z ω, X ω, Y ω)) (k.1, x, y)
            ≤ law μ (fun ω => (X ω, Y ω)) (x, y) := hXY
          _ ≤ exp (-log (law μ Z k.1) - c₁ / 2 * L) * (law μ X x * law μ Y y) := hb1
          _ ≤ exp (2 * ((l : ℝ) + 1) - c₁ / 2 * L + -(-log (law μ Z k.1))) *
              (law μ X x * law μ Y y) :=
            mul_le_mul_of_nonneg_right (exp_le_exp.2 (by linarith)) (mul_nonneg hX.le hY.le)
          _ = exp (2 * ((l : ℝ) + 1) - c₁ / 2 * L) * (law μ X x * law μ Y y) *
              law μ Z k.1 := by
            rw [exp_add, ← hpk']
            ring
    · rw [ite_eq_right ht, mul_zero, zero_div]
      exact hKXY
  have h4 : ∀ (k : {z // z ∈ J}) (x : α) (y : β), 0 < q k x y → ∀ k' : {z // z ∈ J},
      (k'.1 ∈ P x ∧ k'.1 ∈ Q y) ↔ k' = k := by
    intro k x y hqk k'
    have h0 : 0 < law μ (fun ω => (Z ω, X ω, Y ω)) (k.1, x, y) := by
      by_contra hc
      have h00 : law μ (fun ω => (Z ω, X ω, Y ω)) (k.1, x, y) = 0 :=
        le_antisymm (not_lt.1 hc) (law_nonneg hμ.1 _ _)
      simp only [q, h00, zero_mul, zero_div, lt_irrefl] at hqk
    obtain ⟨ω, hω, he⟩ := exists_pos_of_law_pos hμ.1 h0
    simp only [Prod.mk.injEq] at he
    obtain ⟨hz, hx, hy⟩ := he
    have hPQω := hPQ ω hω
    rw [hz, hx, hy] at hPQω
    rw [← mem_inter, hPQω, mem_singleton, Subtype.ext_iff]
  have H := hasInducedMatchings_of_sampling (law μ X) (law μ Y) (law_nonneg hμ.1 X)
    (sum_law_univ hμ X) (law_nonneg hμ.1 Y) (sum_law_univ hμ Y)
    (fun x (k : {z // z ∈ J}) => k.1 ∈ P x) (fun y (k : {z // z ∈ J}) => k.1 ∈ Q y)
    (β₀ := β₁ / 2) (C := C) (K := exp (2 * ((l : ℝ) + 1) - c₁ / 2 * L)) (by linarith) hK1
    q hq h1 h2a h2b h3 h4
  rw [Fintype.card_coe] at H
  set K := exp (2 * ((l : ℝ) + 1) - c₁ / 2 * L) with hK
  have hKpos : 0 < K := exp_pos _
  have hKm : K ≤ ⌈K⌉₊ := Nat.le_ceil K
  have hmlt : (⌈K⌉₊ : ℝ) < K + 1 := Nat.ceil_lt_add_one hKpos.le
  have hmpos : (0 : ℝ) < ⌈K⌉₊ := hKpos.trans_le hKm
  have hlogK : log K = 2 * ((l : ℝ) + 1) - c₁ / 2 * L := log_exp _
  have hlogm1 : log K ≤ log (⌈K⌉₊ : ℝ) := log_le_log hKpos hKm
  have hlog2 : log 2 < 1 := by
    have := log_two_lt_d9
    norm_num at this
    linarith
  have hlogm2 : log (⌈K⌉₊ : ℝ) ≤ log 2 + log K := by
    rw [← log_mul two_ne_zero hKpos.ne']
    exact log_le_log hmpos (by linarith)
  refine ⟨⌈K⌉₊, by linarith, by linarith, H.mono ?_ le_rfl⟩
  rw [rpow_def_of_pos hmpos]
  have hA : 0 < c₃ * β₁ / 12 := div_pos (mul_pos hc₃pos hβ₁pos) (by norm_num)
  have hLne : L ≠ 0 := hLpos.ne'
  have hlogL := log_le_mul_add hLpos (show 0 < c₁ / 16 by linarith)
  have hL1' : c₁ / 16 * L₁ = 3 * (1 / 2 + c₁ / 32) + log (16 / c₁) + log (12 / (c₃ * β₁)) := by
    rw [hL₁, ← mul_assoc, show c₁ / 16 * (16 / c₁) = 1 by field_simp, one_mul]
  have hcL : c₁ / 16 * L₁ ≤ c₁ / 16 * L := mul_le_mul_of_nonneg_left hLL₁ (by linarith)
  have hinv : log (12 / (c₃ * β₁)) = -log (c₃ * β₁ / 12) := by
    rw [← log_inv, inv_div]
  have hinv' : log (1 / (c₁ / 16)) = log (16 / c₁) := by rw [one_div_div]
  rw [hinv'] at hlogL
  have hexp : log (⌈K⌉₊ : ℝ) * (1 / 2 + c₁ / 32) ≤ (l : ℝ) + log (c₃ * β₁ / 12) - log L := by
    have h1 : log (⌈K⌉₊ : ℝ) * (1 / 2 + c₁ / 32) ≤
        (1 + 2 * ((l : ℝ) + 1) - c₁ / 2 * L) * (1 / 2 + c₁ / 32) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : (1 + 2 * ((l : ℝ) + 1) - c₁ / 2 * L) * (1 / 2 + c₁ / 32) ≤
        3 * (1 / 2 + c₁ / 32) + l - c₁ / 8 * L := by
      linarith [mul_le_mul_of_nonneg_left hlup hc₁.le,
        mul_nonneg (mul_nonneg hc₁.le hc₁.le) hLpos.le]
    linarith
  have hb3 : β₁ / 2 / (3 * L) ≤ β₁ / 2 / ((⌊2 * L⌋₊ + 1 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ (by linarith) hn]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have := Nat.floor_le (show 0 ≤ 2 * L by linarith)
    push_cast
    linarith
  calc exp (log (⌈K⌉₊ : ℝ) * (1 / 2 + c₁ / 32))
      ≤ exp ((l : ℝ) + log (c₃ * β₁ / 12) - log L) := exp_le_exp.2 hexp
    _ = c₃ / 2 * (β₁ / 2 / (3 * L) * exp l) := by
        rw [exp_sub, exp_add, exp_log hA, exp_log hLpos]
        ring
    _ ≤ c₃ / 2 * J.card := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        exact (mul_le_mul_of_nonneg_right hb3 (exp_pos _).le).trans hJcard

end

end B0154
