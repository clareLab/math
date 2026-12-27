module

public import B0154.Parity.Typical
public import B0154.Parity.Entropies
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace B0154

open Finset Real Classical

noncomputable section

theorem log_le_half_mul_log_two {x : ℝ} (hx : 4 ≤ x) : log x ≤ x * log 2 / 2 := by
  have h2 : 1 / 2 < log 2 := by
    have := log_two_gt_d9
    norm_num at this ⊢
    linarith
  have h4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    push_cast
    ring
  have h1 := log_le_sub_one_of_pos (show 0 < x / 4 by linarith)
  rw [log_div (by linarith) (by norm_num), h4] at h1
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x - 4) (by linarith : (0 : ℝ) ≤ log 2 / 2 - 1 / 4)]

theorem exp_div_le_exp_div {x y : ℝ} (hy : 1 ≤ y) (hxy : y ≤ x) :
    exp y * x / y ≤ exp x := by
  have h1 := add_one_le_exp (x - y)
  rw [exp_sub] at h1
  have hy0 : 0 < y := by linarith
  rw [div_le_iff₀ hy0]
  have h2 : x ≤ y * (x - y + 1) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ y - 1) (by linarith : (0 : ℝ) ≤ x - y)]
  calc exp y * x ≤ exp y * (y * (x - y + 1)) := mul_le_mul_of_nonneg_left h2 (exp_pos y).le
    _ = exp y * (x - y + 1) * y := by ring
    _ ≤ exp x / exp y * exp y * y := by
        refine mul_le_mul_of_nonneg_right ?_ hy0.le
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right h1 (exp_pos y).le
    _ = exp x * y := by rw [div_mul_cancel₀ _ (exp_pos y).ne']

variable {Ω α β : Type} [Fintype Ω] {d : ℕ}

theorem entropy_le_log_dim {μ : Ω → ℝ} (hμ : IsLaw μ) (Z : Ω → Fin d) :
    entropy μ Z ≤ log d := by
  refine (entropy_le_log_card hμ Z).trans ?_
  have hne : (supportImage μ Z).Nonempty := by
    obtain ⟨ω, hω⟩ : ∃ ω, 0 < μ ω := by
      by_contra hc
      push Not at hc
      have : ∑ ω, μ ω ≤ 0 := sum_nonpos fun ω _ => hc ω
      linarith [hμ.2]
    exact ⟨Z ω, mem_supportImage.2 ⟨ω, hω, rfl⟩⟩
  refine log_le_log (by exact_mod_cast hne.card_pos) ?_
  have := card_le_univ (supportImage μ Z)
  rw [Fintype.card_fin] at this
  exact_mod_cast this

theorem parity_mutualInfo_sum_ge {μ : Ω → ℝ} (hμ : IsLaw μ) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → Fin d) (P : α → Finset (Fin d)) (Q : β → Finset (Fin d))
    (hPQ : ∀ ω, 0 < μ ω → P (X ω) ∩ Q (Y ω) = {Z ω}) (z₀ : Fin d)
    (hz₀ : ∀ z, law μ Z z ≤ law μ Z z₀) :
    1 - law μ Z z₀ ≤ mutualInfo μ X Z + mutualInfo μ Y Z ∧
      (1 - law μ Z z₀) * -log (1 - law μ Z z₀) ≤ mutualInfo μ X Z + mutualInfo μ Y Z := by
  set p := 1 - law μ Z z₀ with hp
  have hP : ∀ ω, 0 < μ ω → Z ω ∈ P (X ω) := fun ω hω => (mem_of_inter_eq (hPQ ω hω)).1
  have hQ : ∀ ω, 0 < μ ω → Z ω ∈ Q (Y ω) := fun ω hω => (mem_of_inter_eq (hPQ ω hω)).2
  have h1 := sum_neg_log_le_mutualInfo hμ X Z P hP
  have h2 := sum_neg_log_le_mutualInfo hμ Y Z Q hQ
  set sP : Ω → ℝ := fun ω => ∑ t ∈ P (X ω), law μ Z t with hsP
  set sQ : Ω → ℝ := fun ω => ∑ t ∈ Q (Y ω), law μ Z t with hsQ
  have hsum1 : ∀ s : Finset (Fin d), ∑ t ∈ s, law μ Z t ≤ 1 := fun s =>
    (sum_le_sum_of_subset_of_nonneg (subset_univ s) fun t _ _ => law_nonneg hμ.1 Z t).trans
      (le_of_eq (sum_law_univ hμ Z))
  have hsP0 : ∀ ω, 0 < μ ω → 0 < sP ω := fun ω hω => (law_pos hμ.1 Z hω).trans_le
    (single_le_sum (fun t _ => law_nonneg hμ.1 Z t) (hP ω hω))
  have hsQ0 : ∀ ω, 0 < μ ω → 0 < sQ ω := fun ω hω => (law_pos hμ.1 Z hω).trans_le
    (single_le_sum (fun t _ => law_nonneg hμ.1 Z t) (hQ ω hω))
  have hsP1 : ∀ ω, sP ω ≤ 1 := fun ω => hsum1 _
  have hsQ1 : ∀ ω, sQ ω ≤ 1 := fun ω => hsum1 _
  have hlog0P : ∀ ω, 0 < μ ω → 0 ≤ -log (sP ω) := fun ω hω =>
    neg_nonneg.2 (log_nonpos (hsP0 ω hω).le (hsP1 ω))
  have hlog0Q : ∀ ω, 0 < μ ω → 0 ≤ -log (sQ ω) := fun ω hω =>
    neg_nonneg.2 (log_nonpos (hsQ0 ω hω).le (hsQ1 ω))
  have hsumlog : ∑ ω, μ ω * (-log (sP ω) + -log (sQ ω)) ≤
      mutualInfo μ X Z + mutualInfo μ Y Z := by
    rw [show ∑ ω, μ ω * (-log (sP ω) + -log (sQ ω)) =
      ∑ ω, μ ω * -log (sP ω) + ∑ ω, μ ω * -log (sQ ω) by
        rw [← sum_add_distrib]; exact sum_congr rfl fun ω _ => by ring]
    exact add_le_add h1 h2
  have hlaw0 : ∑ ω, μ ω * (if Z ω = z₀ then 1 else 0) = law μ Z z₀ := by
    rw [law_eq_sum_ite]
    exact sum_congr rfl fun ω _ => by congr
  constructor
  · have hsq : ∑ ω, μ ω * law μ Z (Z ω) ≤ 1 - p := by
      refine (sum_mul_comp_univ μ Z (fun z => law μ Z z)).trans_le ?_
      calc ∑ z, law μ Z z * law μ Z z ≤ ∑ z, law μ Z z * law μ Z z₀ :=
            sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hz₀ z) (law_nonneg hμ.1 Z z)
        _ = 1 - p := by rw [← sum_mul, sum_law_univ hμ Z, one_mul, hp]; ring
    have pt : ∀ ω, 0 < μ ω → 2 - sP ω - sQ ω ≤ -log (sP ω) + -log (sQ ω) := by
      intro ω hω
      have a1 := log_le_sub_one_of_pos (hsP0 ω hω)
      have a2 := log_le_sub_one_of_pos (hsQ0 ω hω)
      linarith
    have pt2 : ∀ ω, 0 < μ ω → sP ω + sQ ω ≤ 1 + law μ Z (Z ω) := by
      intro ω hω
      have e : ∑ t ∈ P (X ω) ∪ Q (Y ω), law μ Z t + ∑ t ∈ P (X ω) ∩ Q (Y ω), law μ Z t =
          sP ω + sQ ω := sum_union_inter
      rw [hPQ ω hω, sum_singleton] at e
      have := hsum1 (P (X ω) ∪ Q (Y ω))
      linarith
    have hE1 : ∑ ω, μ ω * (2 - sP ω - sQ ω) ≤ mutualInfo μ X Z + mutualInfo μ Y Z := by
      refine le_trans (sum_le_sum fun ω _ => ?_) hsumlog
      rcases (hμ.1 ω).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (pt ω h0) h0.le
    have hE2 : 2 - 1 - (1 - p) ≤ ∑ ω, μ ω * (2 - sP ω - sQ ω) := by
      have := sum_mul_le_add_mul hμ (F := fun ω => sP ω + sQ ω) (G := fun ω => law μ Z (Z ω))
        (a := 1) (b := 1) fun ω hω => by simpa using pt2 ω hω
      have e : ∑ ω, μ ω * (2 - sP ω - sQ ω) =
          2 * ∑ ω, μ ω - ∑ ω, μ ω * (sP ω + sQ ω) := by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun ω _ => by ring
      rw [e, hμ.2]
      linarith
    linarith
  · have pt : ∀ ω, 0 < μ ω → -log p * (1 - if Z ω = z₀ then 1 else 0) ≤
        -log (sP ω) + -log (sQ ω) := by
      intro ω hω
      by_cases hz : Z ω = z₀
      · rw [ite_eq_left hz, sub_self, mul_zero]
        linarith [hlog0P ω hω, hlog0Q ω hω]
      · rw [ite_eq_right hz, sub_zero, mul_one]
        have hz₀n : z₀ ∉ P (X ω) ∩ Q (Y ω) := by
          rw [hPQ ω hω, mem_singleton]
          exact fun h => hz h.symm
        have hrest : ∀ s : Finset (Fin d), z₀ ∉ s → ∑ t ∈ s, law μ Z t ≤ p := by
          intro s hs
          have h3 := sum_le_sum_of_subset_of_nonneg (subset_univ (insert z₀ s))
            fun t _ _ => law_nonneg hμ.1 Z t
          rw [sum_insert hs, sum_law_univ hμ Z] at h3
          rw [hp]
          linarith
        rcases not_and_or.1 (fun h => hz₀n (mem_inter.2 h)) with h | h
        · have := neg_le_neg (log_le_log (hsP0 ω hω) (hrest _ h))
          linarith [hlog0Q ω hω]
        · have := neg_le_neg (log_le_log (hsQ0 ω hω) (hrest _ h))
          linarith [hlog0P ω hω]
    have := sum_mul_le_add_mul hμ
      (F := fun ω => -log p * (1 - if Z ω = z₀ then 1 else 0))
      (G := fun ω => -log (sP ω) + -log (sQ ω)) (a := 0) (b := 1) fun ω hω => by
        simpa using pt ω hω
    have e : ∑ ω, μ ω * (-log p * (1 - if Z ω = z₀ then 1 else 0)) = -log p * p := by
      rw [show ∑ ω, μ ω * (-log p * (1 - if Z ω = z₀ then 1 else 0)) =
        -log p * (∑ ω, μ ω - ∑ ω, μ ω * (if Z ω = z₀ then 1 else 0)) by
          rw [← sum_sub_distrib, mul_sum]; exact sum_congr rfl fun ω _ => by ring,
        hμ.2, hlaw0, hp]
    rw [e] at this
    linarith

set_option maxHeartbeats 1000000 in
theorem parity_parameters (c : ℝ) (hc : 0 < c) : ∃ L₁ : ℝ, 0 < L₁ ∧
    ∀ (Ω α β : Type) [Fintype Ω] (d : ℕ) (μ : Ω → ℝ) (X : Ω → α) (Y : Ω → β)
      (Z : Ω → Fin d) (P : α → Finset (Fin d)) (Q : β → Finset (Fin d)) (ε τ : ℝ), IsLaw μ →
      (∀ ω, 0 < μ ω → P (X ω) ∩ Q (Y ω) = {Z ω}) → 0 < ε → L₁ ≤ log (1 / ε) → 0 ≤ τ →
      0 < d * log 2 - entropy μ Z + τ →
      mutualInfo μ X Z ≤ ε * (d * log 2 - entropy μ Z + τ) →
      mutualInfo μ Y Z ≤ ε * (d * log 2 - entropy μ Z + τ) →
      c * ε * log (1 / ε) * (d * log 2 - entropy μ Z + τ) ≤
        entropy μ Z - mutualInfo μ X Z - mutualInfo μ Y Z - mutualInfo μ X Y →
      mutualInfo μ X Z ≤ 2 / c ∧ mutualInfo μ Y Z ≤ 2 / c ∧
        c * (exp (-8 / c) / 2) * log (1 / ε) ≤ log d ∧
        log d ≤ log (1 / ε) + log (4 / (c * log 2)) ∧
        c * (exp (-8 / c) / 2) / 2 * log d ≤ entropy μ Z - mutualInfo μ X Y := by
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hK : 0 < 4 / (c * log 2) := div_pos (by norm_num) (mul_pos hc hl2)
  set k := log (4 / (c * log 2)) with hk
  refine ⟨max (max 1 (|k| + 2)) (8 / c),
    lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro Ω α β _ d μ X Y Z P Q ε τ hμ hPQ hε hL hτ hM hXZ hYZ hΔ
  set L := log (1 / ε) with hLdef
  have hL1 : 1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hLk : |k| + 2 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hLc : 8 / c ≤ L := le_trans (le_max_right _ _) hL
  have hLpos : 0 < L := by linarith
  have hk1 : -|k| ≤ k := neg_abs_le k
  have hk2 : k ≤ |k| := le_abs_self k
  set Mst := (d : ℝ) * log 2 - entropy μ Z + τ with hMst
  set E := ε * Mst with hE
  have hEpos : 0 < E := mul_pos hε hM
  have hIXZ := mutualInfo_nonneg hμ X Z
  have hIYZ := mutualInfo_nonneg hμ Y Z
  have hIXY := mutualInfo_nonneg hμ X Y
  have hHd := entropy_le_log_dim hμ Z
  have hcLE : c * L * E ≤ entropy μ Z - mutualInfo μ X Z - mutualInfo μ Y Z -
      mutualInfo μ X Y := by
    have : c * L * E = c * ε * L * Mst := by rw [hE]; ring
    rw [this]
    exact hΔ
  have hcLEpos : 0 < c * L * E := mul_pos (mul_pos hc hLpos) hEpos
  have hdpos : 0 < d := by
    obtain ⟨ω, -⟩ : ∃ ω, 0 < μ ω := by
      by_contra hc'
      push Not at hc'
      have := sum_nonpos fun ω (_ : ω ∈ univ) => hc' ω
      linarith [hμ.2]
    exact (Z ω).pos
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hdpos
  have hexpL : exp L = 1 / ε := exp_log (one_div_pos.2 hε)
  have hlogd : log d ≤ L + k := by
    by_cases hd4 : (d : ℝ) < 4
    · have : log (d : ℝ) < log 4 := log_lt_log (by linarith) hd4
      have h4 : log (4 : ℝ) < 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
        have := log_two_lt_d9
        norm_num at this ⊢
        linarith
      linarith
    · push Not at hd4
      have hMlow : (d : ℝ) * log 2 / 2 ≤ Mst := by
        have := log_le_half_mul_log_two hd4
        rw [hMst]
        linarith
      have hdle : c * L * ε * ((d : ℝ) * log 2 / 2) ≤ log d := by
        have := mul_le_mul_of_nonneg_left hMlow
          (mul_pos (mul_pos hc hLpos) hε).le
        have h' : c * L * ε * Mst = c * L * E := by rw [hE]; ring
        linarith
      by_contra hx
      push Not at hx
      set x := log (d : ℝ) with hxdef
      have hy1 : 1 ≤ L + k := by linarith
      have hxpos : 0 < x := by linarith
      have h1 := exp_div_le_exp_div hy1 hx.le
      have hdx : (d : ℝ) = exp x := (exp_log (by linarith)).symm
      have hexpy : exp (L + k) = 1 / ε * (4 / (c * log 2)) := by
        rw [exp_add, hexpL, hk, exp_log hK]
      have h2 : exp x ≤ exp (L + k) * x / (2 * L) := by
        have hden : 0 < c * L * ε * log 2 := mul_pos (mul_pos (mul_pos hc hLpos) hε) hl2
        rw [hexpy, ← hdx]
        have e : 1 / ε * (4 / (c * log 2)) * x / (2 * L) = 2 * x / (c * L * ε * log 2) := by
          field_simp
          ring
        rw [e, le_div_iff₀ hden]
        linarith
      have h3 : exp (L + k) * x / (L + k) ≤ exp (L + k) * x / (2 * L) := h1.trans h2
      rw [div_le_div_iff_of_pos_left (mul_pos (exp_pos _) hxpos) (by linarith)
        (by linarith)] at h3
      linarith
  have hlogd2 : log d ≤ 2 * L := by linarith
  have hEup : E ≤ 2 / c := by
    rw [le_div_iff₀ hc]
    have : c * L * E ≤ 2 * L := by linarith
    nlinarith
  have hXZ2 : mutualInfo μ X Z ≤ 2 / c := hXZ.trans hEup
  have hYZ2 : mutualInfo μ Y Z ≤ 2 / c := hYZ.trans hEup
  obtain ⟨z₀, hz₀, -⟩ := exists_max_law hμ hdpos Z
  obtain ⟨ha, hb⟩ := parity_mutualInfo_sum_ge hμ X Y Z P Q hPQ z₀ hz₀
  have hHatom := entropy_le_of_atom hμ Z z₀
  have hlawz₀ : 0 < law μ Z z₀ := by
    by_contra hc'
    push Not at hc'
    have hall : ∀ z, law μ Z z = 0 := fun z =>
      le_antisymm ((hz₀ z).trans hc') (law_nonneg hμ.1 Z z)
    have h1 := sum_law_univ hμ Z
    simp only [hall, sum_const_zero] at h1
    exact zero_ne_one h1
  set p := 1 - law μ Z z₀ with hp
  have hp0 : 0 ≤ p := by rw [hp]; linarith [law_le_one hμ Z z₀]
  have hp1 : p < 1 := by rw [hp]; linarith
  have hppos : 0 < p := by
    rcases hp0.eq_or_lt with h | h
    · rw [← h] at hHatom
      simp only [zero_mul, add_zero] at hHatom
      linarith
    · exact h
  set ℓ := -log p with hℓ
  have hℓpos : 0 < ℓ := by rw [hℓ]; exact neg_pos.2 (log_neg hppos hp1)
  have hsumI : mutualInfo μ X Z + mutualInfo μ Y Z ≤ 2 * E := by linarith
  have h1 : (c * L - 4) * E ≤ p * log d := by linarith
  have h2 : p * ℓ ≤ 2 * E := by linarith
  have hcL8 : 8 ≤ c * L := by
    rw [div_le_iff₀ hc] at hLc
    linarith
  have hcL4 : 0 ≤ c * L - 4 := by linarith
  have h3 : p * ((c * L - 4) * ℓ) ≤ p * (2 * log d) := by
    have := mul_le_mul_of_nonneg_left h2 hcL4
    linarith
  have h4 : (c * L - 4) * ℓ ≤ 2 * log d := le_of_mul_le_mul_left h3 hppos
  have hℓ8 : ℓ ≤ 8 / c := by
    rw [le_div_iff₀ hc]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ c * L - 8) hℓpos.le]
  have hpE : exp (-8 / c) ≤ p := by
    have : p = exp (-ℓ) := by rw [hℓ, neg_neg, exp_log hppos]
    rw [this]
    exact exp_le_exp.2 (by rw [neg_div]; linarith)
  have hE0 : exp (-8 / c) / 2 ≤ E := by linarith
  have hlow : c * (exp (-8 / c) / 2) * L ≤ c * L * E := by
    have := mul_le_mul_of_nonneg_left hE0 (mul_pos hc hLpos).le
    linarith
  refine ⟨hXZ2, hYZ2, by linarith, hlogd, ?_⟩
  have hE0pos : 0 < c * (exp (-8 / c) / 2) := mul_pos hc (half_pos (exp_pos _))
  nlinarith [mul_le_mul_of_nonneg_left hlogd2 hE0pos.le]

end

end B0154
