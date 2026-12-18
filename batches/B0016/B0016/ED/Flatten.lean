module

public import B0016.Info.Entropy

@[expose] public section

namespace B0016

open B0016.Statements Real

variable {α β : Type} [Fintype α] [Fintype β]

noncomputable def surprisal (p : α → ℝ) (a : α) : ℝ := -logb 2 (p a)

noncomputable def typical (q : β → ℝ) (t Δ : ℝ) : Finset β :=
  Finset.univ.filter fun x => 0 < q x ∧ |surprisal q x - t| ≤ Δ

theorem entropy_eq_sum_surprisal (p : α → ℝ) : entropy p = ∑ a, p a * surprisal p a := by
  unfold entropy surprisal logb
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.negMulLog]
  ring

theorem sum_mul_sq_sub {q : α → ℝ} (hq : ∑ a, q a = 1) (f : α → ℝ) (t : ℝ) :
    ∑ a, q a * (f a - t) ^ 2 =
      ∑ a, q a * (f a - ∑ b, q b * f b) ^ 2 + (∑ b, q b * f b - t) ^ 2 := by
  set m := ∑ b, q b * f b with hm
  have h1 : ∀ a, q a * (f a - t) ^ 2 =
      q a * (f a - m) ^ 2 + 2 * (m - t) * (q a * f a) +
        (-(2 * (m - t) * m) + (m - t) ^ 2) * q a := by
    intro a
    ring
  rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hq, ← hm]
  ring

theorem mul_sq_logb_le {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) : q * logb 2 q ^ 2 ≤ 16 := by
  have hl : (1 : ℝ) / 2 ≤ log 2 := by
    have h := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    have h' : (1 : ℝ) - 2⁻¹ = 1 / 2 := by norm_num
    linarith
  obtain ⟨s, hs⟩ : ∃ s, s = √q := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ Real.sqrt_pos.2 h0
  have hs1 : s ≤ 1 := hs ▸ Real.sqrt_le_one.2 h1
  have hq : q = s * s := by rw [hs, Real.mul_self_sqrt h0.le]
  have hlog : log q = 2 * log s := by
    rw [hs, Real.log_sqrt h0.le]
    ring
  have hab := Real.abs_log_mul_self_lt s hs0 hs1
  have hsq : (log s * s) ^ 2 < 1 := by
    have h := sq_abs (log s * s)
    nlinarith [abs_nonneg (log s * s)]
  have hmain : q * log q ^ 2 ≤ 4 := by
    have h : s * s * (2 * log s) ^ 2 = 4 * (log s * s) ^ 2 := by ring
    rw [hlog, hq, h]
    linarith
  have h4 : 4 ≤ 16 * log 2 ^ 2 := by nlinarith
  have hl2 : 0 < log 2 ^ 2 := by positivity
  unfold logb
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ hl2]
  linarith

theorem mul_sq_surprisal_sub_le {x M : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (hM : 0 < M) :
    x * (-logb 2 x - logb 2 M) ^ 2 ≤ logb 2 M ^ 2 * x + 16 / M := by
  rcases h0.eq_or_lt with hx | hx
  · rw [← hx]
    simp only [zero_mul, mul_zero, zero_add]
    positivity
  · have hq : 0 < x * M := mul_pos hx hM
    have he : -logb 2 x - logb 2 M = -logb 2 (x * M) := by
      rw [logb_mul hx.ne' hM.ne']
      ring
    rw [he, neg_sq]
    rcases le_or_gt (x * M) 1 with hle | hgt
    · have h := mul_sq_logb_le hq hle
      calc x * logb 2 (x * M) ^ 2 = x * M * logb 2 (x * M) ^ 2 / M := by
            rw [eq_div_iff hM.ne']
            ring
        _ ≤ 16 / M := by gcongr
        _ ≤ logb 2 M ^ 2 * x + 16 / M := by
            have : 0 ≤ logb 2 M ^ 2 * x := by positivity
            linarith
    · have hxM : x * M ≤ M := by nlinarith
      have ha : 0 ≤ logb 2 (x * M) := Real.logb_nonneg one_lt_two hgt.le
      have hb : logb 2 (x * M) ≤ logb 2 M := Real.logb_le_logb_of_le one_lt_two hq hxM
      have h2 : logb 2 (x * M) ^ 2 ≤ logb 2 M ^ 2 := pow_le_pow_left₀ ha hb 2
      have h3 : 0 ≤ 16 / M := by positivity
      nlinarith

theorem var_surprisal_le {p : α → ℝ} (hp : IsDistr p) {M : ℕ} (hM : Fintype.card α ≤ M) :
    ∑ a, p a * (surprisal p a - entropy p) ^ 2 ≤ logb 2 M ^ 2 + 16 := by
  have hc : 0 < Fintype.card α := by
    have := hp.nonempty
    exact Fintype.card_pos
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hc.trans_le hM
  have key := sum_mul_sq_sub hp.2 (surprisal p) (logb 2 M)
  rw [← entropy_eq_sum_surprisal] at key
  calc ∑ a, p a * (surprisal p a - entropy p) ^ 2
      ≤ ∑ a, p a * (surprisal p a - logb 2 M) ^ 2 := by
        rw [key]
        exact le_add_of_nonneg_right (sq_nonneg _)
    _ ≤ ∑ a, (logb 2 M ^ 2 * p a + 16 / M) :=
        Finset.sum_le_sum fun a _ => mul_sq_surprisal_sub_le (hp.1 a) (hp.le_one a) hM0
    _ = logb 2 M ^ 2 + Fintype.card α * (16 / M) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hp.2, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_one]
    _ ≤ logb 2 M ^ 2 + 16 := by
        have h1 : (Fintype.card α : ℝ) ≤ M := by exact_mod_cast hM
        have h2 : (Fintype.card α : ℝ) * (16 / M) ≤ 16 := by
          rw [mul_div_assoc', div_le_iff₀ hM0]
          nlinarith
        linarith

theorem sum_filter_lt_abs_le {q : β → ℝ} (hq : ∀ x, 0 ≤ q x) (f : β → ℝ) (t : ℝ) {Δ : ℝ}
    (hΔ : 0 < Δ) :
    ∑ x ∈ Finset.univ.filter (fun x => Δ < |f x - t|), q x ≤
      (∑ x, q x * (f x - t) ^ 2) / Δ ^ 2 := by
  rw [le_div_iff₀ (by positivity), Finset.sum_mul]
  calc ∑ x ∈ Finset.univ.filter (fun x => Δ < |f x - t|), q x * Δ ^ 2
      ≤ ∑ x ∈ Finset.univ.filter (fun x => Δ < |f x - t|), q x * (f x - t) ^ 2 := by
        refine Finset.sum_le_sum fun x hx => ?_
        rw [Finset.mem_filter] at hx
        have h : Δ ^ 2 ≤ (f x - t) ^ 2 := by
          rw [← sq_abs (f x - t)]
          exact pow_le_pow_left₀ hΔ.le hx.2.le 2
        exact mul_le_mul_of_nonneg_left h (hq x)
    _ ≤ ∑ x, q x * (f x - t) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun x _ _ => mul_nonneg (hq x) (sq_nonneg _)

theorem sum_piDistr_mul_sum {p : α → ℝ} (hp : IsDistr p) (g : α → ℝ) (k : ℕ) :
    ∑ x, piDistr (fun _ : Fin k => p) x * ∑ i, g (x i) = k * ∑ a, p a * g a := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hP1 : ∑ x, piDistr (fun _ : Fin k => p) x = 1 := (IsDistr.piDistr fun _ => hp).2
    calc ∑ x, piDistr (fun _ : Fin (k + 1) => p) x * ∑ i, g (x i)
        = ∑ y : α × (Fin k → α), piDistr (fun _ : Fin (k + 1) => p) (Fin.cons y.1 y.2) *
            ∑ i, g ((Fin.cons y.1 y.2 : Fin (k + 1) → α) i) :=
          ((Fin.consEquiv fun _ : Fin (k + 1) => α).sum_comp _).symm
      _ = ∑ a, ∑ x : Fin k → α, (p a * g a * piDistr (fun _ : Fin k => p) x +
            p a * (piDistr (fun _ : Fin k => p) x * ∑ i, g (x i))) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
          rw [piDistr_cons, Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          ring
      _ = ∑ a, (p a * g a * 1 + p a * (k * ∑ b, p b * g b)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hP1, ih]
      _ = ((k + 1 : ℕ) : ℝ) * ∑ a, p a * g a := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hp.2]
          push_cast
          ring

theorem sum_piDistr_sq_sum {p : α → ℝ} (hp : IsDistr p) (g : α → ℝ) (hg : ∑ a, p a * g a = 0)
    (k : ℕ) :
    ∑ x, piDistr (fun _ : Fin k => p) x * (∑ i, g (x i)) ^ 2 = k * ∑ a, p a * g a ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hP1 : ∑ x, piDistr (fun _ : Fin k => p) x = 1 := (IsDistr.piDistr fun _ => hp).2
    have hT : ∑ x, piDistr (fun _ : Fin k => p) x * ∑ i, g (x i) = 0 := by
      rw [sum_piDistr_mul_sum hp g k, hg, mul_zero]
    calc ∑ x, piDistr (fun _ : Fin (k + 1) => p) x * (∑ i, g (x i)) ^ 2
        = ∑ y : α × (Fin k → α), piDistr (fun _ : Fin (k + 1) => p) (Fin.cons y.1 y.2) *
            (∑ i, g ((Fin.cons y.1 y.2 : Fin (k + 1) → α) i)) ^ 2 :=
          ((Fin.consEquiv fun _ : Fin (k + 1) => α).sum_comp _).symm
      _ = ∑ a, ∑ x : Fin k → α, (p a * g a ^ 2 * piDistr (fun _ : Fin k => p) x +
            2 * (p a * g a) * (piDistr (fun _ : Fin k => p) x * ∑ i, g (x i)) +
            p a * (piDistr (fun _ : Fin k => p) x * (∑ i, g (x i)) ^ 2)) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
          rw [piDistr_cons, Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          ring
      _ = ∑ a, (p a * g a ^ 2 * 1 + 2 * (p a * g a) * 0 + p a * (k * ∑ b, p b * g b ^ 2)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.mul_sum, hP1, hT, ih]
      _ = ((k + 1 : ℕ) : ℝ) * ∑ a, p a * g a ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
            ← Finset.sum_mul, hp.2]
          push_cast
          ring

omit [Fintype α] in
theorem surprisal_piDistr {k : ℕ} {p : α → ℝ} {x : Fin k → α}
    (hx : 0 < piDistr (fun _ : Fin k => p) x) :
    surprisal (piDistr fun _ : Fin k => p) x = ∑ i, surprisal p (x i) := by
  have hne : ∀ i ∈ Finset.univ, p (x i) ≠ 0 := Finset.prod_ne_zero_iff.1 hx.ne'
  unfold surprisal
  rw [show piDistr (fun _ : Fin k => p) x = ∏ i, p (x i) from rfl, logb_prod _ _ hne,
    Finset.sum_neg_distrib]

theorem sum_piDistr_sq_surprisal {p : α → ℝ} (hp : IsDistr p) (k : ℕ) :
    ∑ x, piDistr (fun _ : Fin k => p) x *
        (surprisal (piDistr fun _ : Fin k => p) x - k * entropy p) ^ 2 =
      k * ∑ a, p a * (surprisal p a - entropy p) ^ 2 := by
  have h1 : ∀ x, piDistr (fun _ : Fin k => p) x *
      (surprisal (piDistr fun _ : Fin k => p) x - k * entropy p) ^ 2 =
        piDistr (fun _ : Fin k => p) x * (∑ i, (surprisal p (x i) - entropy p)) ^ 2 := by
    intro x
    rcases ((IsDistr.piDistr fun _ => hp).1 x).eq_or_lt with h | h
    · rw [← h]
      simp
    · rw [surprisal_piDistr h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
  have hg : ∑ a, p a * (surprisal p a - entropy p) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2,
      ← entropy_eq_sum_surprisal, one_mul, sub_self]
  rw [Finset.sum_congr rfl fun x _ => h1 x]
  exact sum_piDistr_sq_sum hp (fun a => surprisal p a - entropy p) hg k

theorem mass_far_iid_le {p : α → ℝ} (hp : IsDistr p) {M : ℕ} (hM : Fintype.card α ≤ M) (k : ℕ)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    ∑ x ∈ Finset.univ.filter
        (fun x => Δ < |surprisal (piDistr fun _ : Fin k => p) x - k * entropy p|),
      piDistr (fun _ : Fin k => p) x ≤ k * (logb 2 M ^ 2 + 16) / Δ ^ 2 := by
  refine (sum_filter_lt_abs_le (IsDistr.piDistr fun _ => hp).1 _ _ hΔ).trans ?_
  rw [sum_piDistr_sq_surprisal hp]
  gcongr
  exact var_surprisal_le hp hM

theorem one_sub_le_sum_typical {q : β → ℝ} (hq : IsDistr q) (t Δ : ℝ) :
    1 - ∑ x ∈ Finset.univ.filter (fun x => Δ < |surprisal q x - t|), q x ≤
      ∑ x ∈ typical q t Δ, q x := by
  rw [sub_le_iff_le_add, ← hq.2, typical, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have h0 := hq.1 x
  by_cases h1 : 0 < q x ∧ |surprisal q x - t| ≤ Δ
  · rw [ite_eq_left h1]
    have : 0 ≤ (if Δ < |surprisal q x - t| then q x else 0) := by
      split_ifs
      · exact h0
      · exact le_rfl
    linarith
  · rw [ite_eq_right h1]
    by_cases h2 : Δ < |surprisal q x - t|
    · rw [ite_eq_left h2]
      linarith
    · rw [ite_eq_right h2]
      rcases h0.eq_or_lt with h | h
      · linarith
      · exact absurd ⟨h, not_lt.1 h2⟩ h1

theorem sum_typical_iid_ge {p : α → ℝ} (hp : IsDistr p) {M : ℕ} (hM : Fintype.card α ≤ M)
    (k : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) :
    1 - k * (logb 2 M ^ 2 + 16) / Δ ^ 2 ≤
      ∑ x ∈ typical (piDistr fun _ : Fin k => p) (k * entropy p) Δ,
        piDistr (fun _ : Fin k => p) x := by
  have h1 := one_sub_le_sum_typical (IsDistr.piDistr fun _ : Fin k => hp) (k * entropy p) Δ
  have h2 := mass_far_iid_le hp hM k hΔ
  linarith

theorem bounds_of_mem_typical {q : β → ℝ} {t Δ : ℝ} {x : β} (hx : x ∈ typical q t Δ) :
    (2 : ℝ) ^ (-(t + Δ)) ≤ q x ∧ q x ≤ (2 : ℝ) ^ (-(t - Δ)) := by
  rw [typical, Finset.mem_filter] at hx
  obtain ⟨_, h0, h1⟩ := hx
  have he : (2 : ℝ) ^ logb 2 (q x) = q x := Real.rpow_logb (by norm_num) (by norm_num) h0
  rw [abs_le] at h1
  unfold surprisal at h1
  obtain ⟨h2, h3⟩ := h1
  constructor
  · calc (2 : ℝ) ^ (-(t + Δ)) ≤ 2 ^ logb 2 (q x) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = q x := he
  · calc q x = 2 ^ logb 2 (q x) := he.symm
      _ ≤ 2 ^ (-(t - Δ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

theorem card_typical_le {q : β → ℝ} (hq : IsDistr q) (t Δ : ℝ) :
    ((typical q t Δ).card : ℝ) ≤ (2 : ℝ) ^ (t + Δ) := by
  have hpos : (0 : ℝ) < 2 ^ (t + Δ) := by positivity
  have h : ((typical q t Δ).card : ℝ) * (2 : ℝ) ^ (-(t + Δ)) ≤ 1 := by
    calc ((typical q t Δ).card : ℝ) * (2 : ℝ) ^ (-(t + Δ))
        = ∑ x ∈ typical q t Δ, (2 : ℝ) ^ (-(t + Δ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ typical q t Δ, q x :=
          Finset.sum_le_sum fun x hx => (bounds_of_mem_typical hx).1
      _ ≤ ∑ x, q x :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => hq.1 x
      _ = 1 := hq.2
  rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv, div_le_iff₀ hpos, one_mul] at h
  exact h

theorem logb_two_pow_cast (n : ℕ) : logb 2 ((2 ^ n : ℕ) : ℝ) = n := by
  push_cast
  rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]

theorem card_bits_le (n : ℕ) : Fintype.card (Fin n → Bool) ≤ 2 ^ n := by
  simp

theorem sum_typical_iid_bits_ge {n : ℕ} {p : (Fin n → Bool) → ℝ} (hp : IsDistr p) (k : ℕ)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    1 - k * ((n : ℝ) ^ 2 + 16) / Δ ^ 2 ≤
      ∑ x ∈ typical (piDistr fun _ : Fin k => p) (k * entropy p) Δ,
        piDistr (fun _ : Fin k => p) x := by
  have h := sum_typical_iid_ge hp (card_bits_le n) k hΔ
  rwa [logb_two_pow_cast] at h

end B0016
