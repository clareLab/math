module

public import B0199.Moment.Arith.CharacterFibres
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField Filter
open scoped Classical

theorem pow_succ_add_le {s w : ℝ} (hs : 0 ≤ s) (hw : 0 ≤ w) :
    ∀ j : ℕ, s ^ (j + 1) + (j + 1) * w * s ^ j ≤ (s + w) ^ (j + 1) := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : 0 ≤ s ^ j := pow_nonneg hs j
    have h2 : 0 ≤ (s + w) := add_nonneg hs hw
    calc s ^ (j + 1 + 1) + ((j + 1 : ℕ) + 1 : ℝ) * w * s ^ (j + 1)
        ≤ (s + w) * (s ^ (j + 1) + (j + 1) * w * s ^ j) := by
          push_cast
          rw [pow_succ s (j + 1), pow_succ s j]
          nlinarith [mul_nonneg (mul_nonneg hw hw) h1, mul_nonneg hw h1]
      _ ≤ (s + w) * (s + w) ^ (j + 1) := mul_le_mul_of_nonneg_left ih h2
      _ = (s + w) ^ (j + 1 + 1) := by rw [pow_succ (s + w) (j + 1), mul_comm]

theorem esymm_le {α : Type*} (P : Finset α) (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) :
    ∀ k : ℕ, (k.factorial : ℝ) * ∑ c ∈ P.powersetCard k, ∏ q ∈ c, w q ≤
      (∑ q ∈ P, w q) ^ k := by
  induction P using Finset.induction_on with
  | empty =>
    intro k
    cases k with
    | zero => simp
    | succ k =>
      rw [Finset.powersetCard_eq_empty.mpr (by simp)]
      simp
  | insert a P ha ih =>
    intro k
    cases k with
    | zero => simp
    | succ j =>
      have hdisj : Disjoint (P.powersetCard (j + 1)) ((P.powersetCard j).image (insert a)) := by
        rw [Finset.disjoint_left]
        intro c hc hc'
        obtain ⟨d, -, rfl⟩ := Finset.mem_image.mp hc'
        exact ha ((Finset.mem_powersetCard.mp hc).1 (Finset.mem_insert_self a d))
      have hinj : Set.InjOn (insert a) (P.powersetCard j : Set (Finset α)) := by
        intro c hc d hd he
        have hac : a ∉ c := fun h => ha ((Finset.mem_powersetCard.mp hc).1 h)
        have had : a ∉ d := fun h => ha ((Finset.mem_powersetCard.mp hd).1 h)
        rw [← Finset.erase_insert hac, ← Finset.erase_insert had, he]
      rw [Finset.powersetCard_succ_insert ha, Finset.sum_union hdisj, Finset.sum_image hinj,
        Finset.sum_insert ha]
      have hprod : ∀ c ∈ P.powersetCard j, ∏ q ∈ insert a c, w q = w a * ∏ q ∈ c, w q := by
        intro c hc
        exact Finset.prod_insert fun h => ha ((Finset.mem_powersetCard.mp hc).1 h)
      rw [Finset.sum_congr rfl hprod, ← Finset.mul_sum]
      set s := ∑ q ∈ P, w q with hs
      have hs0 : 0 ≤ s := Finset.sum_nonneg fun q _ => hw q
      have h1 := ih (j + 1)
      have h2 := ih j
      have h3 := pow_succ_add_le hs0 (hw a) j
      rw [Nat.factorial_succ]
      push_cast
      have h4 : ((j : ℝ) + 1) * j.factorial * (w a * ∑ c ∈ P.powersetCard j, ∏ q ∈ c, w q) ≤
          (j + 1) * w a * s ^ j := by
        rw [show ((j : ℝ) + 1) * j.factorial * (w a * ∑ c ∈ P.powersetCard j, ∏ q ∈ c, w q) =
          ((j : ℝ) + 1) * w a * (j.factorial * ∑ c ∈ P.powersetCard j, ∏ q ∈ c, w q) by ring]
        exact mul_le_mul_of_nonneg_left h2 (mul_nonneg (by positivity) (hw a))
      calc ((j : ℝ) + 1) * j.factorial *
            (∑ c ∈ P.powersetCard (j + 1), ∏ q ∈ c, w q +
              w a * ∑ c ∈ P.powersetCard j, ∏ q ∈ c, w q)
          = ((j + 1).factorial : ℝ) * ∑ c ∈ P.powersetCard (j + 1), ∏ q ∈ c, w q +
              ((j : ℝ) + 1) * j.factorial *
                (w a * ∑ c ∈ P.powersetCard j, ∏ q ∈ c, w q) := by
            rw [Nat.factorial_succ]
            push_cast
            ring
        _ ≤ s ^ (j + 1) + (j + 1) * w a * s ^ j := add_le_add h1 h4
        _ ≤ (s + w a) ^ (j + 1) := h3
        _ = (w a + s) ^ (j + 1) := by rw [add_comm]

theorem one_add_pow_le_choose (m N : ℕ) :
    ((1 + m : ℕ) : ℝ) ^ N ≤ (2 * N : ℝ) ^ N + 2 ^ N * N.factorial * (m.choose N : ℝ) := by
  have hA : 0 ≤ (2 ^ N * N.factorial * (m.choose N : ℝ)) := by positivity
  by_cases hm : m + 1 ≤ 2 * N
  · have : ((1 + m : ℕ) : ℝ) ≤ 2 * N := by
      push_cast
      have : ((m : ℝ) + 1) ≤ 2 * N := by exact_mod_cast hm
      linarith
    calc ((1 + m : ℕ) : ℝ) ^ N ≤ (2 * N : ℝ) ^ N :=
          pow_le_pow_left₀ (by positivity) this N
      _ ≤ _ := le_add_of_nonneg_right hA
  · rw [not_le] at hm
    have hc := Nat.pow_le_choose (α := ℝ) N m
    have hf : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
    rw [div_le_iff₀ hf] at hc
    have hmN : ((1 + m : ℕ) : ℝ) ≤ 2 * ((m + 1 - N : ℕ) : ℝ) := by
      have : N ≤ m + 1 := by omega
      rw [Nat.cast_sub this]
      push_cast
      have : (2 * N : ℝ) < m + 1 := by exact_mod_cast hm
      linarith
    calc ((1 + m : ℕ) : ℝ) ^ N ≤ (2 * ((m + 1 - N : ℕ) : ℝ)) ^ N :=
          pow_le_pow_left₀ (by positivity) hmN N
      _ = 2 ^ N * ((m + 1 - N : ℕ) : ℝ) ^ N := by rw [mul_pow]
      _ ≤ 2 ^ N * ((m.choose N : ℝ) * N.factorial) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
      _ = 2 ^ N * N.factorial * (m.choose N : ℝ) := by ring
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

section Moments

variable (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F] (L : Type) [Field L]
  [Algebra F L] [IsAlgClosure F L]

theorem binomial_moment (S : Finset (PrimeIdeal F))
    (hS : ∀ q : PrimeIdeal F, (p : 𝓞 F) ∈ q.asIdeal → q ∈ S) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ ∀ (k : ℕ) (H : ℝ), 3 ≤ H →
      ∑ h ∈ (primesUpTo F H).powerset with setNorm h ≤ H,
          supportWeight p S h * (h.card.choose k : ℝ) ≤
        C₁ * scale p F L H * (((p : ℝ) - 1) *
          (Real.log (Real.log H) / Module.finrank F (muField p F L) + C₂)) ^ k /
            k.factorial := by
  obtain ⟨C₁, hC₁, -, hcont, -, -⟩ := weightedSupportCounts p F L S hS
  obtain ⟨C₂, -, hrec⟩ := allowed_reciprocals p F L S hS
  refine ⟨C₁, C₂, hC₁, fun k H hH => ?_⟩
  have hH0 : (0 : ℝ) ≤ H := by linarith
  set P := primesUpTo F H with hP
  set A := P.powerset.filter fun h => setNorm h ≤ H with hA
  have hscale : 0 ≤ scale p F L H := by
    unfold scale
    exact mul_nonneg hH0 (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
  have e1 : ∑ h ∈ A, supportWeight p S h * (h.card.choose k : ℝ) =
      ∑ c ∈ P.powersetCard k, ∑ h ∈ A with c ⊆ h, supportWeight p S h := by
    have e : ∀ h ∈ A, supportWeight p S h * (h.card.choose k : ℝ) =
        ∑ c ∈ h.powersetCard k, supportWeight p S h := by
      intro h _
      rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl e]
    refine Finset.sum_comm' fun h c => ?_
    simp only [Finset.mem_powersetCard, Finset.mem_filter, hA, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hP', hN⟩, hch, hck⟩
      exact ⟨⟨⟨hP', hN⟩, hch⟩, hch.trans hP', hck⟩
    · rintro ⟨⟨⟨hP', hN⟩, hch⟩, -, hck⟩
      exact ⟨⟨hP', hN⟩, hch, hck⟩
  have e2 : ∀ c ∈ P.powersetCard k, ∑ h ∈ A with c ⊆ h, supportWeight p S h ≤
      C₁ * supportWeight p S c * scale p F L H / setNorm c := by
    intro c _
    have h := hcont c H hH
    rw [finsum_eq_sum_filter (fun h => supportWeight p S h) (fun h => c ⊆ h ∧ setNorm h ≤ H)
      hH0 fun h hh => hh.2] at h
    refine le_of_eq_of_le ?_ h
    rw [hA, Finset.filter_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext h
    simp only [Finset.mem_filter, hP]
    tauto
  have e3 : ∀ c : Finset (PrimeIdeal F), supportWeight p S c / setNorm c =
      ∏ q ∈ c, allowedWeight p S q / primeNorm q := by
    intro c
    rw [supportWeight_eq_prod, setNorm, Finset.prod_div_distrib]
  have hX : ∑ q ∈ P, allowedWeight p S q / primeNorm q ≤ ((p : ℝ) - 1) *
      (Real.log (Real.log H) / Module.finrank F (muField p F L) + C₂) := by
    have hsum : ∑ q ∈ P, allowedWeight p S q / primeNorm q =
        ((p : ℝ) - 1) * ∑ q ∈ P with IsAllowed p S q, (primeNorm q)⁻¹ := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      unfold allowedWeight
      split_ifs <;> simp [div_eq_mul_inv]
    rw [hsum]
    exact mul_le_mul_of_nonneg_left (hrec H hH) (p_sub_one_nonneg p)
  have hw : ∀ q, 0 ≤ allowedWeight p S q / primeNorm q := fun q =>
    div_nonneg (allowedWeight_nonneg p S q) (primeNorm_pos q).le
  have hX0 : 0 ≤ ∑ q ∈ P, allowedWeight p S q / primeNorm q :=
    Finset.sum_nonneg fun q _ => hw q
  have he := esymm_le P (fun q => allowedWeight p S q / primeNorm q) hw k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  calc ∑ h ∈ A, supportWeight p S h * (h.card.choose k : ℝ)
      = ∑ c ∈ P.powersetCard k, ∑ h ∈ A with c ⊆ h, supportWeight p S h := e1
    _ ≤ ∑ c ∈ P.powersetCard k, C₁ * supportWeight p S c * scale p F L H / setNorm c :=
        Finset.sum_le_sum e2
    _ = C₁ * scale p F L H * ∑ c ∈ P.powersetCard k,
          ∏ q ∈ c, allowedWeight p S q / primeNorm q := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← e3]
        ring
    _ ≤ C₁ * scale p F L H * ((∑ q ∈ P, allowedWeight p S q / primeNorm q) ^ k /
          k.factorial) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC₁.le hscale)
        rw [le_div_iff₀ hf, mul_comm]
        exact he
    _ ≤ _ := by
        rw [mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC₁.le hscale)
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hX0 hX k) hf.le

theorem support_moment_bound (S : Finset (PrimeIdeal F))
    (hS : ∀ q : PrimeIdeal F, (p : 𝓞 F) ∈ q.asIdeal → q ∈ S) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ ∀ (N : ℕ) (H : ℝ), 3 ≤ H →
      ∑ h ∈ (primesUpTo F H).powerset with setNorm h ≤ H,
          supportWeight p S h * ((1 + h.card : ℕ) : ℝ) ^ N ≤
        C₁ * scale p F L H * ((2 * N : ℝ) ^ N + 2 ^ N * (((p : ℝ) - 1) *
          (Real.log (Real.log H) / Module.finrank F (muField p F L) + C₂)) ^ N) := by
  obtain ⟨C₁, C₂, hC₁, hb⟩ := binomial_moment p F L S hS
  refine ⟨C₁, C₂, hC₁, fun N H hH => ?_⟩
  set A := (primesUpTo F H).powerset.filter fun h => setNorm h ≤ H
  have h0 := hb 0 H hH
  have hN := hb N H hH
  simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero, Nat.factorial_zero,
    div_one] at h0
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  calc ∑ h ∈ A, supportWeight p S h * ((1 + h.card : ℕ) : ℝ) ^ N
      ≤ ∑ h ∈ A, supportWeight p S h * ((2 * N : ℝ) ^ N +
          2 ^ N * N.factorial * (h.card.choose N : ℝ)) :=
        Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (one_add_pow_le_choose _ _)
          (supportWeight_nonneg p S h)
    _ = (2 * N : ℝ) ^ N * ∑ h ∈ A, supportWeight p S h + 2 ^ N * N.factorial *
          ∑ h ∈ A, supportWeight p S h * (h.card.choose N : ℝ) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun h _ => ?_
        ring
    _ ≤ (2 * N : ℝ) ^ N * (C₁ * scale p F L H) + 2 ^ N * N.factorial *
          (C₁ * scale p F L H * (((p : ℝ) - 1) *
            (Real.log (Real.log H) / Module.finrank F (muField p F L) + C₂)) ^ N /
              N.factorial) := by
        gcongr
    _ = _ := by
        field_simp

theorem charSample_moment_le (S : Finset (PrimeIdeal F))
    (hS : ∀ q : PrimeIdeal F, (p : 𝓞 F) ∈ q.asIdeal → q ∈ S) :
    ∃ E : ℕ, ∀ (N : ℕ) (H : ℝ), 0 ≤ H →
      ∑ᶠ χ ∈ charSample p L S H, (1 + ((supportSet p L S χ).ncard : ℝ)) ^ N ≤
        E * ∑ h ∈ (primesUpTo F H).powerset with setNorm h ≤ H,
          supportWeight p S h * ((1 + h.card : ℕ) : ℝ) ^ N := by
  obtain ⟨E, -, -, hfin, -, -, hcount, -⟩ := characterFibres p F L S hS
  refine ⟨E, fun N H hH => ?_⟩
  set A := (primesUpTo F H).powerset.filter fun h => setNorm h ≤ H with hA
  set T := (hfin H).toFinset with hT
  set ω : PChar p F L → ℕ := fun χ => (supportSet p L S χ).ncard with hω
  set f : ℕ → ℝ := fun m => (1 + (m : ℝ)) ^ N with hf
  have hf0 : ∀ m, 0 ≤ f m := fun m => by positivity
  rw [finsum_mem_eq_finite_toFinset_sum _ (hfin H)]
  change ∑ χ ∈ T, f (ω χ) ≤ _
  rw [Finset.sum_comp]
  have hlevel : ∀ m, ((T.filter fun χ => ω χ = m).card : ℝ) ≤
      E * ∑ h ∈ A with h.card = m, supportWeight p S h := by
    intro m
    have h := hcount {s | s.ncard = m} H
    have e1 : (T.filter fun χ => ω χ = m).card =
        {χ | χ ∈ charSample p L S H ∧ supportSet p L S χ ∈ {s | s.ncard = m}}.ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext χ
      simp only [hT, Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hω]
    have e2 : ∑ᶠ h ∈ {h : Finset (PrimeIdeal F) |
        (↑h : Set (PrimeIdeal F)) ∈ {s : Set (PrimeIdeal F) | s.ncard = m} ∧ setNorm h ≤ H},
        supportWeight p S h = ∑ h ∈ A with h.card = m, supportWeight p S h := by
      rw [finsum_eq_sum_filter (fun h => supportWeight p S h)
        (fun h => (↑h : Set (PrimeIdeal F)) ∈ {s : Set (PrimeIdeal F) | s.ncard = m} ∧
          setNorm h ≤ H) hH fun h hh => hh.2]
      rw [hA, Finset.filter_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext h
      simp only [Finset.mem_filter, Set.mem_ofPred_eq, Set.ncard_coe_finset]
      tauto
    rw [e1]
    rw [e2] at h
    exact h
  calc ∑ m ∈ T.image ω, (T.filter fun χ => ω χ = m).card • f m
      ≤ ∑ m ∈ T.image ω, (E * ∑ h ∈ A with h.card = m, supportWeight p S h) * f m := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hlevel m) (hf0 m)
    _ = E * ∑ m ∈ T.image ω, ∑ h ∈ A with h.card = m,
          supportWeight p S h * f h.card := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [mul_assoc, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun h hh => ?_
        rw [(Finset.mem_filter.mp hh).2]
    _ = E * ∑ h ∈ A with h.card ∈ T.image ω, supportWeight p S h * f h.card := by
        congr 1
        rw [← Finset.sum_fiberwise_of_maps_to (s := A.filter fun h => h.card ∈ T.image ω)
          (t := T.image ω) (g := fun h => h.card) fun h hh => (Finset.mem_filter.mp hh).2]
        refine Finset.sum_congr rfl fun m hm => Finset.sum_congr ?_ fun _ _ => rfl
        clear_value A
        ext h
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨⟨h1, by rw [h2]; exact hm⟩, h2⟩
        · rintro ⟨⟨h1, -⟩, h2⟩
          exact ⟨h1, h2⟩
    _ ≤ E * ∑ h ∈ A, supportWeight p S h * f h.card := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg E)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun h _ _ => mul_nonneg (supportWeight_nonneg p S h) (hf0 _)
    _ = _ := by
        congr 1
        refine Finset.sum_congr rfl fun h _ => ?_
        simp only [hf]
        push_cast
        rfl

theorem supportMoments_second (S : Finset (PrimeIdeal F))
    (hS : ∀ q : PrimeIdeal F, (p : 𝓞 F) ∈ q.asIdeal → q ∈ S) :
    ∀ h : ℕ, ∃ C : ℝ, ∀ᶠ H : ℝ in atTop,
      ∑ᶠ χ ∈ charSample p L S H, (1 + ((supportSet p L S χ).ncard : ℝ)) ^ (2 * h) ≤
        C * (1 + Real.log (Real.log H)) ^ (2 * h) * scale p F L H := by
  obtain ⟨E, hE⟩ := charSample_moment_le p F L S hS
  obtain ⟨C₁, C₂, hC₁, hmom⟩ := support_moment_bound p F L S hS
  intro h
  set N := 2 * h with hN
  set K₀ := ((p : ℝ) - 1) * (1 + |C₂|) with hK₀
  have hp1 := p_sub_one_nonneg p
  have hK0 : 0 ≤ K₀ := mul_nonneg hp1 (by positivity)
  refine ⟨E * C₁ * ((2 * N : ℝ) ^ N + 2 ^ N * K₀ ^ N), ?_⟩
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with H hH
  have hH0 : (0 : ℝ) ≤ H := by linarith
  have hlog1 : 1 ≤ Real.log H := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact (Real.exp_one_lt_d9.trans (by norm_num)).le.trans hH
  set b := Real.log (Real.log H) with hb
  have hb0 : 0 ≤ b := Real.log_nonneg hlog1
  have hscale : 0 ≤ scale p F L H := by
    unfold scale
    exact mul_nonneg hH0 (Real.rpow_nonneg (by linarith) _)
  have hd : (1 : ℝ) ≤ Module.finrank F (muField p F L) := by
    exact_mod_cast Module.finrank_pos
  set X := ((p : ℝ) - 1) * (b / Module.finrank F (muField p F L) + C₂) with hX
  have hXabs : |X| ≤ K₀ * (1 + b) := by
    rw [hX, abs_mul, abs_of_nonneg hp1, hK₀, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hp1
    have h1 : b / Module.finrank F (muField p F L) ≤ b :=
      div_le_self hb0 hd
    have h2 : 0 ≤ b / Module.finrank F (muField p F L) := div_nonneg hb0 (by linarith)
    calc |b / Module.finrank F (muField p F L) + C₂| ≤
          |b / Module.finrank F (muField p F L)| + |C₂| := abs_add_le _ _
      _ ≤ b + |C₂| := by rw [abs_of_nonneg h2]; linarith
      _ ≤ (1 + |C₂|) * (1 + b) := by nlinarith [abs_nonneg C₂]
  have hXN : X ^ N ≤ (K₀ * (1 + b)) ^ N :=
    (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg X) hXabs N)
  have h1b : (1 : ℝ) ≤ (1 + b) ^ N := one_le_pow₀ (by linarith)
  calc ∑ᶠ χ ∈ charSample p L S H, (1 + ((supportSet p L S χ).ncard : ℝ)) ^ N
      ≤ E * ∑ h ∈ (primesUpTo F H).powerset with setNorm h ≤ H,
          supportWeight p S h * ((1 + h.card : ℕ) : ℝ) ^ N := hE N H hH0
    _ ≤ E * (C₁ * scale p F L H * ((2 * N : ℝ) ^ N + 2 ^ N * X ^ N)) :=
        mul_le_mul_of_nonneg_left (hmom N H hH) (Nat.cast_nonneg E)
    _ ≤ E * (C₁ * scale p F L H * ((2 * N : ℝ) ^ N * (1 + b) ^ N +
          2 ^ N * (K₀ * (1 + b)) ^ N)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg E)
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC₁.le hscale)
        gcongr
        exact le_mul_of_one_le_right (by positivity) h1b
    _ = E * C₁ * ((2 * N : ℝ) ^ N + 2 ^ N * K₀ ^ N) * (1 + b) ^ N * scale p F L H := by
        rw [mul_pow K₀]
        ring

end Moments

end B0199.Moment.Arith
