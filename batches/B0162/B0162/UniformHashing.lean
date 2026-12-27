module

public import B0162.HashingCertificate
public import B0162.HashingSubspaces
public import B0162.HashingConstant
public import B0162.LinearCoverBound

@[expose] public section

namespace B0162

open Finset Module

variable {n : ℕ}

theorem hitCount_eq_card_filter {t : ℕ} {B : Fin t → Fin n → ZMod 2}
    (hB : LinearIndependent (ZMod 2) B) (C : Finset (Fin n → ZMod 2)) (x : Fin n → ZMod 2)
    [DecidablePred fun c : Fin n → ZMod 2 => c - x ∈ Submodule.span (ZMod 2) (Set.range B)] :
    hitCount C B x =
      (C.filter fun c => c - x ∈ Submodule.span (ZMod 2) (Set.range B)).card := by
  unfold hitCount
  refine card_bij (fun u _ => x + tupleCombination B u) (fun u hu => ?_) (fun u hu u' hu' h => ?_)
    (fun c hc => ?_)
  · simp only [mem_filter, mem_univ, true_and] at hu ⊢
    refine ⟨hu, ?_⟩
    rw [add_sub_cancel_left]
    exact Submodule.sum_mem _ fun ν _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨ν, rfl⟩)
  · have h' : tupleCombination B (u - u') = 0 := by
      have := add_left_cancel h
      simp only [tupleCombination, Pi.sub_apply, sub_smul, sum_sub_distrib] at this ⊢
      rw [this, sub_self]
    have := Fintype.linearIndependent_iff.1 hB (u - u') h'
    funext ν
    exact sub_eq_zero.1 (this ν)
  · simp only [mem_filter] at hc
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).1 hc.2
    refine ⟨g, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      rw [show tupleCombination B g = c - x from hg, add_sub_cancel]
      exact hc.1
    · show x + tupleCombination B g = c
      rw [show tupleCombination B g = c - x from hg, add_sub_cancel]

theorem neg_le_of_two_pow_le {k : ℕ} {A c : ℝ} (h1 : (2 : ℝ) ^ n ≤ 2 ^ k * A)
    (h2 : A ≤ 2 ^ n * Real.exp c) : -c ≤ k * Real.log 2 := by
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have h3 : (2 : ℝ) ^ n * 1 ≤ 2 ^ n * (2 ^ k * Real.exp c) := by
    calc (2 : ℝ) ^ n * 1 = 2 ^ n := mul_one _
      _ ≤ 2 ^ k * A := h1
      _ ≤ 2 ^ k * (2 ^ n * Real.exp c) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 ^ n * (2 ^ k * Real.exp c) := by ring
  have h4 := le_of_mul_le_mul_left h3 hpos
  have h5 : (2 : ℝ) ^ k = Real.exp (k * Real.log 2) := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  rw [h5, ← Real.exp_add] at h4
  have := Real.one_le_exp_iff.1 h4
  linarith

theorem hitCount_mono {C C' : Finset (Fin n → ZMod 2)} (h : C ⊆ C') {t : ℕ}
    (B : Fin t → Fin n → ZMod 2) (x : Fin n → ZMod 2) : hitCount C B x ≤ hitCount C' B x :=
  card_le_card fun u hu => by
    simp only [mem_filter, mem_univ, true_and] at hu ⊢
    exact h hu

theorem le_hitCount_of_logMoment_le {m d t : ℕ} {C : Finset (Fin n → ZMod 2)}
    {P : Fin m → (Fin n → ZMod 2) → ZMod 2} (hP : ∀ i, P i ∈ reedMuller (Fin n) d)
    (hPC : ∀ x, x ∈ C ↔ ∀ i, P i x = 0) {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ)
    (B : Fin t → Fin n → ZMod 2)
    (hB : logMoment C (-(γ * ε / 2)) B ≤ γ * ε ^ 2 * (2 ^ t * ((C.card : ℝ) / 2 ^ n)) / 4)
    (hcond : ((d * ((t + 1) * reedMullerDim t d) : ℕ) : ℝ) * Real.log 2 <
      γ * ε ^ 2 * (2 ^ t * ((C.card : ℝ) / 2 ^ n)) / 4)
    (x₀ : Fin n → ZMod 2) :
    (1 - ε) * (2 ^ t * ((C.card : ℝ) / 2 ^ n)) ≤ hitCount C B x₀ := by
  classical
  have hnpos : (0 : ℝ) < 2 ^ n := by positivity
  by_contra hlt
  push Not at hlt
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (C.card : ℝ) / 2 ^ n := ⟨_, rfl⟩
  rw [← hp] at hB hcond hlt
  obtain ⟨ρ, hρ⟩ := exists_combination_card_le (t + 1) P (fun z => x₀ + tupleCombination B z)
    (univ.filter fun z : Fin t → ZMod 2 => x₀ + tupleCombination B z ∉ C) fun z hz => by
      simp only [mem_filter, mem_univ, true_and] at hz
      by_contra h
      push Not at h
      exact hz ((hPC _).2 h)
  have hS : (univ.filter fun z : Fin t → ZMod 2 => x₀ + tupleCombination B z ∉ C).card ≤ 2 ^ t :=
    (card_le_univ _).trans_eq (by simp)
  have hempty : ((univ.filter fun z : Fin t → ZMod 2 => x₀ + tupleCombination B z ∉ C).filter
      fun z => ∀ k, ∑ i, ρ k i * P i (x₀ + tupleCombination B z) = 0) = ∅ := by
    rw [← card_eq_zero]
    have h1 := hρ.trans hS
    rw [pow_succ] at h1
    have h2t : 0 < 2 ^ t := by positivity
    refine Nat.eq_zero_of_le_zero ?_
    nlinarith
  have hA := two_pow_le_mul_card_agree (fun k x => ∑ i, ρ k i * P i x) (combination_mem hP ρ)
    (tupleLinearMap B) x₀
  have hle : ∀ x ∈ univ.filter fun x => ∀ k z, (fun k x => ∑ i, ρ k i * P i x) k
      (x + tupleLinearMap B z) = (fun k x => ∑ i, ρ k i * P i x) k (x₀ + tupleLinearMap B z),
      hitCount C B x ≤ hitCount C B x₀ := by
    intro x hx
    replace hx := (mem_filter.1 hx).2
    simp only [tupleLinearMap_apply] at hx
    refine card_le_card fun u hu => ?_
    simp only [mem_filter, mem_univ, true_and] at hu ⊢
    by_contra hnot
    have hall : ∀ k, ∑ i, ρ k i * P i (x₀ + tupleCombination B u) = 0 := by
      intro k
      rw [← hx k u]
      exact sum_eq_zero fun i _ => by rw [(hPC _).1 hu i, mul_zero]
    have hmem : u ∈ (univ.filter fun z : Fin t → ZMod 2 => x₀ + tupleCombination B z ∉ C).filter
        fun z => ∀ k, ∑ i, ρ k i * P i (x₀ + tupleCombination B z) = 0 := by
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨hnot, hall⟩
    rw [hempty] at hmem
    exact notMem_empty _ hmem
  have hsub : (univ.filter fun x => ∀ k z, (fun k x => ∑ i, ρ k i * P i x) k
      (x + tupleLinearMap B z) = (fun k x => ∑ i, ρ k i * P i x) k (x₀ + tupleLinearMap B z)) ⊆
      univ.filter fun x => γ * ε ^ 2 * (2 ^ t * p) / 2 < -(γ * ε / 2) * deviation C B x := by
    intro x hx
    have h1 : (hitCount C B x : ℝ) ≤ hitCount C B x₀ := by exact_mod_cast hle x hx
    simp only [mem_filter, mem_univ, true_and]
    unfold deviation
    rw [← hp]
    have hd : (hitCount C B x : ℝ) - 2 ^ t * p < -(ε * (2 ^ t * p)) := by linarith
    have := mul_lt_mul_of_pos_left hd (show (0 : ℝ) < γ * ε / 2 by positivity)
    nlinarith
  have hA2 := ((Nat.cast_le (α := ℝ)).2 (card_le_card hsub)).trans
    (card_lt_deviation_le C _ _ B)
  have hexp : Real.exp (logMoment C (-(γ * ε / 2)) B - γ * ε ^ 2 * (2 ^ t * p) / 2) ≤
      Real.exp (-(γ * ε ^ 2 * (2 ^ t * p) / 4)) := Real.exp_le_exp.2 (by linarith)
  have hA' : (2 : ℝ) ^ n ≤ 2 ^ (d * ((t + 1) * reedMullerDim t d)) *
      ((univ.filter fun x => ∀ k z, (fun k x => ∑ i, ρ k i * P i x) k
        (x + tupleLinearMap B z) = (fun k x => ∑ i, ρ k i * P i x) k
          (x₀ + tupleLinearMap B z)).card : ℝ) := by exact_mod_cast hA
  have hfin := neg_le_of_two_pow_le hA' (hA2.trans (mul_le_mul_of_nonneg_left hexp hnpos.le))
  linarith

theorem hitCount_le_of_logMoment_le {d t b : ℕ} {C : Finset (Fin n → ZMod 2)}
    (Q : Fin b → (Fin n → ZMod 2) → ZMod 2) (hQ : ∀ k, Q k ∈ reedMuller (Fin n) d)
    (hCC' : C ⊆ univ.filter fun x => ∀ k, Q k x = 0) {ε γ : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (hγ : 0 < γ) (hC : C.Nonempty)
    (hC' : (((univ.filter fun x => ∀ k, Q k x = 0).card : ℕ) : ℝ) ≤ (1 + ε / 8) * C.card)
    (B : Fin t → Fin n → ZMod 2)
    (hB : logMoment (univ.filter fun x => ∀ k, Q k x = 0) (γ * ε / 4) B ≤
      γ * ε ^ 2 * (2 ^ t * (((univ.filter fun x => ∀ k, Q k x = 0).card : ℝ) / 2 ^ n)) / 16)
    (hcond : ((d * (b * reedMullerDim t d) : ℕ) : ℝ) * Real.log 2 <
      γ * ε ^ 2 * (2 ^ t * ((C.card : ℝ) / 2 ^ n)) / 16)
    (x₀ : Fin n → ZMod 2) :
    (hitCount C B x₀ : ℝ) ≤ (1 + ε) * (2 ^ t * ((C.card : ℝ) / 2 ^ n)) := by
  classical
  have hnpos : (0 : ℝ) < 2 ^ n := by positivity
  by_contra hgt
  push Not at hgt
  obtain ⟨C', hC'def⟩ : ∃ C' : Finset (Fin n → ZMod 2), C' = univ.filter fun x => ∀ k, Q k x = 0 :=
    ⟨_, rfl⟩
  rw [← hC'def] at hCC' hC' hB
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (C.card : ℝ) / 2 ^ n := ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p' : ℝ, p' = (C'.card : ℝ) / 2 ^ n := ⟨_, rfl⟩
  rw [← hp] at hcond hgt
  rw [← hp'] at hB
  have hp0 : 0 < p := by rw [hp]; exact div_pos (by exact_mod_cast hC.card_pos) hnpos
  have hpp' : p ≤ p' := by
    rw [hp, hp']
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hCC') hnpos.le
  have hp'le : p' ≤ (1 + ε / 8) * p := by
    rw [hp', hp, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hC' hnpos.le
  have hA := two_pow_le_mul_card_agree Q hQ (tupleLinearMap B) x₀
  have heq : ∀ x ∈ univ.filter fun x => ∀ k z, Q k (x + tupleLinearMap B z) =
      Q k (x₀ + tupleLinearMap B z), hitCount C' B x = hitCount C' B x₀ := by
    intro x hx
    replace hx := (mem_filter.1 hx).2
    simp only [tupleLinearMap_apply] at hx
    unfold hitCount
    congr 1
    refine filter_congr fun u _ => ?_
    rw [hC'def]
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h k
      rw [← hx k u]
      exact h k
    · intro h k
      rw [hx k u]
      exact h k
  have hmono : (hitCount C B x₀ : ℝ) ≤ hitCount C' B x₀ := by
    exact_mod_cast hitCount_mono hCC' B x₀
  have hpq : (1 + ε / 2) * p' ≤ (1 + ε) * p := by
    have := mul_le_mul_of_nonneg_left hp'le (show (0 : ℝ) ≤ 1 + ε / 2 by linarith)
    nlinarith [mul_pos hε hp0]
  have h2t : (0 : ℝ) < 2 ^ t := by positivity
  have h2 : ε / 2 * (2 ^ t * p') < (hitCount C' B x₀ : ℝ) - 2 ^ t * p' := by
    have := mul_le_mul_of_nonneg_left hpq h2t.le
    nlinarith
  have hsub : (univ.filter fun x => ∀ k z, Q k (x + tupleLinearMap B z) =
      Q k (x₀ + tupleLinearMap B z)) ⊆
      univ.filter fun x => γ * ε ^ 2 * (2 ^ t * p') / 8 < γ * ε / 4 * deviation C' B x := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and]
    unfold deviation
    rw [heq x hx, ← hp']
    have := mul_lt_mul_of_pos_left h2 (show (0 : ℝ) < γ * ε / 4 by positivity)
    nlinarith
  have hA2 := ((Nat.cast_le (α := ℝ)).2 (card_le_card hsub)).trans
    (card_lt_deviation_le C' _ _ B)
  have hX : γ * ε ^ 2 * (2 ^ t * p) ≤ γ * ε ^ 2 * (2 ^ t * p') := by
    have : (0 : ℝ) ≤ γ * ε ^ 2 := by positivity
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpp' h2t.le) this
  have hexp : Real.exp (logMoment C' (γ * ε / 4) B - γ * ε ^ 2 * (2 ^ t * p') / 8) ≤
      Real.exp (-(γ * ε ^ 2 * (2 ^ t * p) / 16)) := Real.exp_le_exp.2 (by linarith)
  have hA' : (2 : ℝ) ^ n ≤ 2 ^ (d * (b * reedMullerDim t d)) *
      ((univ.filter fun x => ∀ k z, Q k (x + tupleLinearMap B z) =
        Q k (x₀ + tupleLinearMap B z)).card : ℝ) := by exact_mod_cast hA
  have hfin := neg_le_of_two_pow_le hA' (hA2.trans (mul_le_mul_of_nonneg_left hexp hnpos.le))
  linarith

theorem card_logMoment_gt_le_mul {D : Finset (Fin n → ZMod 2)} {l a γ : ℝ} (t : ℕ) (ha : 0 < a)
    (hl : |l| ≤ 1) (he : 2 ^ t * ((D.card : ℝ) / 2 ^ n) * l ^ 2 / γ = a) :
    ((univ.filter fun B : Fin t → Fin n → ZMod 2 => a < logMoment D l B).card : ℝ) ≤
      γ * 2 ^ (n * t) := by
  have h1 := card_logMoment_gt_le D (l := l) ha t
  have h2 := logMoment_zero_le D hl
  have h3 : (2 : ℝ) ^ ((n + 1) * t) * logMoment D l (Fin.elim0 : Fin 0 → Fin n → ZMod 2) ≤
      2 ^ ((n + 1) * t) * ((D.card : ℝ) / 2 ^ n * l ^ 2) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have e : (2 : ℝ) ^ ((n + 1) * t) = 2 ^ (n * t) * 2 ^ t := by rw [add_mul, one_mul, pow_add]
  have hγ : γ ≠ 0 := by
    rintro rfl
    rw [div_zero] at he
    exact ha.ne' he.symm
  have h4 : (2 : ℝ) ^ ((n + 1) * t) * ((D.card : ℝ) / 2 ^ n * l ^ 2) =
      γ * 2 ^ (n * t) * a := by
    rw [e, ← he]
    field_simp
  have h5 := h1.trans (h3.trans (le_of_eq h4))
  exact le_of_mul_le_mul_right h5 ha

theorem exists_relaxation {m d b : ℕ} {C : Finset (Fin n → ZMod 2)}
    {P : Fin m → (Fin n → ZMod 2) → ZMod 2} (hP : ∀ i, P i ∈ reedMuller (Fin n) d)
    (hPC : ∀ x, x ∈ C ↔ ∀ i, P i x = 0) :
    ∃ Q : Fin b → (Fin n → ZMod 2) → ZMod 2, (∀ k, Q k ∈ reedMuller (Fin n) d) ∧
      (C ⊆ univ.filter fun x => ∀ k, Q k x = 0) ∧
      (((univ.filter fun x => ∀ k, Q k x = 0).card : ℝ) * 2 ^ b ≤ C.card * 2 ^ b + 2 ^ n) := by
  classical
  obtain ⟨ρ, hρ⟩ := exists_combination_card_le b P id (univ.filter fun x => x ∉ C)
    fun x hx => by
      simp only [mem_filter, mem_univ, true_and] at hx
      by_contra h
      push Not at h
      exact hx ((hPC x).2 h)
  refine ⟨fun k x => ∑ i, ρ k i * P i x, combination_mem hP ρ, ?_, ?_⟩
  · intro x hx
    simp only [mem_filter, mem_univ, true_and]
    intro k
    exact sum_eq_zero fun i _ => by rw [(hPC x).1 hx i, mul_zero]
  · have hsplit : (univ.filter fun x => ∀ k, ∑ i, ρ k i * P i x = 0) ⊆
        C ∪ (univ.filter fun x => x ∉ C).filter fun x => ∀ k, ∑ i, ρ k i * P i (id x) = 0 := by
      intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      by_cases hxC : x ∈ C
      · exact mem_union_left _ hxC
      · exact mem_union_right _ (by simp [hxC, hx])
    have h1 := (card_le_card hsplit).trans (card_union_le _ _)
    have h2 : ((univ.filter fun x : Fin n → ZMod 2 => x ∉ C).card : ℝ) ≤ 2 ^ n := by
      have : (univ.filter fun x : Fin n → ZMod 2 => x ∉ C).card ≤ 2 ^ n :=
        (card_le_univ _).trans_eq (by simp)
      exact_mod_cast this
    have h3 : (((univ.filter fun x => x ∉ C).filter
        fun x => ∀ k, ∑ i, ρ k i * P i (id x) = 0).card : ℝ) * 2 ^ b ≤
        (univ.filter fun x : Fin n → ZMod 2 => x ∉ C).card := by exact_mod_cast hρ
    have h1' : ((univ.filter fun x => ∀ k, ∑ i, ρ k i * P i x = 0).card : ℝ) ≤
        C.card + ((univ.filter fun x => x ∉ C).filter
          fun x => ∀ k, ∑ i, ρ k i * P i (id x) = 0).card := by exact_mod_cast h1
    have hb : (0 : ℝ) ≤ 2 ^ b := by positivity
    nlinarith

theorem uniform_hashing : Statements.UniformHashing := by
  intro n d t ε δ C hd hε hε2 hδ hδ2 hC hne s hts htn
  classical
  obtain ⟨m, P, hPdeg, hPC⟩ := hC
  have hP : ∀ i, P i ∈ reedMuller (Fin n) d := fun i => hasDegreeAtMost_iff.1 (hPdeg i)
  have hs0 : 0 ≤ s := sub_logb_nonneg C hne
  have hCpos : (0 : ℝ) < C.card := by exact_mod_cast hne.card_pos
  have hnpos : (0 : ℝ) < 2 ^ n := by positivity
  have h2ts : (2 : ℝ) ^ ((t : ℝ) - s) = 2 ^ t * ((C.card : ℝ) / 2 ^ n) :=
    two_rpow_sub_logb hCpos t
  have hstar := hashing_condition hd hε hε2 hδ hδ2 hs0 hts
  rw [h2ts] at hstar
  obtain ⟨b₀, hb₀def⟩ : ∃ b : ℕ, b = ⌈s + Real.logb 2 (8 / ε)⌉₊ := ⟨_, rfl⟩
  rw [← hb₀def] at hstar
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (C.card : ℝ) / 2 ^ n := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; exact div_pos hCpos hnpos
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = δ / 8 := ⟨_, rfl⟩
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  have hγ1 : γ ≤ 1 / 16 := by rw [hγ]; linarith
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = reedMullerDim t d := ⟨_, rfl⟩
  rw [← hR] at hstar
  have hX : (0 : ℝ) < γ * ε ^ 2 * (2 ^ t * p) :=
    mul_pos (mul_pos hγ0 (pow_pos hε 2)) (mul_pos (by positivity) hp0)
  have hstar' : Real.log 2 * d * ((t + 1 + b₀ : ℕ) : ℝ) * R < γ * ε ^ 2 * (2 ^ t * p) / 16 := by
    rw [← hp] at hstar
    rw [hγ]
    nlinarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcond₁ : ((d * ((t + 1) * reedMullerDim t d) : ℕ) : ℝ) * Real.log 2 <
      γ * ε ^ 2 * (2 ^ t * ((C.card : ℝ) / 2 ^ n)) / 4 := by
    rw [← hR, ← hp]
    have hle : ((d * ((t + 1) * R) : ℕ) : ℝ) ≤ d * ((t + 1 + b₀ : ℕ) : ℝ) * R := by
      have : d * ((t + 1) * R) ≤ d * (t + 1 + b₀) * R := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      exact_mod_cast this
    nlinarith [mul_le_mul_of_nonneg_right hle hlog2.le]
  have hcond₂ : ((d * (b₀ * reedMullerDim t d) : ℕ) : ℝ) * Real.log 2 <
      γ * ε ^ 2 * (2 ^ t * ((C.card : ℝ) / 2 ^ n)) / 16 := by
    rw [← hR, ← hp]
    have hle : ((d * (b₀ * R) : ℕ) : ℝ) ≤ d * ((t + 1 + b₀ : ℕ) : ℝ) * R := by
      have : d * (b₀ * R) ≤ d * (t + 1 + b₀) * R := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      exact_mod_cast this
    nlinarith [mul_le_mul_of_nonneg_right hle hlog2.le]
  obtain ⟨Q, hQ, hCC', hC'b⟩ := exists_relaxation (b := b₀) hP hPC
  have hb₀ : (2 : ℝ) ^ s * (8 / ε) ≤ 2 ^ b₀ := by
    have h1 : s + Real.logb 2 (8 / ε) ≤ b₀ := hb₀def ▸ Nat.le_ceil _
    have h2 : (2 : ℝ) ^ (s + Real.logb 2 (8 / ε)) ≤ 2 ^ (b₀ : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    rwa [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
      Real.rpow_natCast] at h2
  have h2n : (2 : ℝ) ^ n = 2 ^ s * C.card := by
    have : s = n - Real.logb 2 C.card := rfl
    rw [this, Real.rpow_sub (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hCpos,
      Real.rpow_natCast]
    field_simp
  have hC' : (((univ.filter fun x => ∀ k, Q k x = 0).card : ℕ) : ℝ) ≤ (1 + ε / 8) * C.card := by
    have h2s : (0 : ℝ) < 2 ^ s := Real.rpow_pos_of_pos (by norm_num) s
    have hb0 : (0 : ℝ) < 2 ^ b₀ := by positivity
    have h3 : (2 : ℝ) ^ n ≤ ε / 8 * C.card * 2 ^ b₀ := by
      rw [h2n]
      have := mul_le_mul_of_nonneg_left hb₀ (show (0 : ℝ) ≤ ε / 8 * C.card by positivity)
      have hε0 : ε ≠ 0 := hε.ne'
      have e : ε / 8 * C.card * (2 ^ s * (8 / ε)) = 2 ^ s * C.card := by field_simp
      linarith
    have h4 : ((univ.filter fun x => ∀ k, Q k x = 0).card : ℝ) * 2 ^ b₀ ≤
        (1 + ε / 8) * C.card * 2 ^ b₀ := by linarith
    exact le_of_mul_le_mul_right h4 hb0
  have hγε : γ * ε ≤ 1 / 32 := by
    have := mul_le_mul hγ1 hε2 hε.le (by norm_num : (0 : ℝ) ≤ 1 / 16)
    linarith
  have hl₁ : |(-(γ * ε / 2))| ≤ 1 := by
    rw [abs_neg, abs_of_pos (by positivity)]
    linarith
  have hl₂ : |γ * ε / 4| ≤ 1 := by
    rw [abs_of_pos (by positivity)]
    linarith
  have hB₁ := card_logMoment_gt_le_mul (D := C) (l := -(γ * ε / 2))
    (a := γ * ε ^ 2 * (2 ^ t * ((C.card : ℝ) / 2 ^ n)) / 4) t
    (div_pos (mul_pos (mul_pos hγ0 (pow_pos hε 2)) (mul_pos (by positivity) (div_pos hCpos hnpos)))
      (by norm_num)) hl₁
    (by rw [div_eq_iff hγ0.ne']; ring)
  have hC'pos : (0 : ℝ) < ((univ.filter fun x => ∀ k, Q k x = 0).card : ℝ) := by
    have : C.card ≤ (univ.filter fun x => ∀ k, Q k x = 0).card := card_le_card hCC'
    have : (C.card : ℝ) ≤ (univ.filter fun x => ∀ k, Q k x = 0).card := by exact_mod_cast this
    linarith
  have hB₂ := card_logMoment_gt_le_mul (D := univ.filter fun x => ∀ k, Q k x = 0)
    (l := γ * ε / 4) (a := γ * ε ^ 2 *
      (2 ^ t * (((univ.filter fun x => ∀ k, Q k x = 0).card : ℝ) / 2 ^ n)) / 16) t
    (div_pos (mul_pos (mul_pos hγ0 (pow_pos hε 2)) (mul_pos (by positivity) (div_pos hC'pos hnpos)))
      (by norm_num)) hl₂ (by rw [div_eq_iff hγ0.ne']; ring)
  set Bad₁ := univ.filter fun B : Fin t → Fin n → ZMod 2 =>
    γ * ε ^ 2 * (2 ^ t * ((C.card : ℝ) / 2 ^ n)) / 4 < logMoment C (-(γ * ε / 2)) B with hBad₁
  set Bad₂ := univ.filter fun B : Fin t → Fin n → ZMod 2 =>
    γ * ε ^ 2 * (2 ^ t * (((univ.filter fun x => ∀ k, Q k x = 0).card : ℝ) / 2 ^ n)) / 16 <
      logMoment (univ.filter fun x => ∀ k, Q k x = 0) (γ * ε / 4) B with hBad₂
  have hgood : ∀ B : Fin t → Fin n → ZMod 2, B ∉ Bad₁ → B ∉ Bad₂ → ∀ x,
      (1 - ε) * (2 ^ t * ((C.card : ℝ) / 2 ^ n)) ≤ hitCount C B x ∧
        (hitCount C B x : ℝ) ≤ (1 + ε) * (2 ^ t * ((C.card : ℝ) / 2 ^ n)) := by
    intro B hB1 hB2 x
    simp only [hBad₁, hBad₂, mem_filter, mem_univ, true_and, not_lt] at hB1 hB2
    exact ⟨le_hitCount_of_logMoment_le hP hPC hε hγ0 B hB1 hcond₁ x,
      hitCount_le_of_logMoment_le Q hQ hCC' hε hε2 hγ0 hne hC' B hB2 hcond₂ x⟩
  have hbad : ∀ B : Fin t → Fin n → ZMod 2, LinearIndependent (ZMod 2) B →
      (∃ x, ¬ ((1 - ε) * (2 : ℝ) ^ ((t : ℝ) - s) ≤ ((C.filter fun c =>
          c - x ∈ Submodule.span (ZMod 2) (Set.range B)).card : ℝ) ∧
        ((C.filter fun c => c - x ∈ Submodule.span (ZMod 2) (Set.range B)).card : ℝ) ≤
          (1 + ε) * (2 : ℝ) ^ ((t : ℝ) - s))) → B ∈ Bad₁ ∪ Bad₂ := by
    rintro B hB ⟨x, hx⟩
    by_contra hmem
    rw [mem_union, not_or] at hmem
    apply hx
    rw [← hitCount_eq_card_filter hB, h2ts]
    exact hgood B hmem.1 hmem.2 x
  have hk1 := card_linearIndependent_filter t (fun U => ∃ x, ¬ ((1 - ε) *
      (2 : ℝ) ^ ((t : ℝ) - s) ≤ ((C.filter fun c => c - x ∈ U).card : ℝ) ∧
        ((C.filter fun c => c - x ∈ U).card : ℝ) ≤ (1 + ε) * (2 : ℝ) ^ ((t : ℝ) - s)))
  have hk2 := card_linearIndependent_filter (n := n) t fun _ => True
  have hκ : 0 < ∏ i : Fin t, (2 ^ t - 2 ^ (i : ℕ)) :=
    prod_pos fun i _ => Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by norm_num) i.2)
  have hLIbad : Nat.card {B : Fin t → Fin n → ZMod 2 // LinearIndependent (ZMod 2) B ∧
      ∃ x, ¬ ((1 - ε) * (2 : ℝ) ^ ((t : ℝ) - s) ≤ ((C.filter fun c =>
          c - x ∈ Submodule.span (ZMod 2) (Set.range B)).card : ℝ) ∧
        ((C.filter fun c => c - x ∈ Submodule.span (ZMod 2) (Set.range B)).card : ℝ) ≤
          (1 + ε) * (2 : ℝ) ^ ((t : ℝ) - s))} ≤ (Bad₁ ∪ Bad₂).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine card_le_card fun B hB => ?_
    simp only [mem_filter, mem_univ, true_and] at hB
    exact hbad B hB.1 hB.2
  have hLIall : 2 ^ (n * t) ≤ 4 * Nat.card {B : Fin t → Fin n → ZMod 2 //
      LinearIndependent (ZMod 2) B ∧ True} := by
    have h := two_pow_le_four_mul_card_linearIndependent (n := n) htn
    rwa [← Nat.card_congr (Equiv.subtypeEquivRight
      (p := fun B : Fin t → Fin n → ZMod 2 => LinearIndependent (ZMod 2) B ∧ True)
      (q := fun B => LinearIndependent (ZMod 2) B) fun B => ⟨And.left, fun h => ⟨h, trivial⟩⟩)] at h
  have hU : Nat.card {U : Submodule (ZMod 2) (Fin n → ZMod 2) // finrank (ZMod 2) U = t ∧ True} =
      Nat.card {U : Submodule (ZMod 2) (Fin n → ZMod 2) // finrank (ZMod 2) U = t} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun U => ⟨And.left, fun h => ⟨h, trivial⟩⟩)
  have hunion : ((Bad₁ ∪ Bad₂).card : ℝ) ≤ 2 * γ * 2 ^ (n * t) := by
    have := card_union_le Bad₁ Bad₂
    have h' : ((Bad₁ ∪ Bad₂).card : ℝ) ≤ Bad₁.card + Bad₂.card := by exact_mod_cast this
    linarith
  beta_reduce at hk1 hk2
  rw [hk1] at hLIbad
  rw [hk2, hU] at hLIall
  have h1 := (Nat.cast_le (α := ℝ)).2 hLIbad
  have h2 := (Nat.cast_le (α := ℝ)).2 hLIall
  push_cast at h1 h2
  have hκR : (0 : ℝ) < ((∏ i : Fin t, (2 ^ t - 2 ^ (i : ℕ)) : ℕ) : ℝ) := by exact_mod_cast hκ
  push_cast at hκR
  refine le_of_mul_le_mul_right ?_ hκR
  rw [hγ] at hunion
  have hδ0 : (0 : ℝ) ≤ δ / 4 := by positivity
  calc _ ≤ ((Bad₁ ∪ Bad₂).card : ℝ) := h1
    _ ≤ 2 * (δ / 8) * 2 ^ (n * t) := hunion
    _ = δ / 4 * 2 ^ (n * t) := by ring
    _ ≤ δ / 4 * (4 * ((Nat.card {U : Submodule (ZMod 2) (Fin n → ZMod 2) //
        finrank (ZMod 2) U = t} : ℝ) * ∏ i : Fin t, (((2 ^ t - 2 ^ (i : ℕ) : ℕ)) : ℝ))) :=
        mul_le_mul_of_nonneg_left h2 hδ0
    _ = _ := by ring

end B0162
