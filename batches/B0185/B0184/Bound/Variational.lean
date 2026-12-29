module

public import B0184.Bound.IntEntropy

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {Ω α β : Type} [Fintype Ω]

theorem exists_pos_of_isLaw {μ : Ω → ℝ} (hμ : IsLaw μ) : ∃ ω, 0 < μ ω := by
  by_contra h
  simp only [not_exists, not_lt] at h
  have := hμ.2
  have : ∑ ω, μ ω ≤ 0 := sum_nonpos fun ω _ => h ω
  linarith

theorem sum_log_le_mutualInfo {ν : Ω → ℝ} (hν : IsLaw ν) (C : Ω → α) (D : Ω → β)
    (W : α → β → ℝ) (hW : ∀ ω, 0 < ν ω → 0 < W (C ω) (D ω)) (hW0 : ∀ c d, 0 ≤ W c d) :
    ∑ ω, ν ω * log (W (C ω) (D ω)) ≤ mutualInfo ν C D +
      log (∑ c ∈ supportImage ν C, ∑ d ∈ supportImage ν D, law ν C c * law ν D d * W c d) := by
  have hF : ∀ ω, 0 < ν ω → 0 < law ν C (C ω) * law ν D (D ω) * W (C ω) (D ω) /
      law ν (fun ω => (C ω, D ω)) (C ω, D ω) := fun ω h => by
    have := hW ω h
    have := law_pos hν.1 C h
    have := law_pos hν.1 D h
    have := law_pos hν.1 (fun ω => (C ω, D ω)) h
    positivity
  have e : ∑ ω, ν ω * log (W (C ω) (D ω)) = mutualInfo ν C D + ∑ ω, ν ω *
      log (law ν C (C ω) * law ν D (D ω) * W (C ω) (D ω) /
        law ν (fun ω => (C ω, D ω)) (C ω, D ω)) := by
    rw [mutualInfo_eq hν.1, ← sum_add_distrib]
    refine sum_congr rfl fun ω _ => ?_
    rcases (hν.1 ω).eq_or_lt with h | h
    · rw [← h]
      ring
    · have h1 := law_pos hν.1 C h
      have h2 := law_pos hν.1 D h
      have h3 := law_pos hν.1 (fun ω => (C ω, D ω)) h
      have h4 := hW ω h
      rw [← mul_add, ← Real.log_mul (by positivity) (by positivity)]
      congr 2
      field_simp
  rw [e]
  have hj := sum_mul_log_le_log hν _ hF
  have hs := sum_mul_div_law hν.1 (fun ω => (C ω, D ω))
    (fun p => law ν C p.1 * law ν D p.2 * W p.1 p.2)
  simp only at hs
  rw [hs] at hj
  have hsub : ∑ p ∈ supportImage ν (fun ω => (C ω, D ω)), law ν C p.1 * law ν D p.2 * W p.1 p.2 ≤
      ∑ c ∈ supportImage ν C, ∑ d ∈ supportImage ν D, law ν C c * law ν D d * W c d := by
    rw [← sum_product']
    refine sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ =>
      mul_nonneg (mul_nonneg (law_nonneg hν.1 _ _) (law_nonneg hν.1 _ _)) (hW0 _ _)
    intro p hp
    obtain ⟨ω, hω, rfl⟩ := mem_supportImage.1 hp
    exact mem_product.2 ⟨mem_supportImage.2 ⟨ω, hω, rfl⟩, mem_supportImage.2 ⟨ω, hω, rfl⟩⟩
  have hpos : 0 < ∑ p ∈ supportImage ν (fun ω => (C ω, D ω)),
      law ν C p.1 * law ν D p.2 * W p.1 p.2 := by
    obtain ⟨ω, hω⟩ := exists_pos_of_isLaw hν
    refine sum_pos' (fun p _ =>
      mul_nonneg (mul_nonneg (law_nonneg hν.1 _ _) (law_nonneg hν.1 _ _)) (hW0 _ _))
      ⟨(C ω, D ω), mem_supportImage.2 ⟨ω, hω, rfl⟩, ?_⟩
    have := hW ω hω
    have := law_pos hν.1 C hω
    have := law_pos hν.1 D hω
    positivity
  have := Real.log_le_log hpos hsub
  linarith

theorem sum_fibers {γ : Type} {ν : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω) (K : Ω → γ) (g : Ω → ℝ) :
    ∑ ω, ν ω * g ω = ∑ t ∈ supportImage ν K, ∑ ω, if K ω = t then ν ω * g ω else 0 := by
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  rw [sum_ite_eq]
  split_ifs with h
  · rfl
  · rcases (hν ω).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
    · exact absurd (mem_supportImage.2 ⟨ω, h0, rfl⟩) h

def classSum {γ : Type} (ν : Ω → ℝ) (K : Ω → γ) (g : Ω → ℝ) (t : γ) : ℝ :=
  ∑ ω, if K ω = t then ν ω * g ω else 0

theorem classSum_pos {γ : Type} {ν : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω) (K : Ω → γ) {g : Ω → ℝ}
    (hg0 : ∀ ω, 0 ≤ g ω) {ω : Ω} (hω : 0 < ν ω) (hg : 0 < g ω) : 0 < classSum ν K g (K ω) := by
  unfold classSum
  refine lt_of_lt_of_le (mul_pos hω hg) ?_
  have := single_le_sum (f := fun ω' => if K ω' = K ω then ν ω' * g ω' else 0)
    (fun ω' _ => by split_ifs <;> simp [mul_nonneg (hν ω') (hg0 ω')]) (mem_univ ω)
  simpa using this

theorem sum_log_le_fiber {γ : Type} {ν : Ω → ℝ} (hν : IsLaw ν) (K : Ω → γ) (g : Ω → ℝ)
    (hg : ∀ ω, 0 < ν ω → 0 < g ω) (t : γ) :
    ∑ ω, (if K ω = t then ν ω * log (g ω) else 0) ≤
      law ν K t * log (classSum ν K g t / law ν K t) := by
  have h := sum_mul_log_le (fun ω => if K ω = t then ν ω else 0) g
    (fun ω => by split_ifs <;> simp [hν.1 ω]) (fun ω hω => by
      split_ifs at hω with h
      · exact hg ω hω
      · exact absurd hω (lt_irrefl 0))
  have e1 : ∑ ω, (if K ω = t then ν ω else 0) = law ν K t := by rw [law_def, sum_filter]
  simp only [ite_mul, zero_mul] at h
  rwa [e1] at h

theorem sum_log_le_classes {ν : Ω → ℝ} (hν : IsLaw ν) (C : Ω → α) (D : Ω → β)
    (W : α → β → ℝ) (y : α → ℝ) (f : ℤ → β → ℝ) (J : α → ℤ)
    (hy : ∀ ω, 0 < ν ω → 0 < y (C ω)) (hf : ∀ ω, 0 < ν ω → ∀ t, 0 < f t (D ω))
    (hy0 : ∀ c, 0 ≤ y c) (hf0 : ∀ t d, 0 ≤ f t d)
    (hlow : ∀ c d, y c * f (J c) d ≤ W c d)
    (hup : ∀ ω, 0 < ν ω → W (C ω) (D ω) ≤ exp 1 * (y (C ω) * f (J (C ω)) (D ω))) :
    ∑ ω, ν ω * log (W (C ω) (D ω)) ≤ 1 + entropy ν (fun ω => J (C ω)) +
      log (∑ c ∈ supportImage ν C, ∑ d ∈ supportImage ν D, law ν C c * law ν D d * W c d) := by
  have hYpos : ∀ ω, 0 < ν ω →
      0 < classSum ν (fun ω => J (C ω)) (fun ω => y (C ω)) (J (C ω)) := fun ω h =>
    classSum_pos hν.1 (fun ω => J (C ω)) (fun ω => hy0 _) h (hy ω h)
  have hFpos : ∀ ω, 0 < ν ω →
      0 < classSum ν (fun ω => J (C ω)) (fun ω' => f (J (C ω)) (D ω')) (J (C ω)) := fun ω h =>
    classSum_pos hν.1 (fun ω => J (C ω)) (fun ω' => hf0 _ _) h (hf ω h _)
  have hp : ∀ ω, 0 < ν ω → 0 < law ν (fun ω => J (C ω)) (J (C ω)) := fun ω h =>
    law_pos hν.1 (fun ω => J (C ω)) h
  have s1 : ∑ ω, ν ω * log (W (C ω) (D ω)) ≤
      1 + ∑ ω, ν ω * log (y (C ω)) + ∑ ω, ν ω * log (f (J (C ω)) (D ω)) := by
    have h : ∑ ω, ν ω * log (W (C ω) (D ω)) ≤
        ∑ ω, (ν ω + (ν ω * log (y (C ω)) + ν ω * log (f (J (C ω)) (D ω)))) := by
      refine sum_le_sum fun ω _ => ?_
      rcases (hν.1 ω).eq_or_lt with h | h
      · rw [← h]
        simp
      · have hyω := hy ω h
        have hfω := hf ω h (J (C ω))
        have hW := lt_of_lt_of_le (mul_pos hyω hfω) (hlow (C ω) (D ω))
        have := Real.log_le_log hW (hup ω h)
        rw [Real.log_mul (by positivity) (by positivity), Real.log_exp,
          Real.log_mul hyω.ne' hfω.ne'] at this
        have := mul_le_mul_of_nonneg_left this h.le
        linarith
    rw [sum_add_distrib, sum_add_distrib, hν.2] at h
    linarith
  have s2 : ∑ ω, ν ω * log (y (C ω)) ≤ ∑ ω, ν ω *
      log (classSum ν (fun ω => J (C ω)) (fun ω => y (C ω)) (J (C ω)) /
        law ν (fun ω => J (C ω)) (J (C ω))) := by
    rw [sum_fibers hν.1 (fun ω => J (C ω)), sum_mul_comp hν.1 (fun ω => J (C ω)) (fun t =>
      log (classSum ν (fun ω => J (C ω)) (fun ω => y (C ω)) t / law ν (fun ω => J (C ω)) t))]
    exact sum_le_sum fun t _ => sum_log_le_fiber hν _ (fun ω => y (C ω)) hy t
  have s3 : ∑ ω, ν ω * log (f (J (C ω)) (D ω)) ≤ ∑ ω, ν ω *
      log (classSum ν (fun ω => J (C ω)) (fun ω' => f (J (C ω)) (D ω')) (J (C ω)) /
        law ν (fun ω => J (C ω)) (J (C ω))) := by
    rw [sum_fibers hν.1 (fun ω => J (C ω)), sum_mul_comp hν.1 (fun ω => J (C ω)) (fun t =>
      log (classSum ν (fun ω => J (C ω)) (fun ω' => f t (D ω')) t /
        law ν (fun ω => J (C ω)) t))]
    refine sum_le_sum fun t _ => le_of_eq_of_le (sum_congr rfl fun ω _ => ?_)
      (sum_log_le_fiber hν _ (fun ω => f t (D ω)) (fun ω h => hf ω h t) t)
    split_ifs with h
    · rw [h]
    · rfl
  set G : ℤ → ℝ := fun t => classSum ν (fun ω => J (C ω)) (fun ω => y (C ω)) t *
    classSum ν (fun ω => J (C ω)) (fun ω' => f t (D ω')) t with hG
  have s4 : ∑ ω, ν ω * log (classSum ν (fun ω => J (C ω)) (fun ω => y (C ω)) (J (C ω)) /
        law ν (fun ω => J (C ω)) (J (C ω))) +
      ∑ ω, ν ω * log (classSum ν (fun ω => J (C ω)) (fun ω' => f (J (C ω)) (D ω')) (J (C ω)) /
        law ν (fun ω => J (C ω)) (J (C ω))) =
      ∑ ω, ν ω * log (G (J (C ω)) / law ν (fun ω => J (C ω)) (J (C ω))) +
        entropy ν (fun ω => J (C ω)) := by
    rw [entropy_eq hν.1, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun ω _ => ?_
    rcases (hν.1 ω).eq_or_lt with h | h
    · rw [← h]
      ring
    · have h1 := hYpos ω h
      have h2 := hFpos ω h
      have h3 := hp ω h
      simp only [hG]
      rw [Real.log_div h1.ne' h3.ne', Real.log_div h2.ne' h3.ne',
        Real.log_div (by positivity) h3.ne', Real.log_mul h1.ne' h2.ne']
      ring
  have s5 := sum_mul_log_le_log hν (fun ω => G (J (C ω)) / law ν (fun ω => J (C ω)) (J (C ω)))
    fun ω h => by
      have := hYpos ω h
      have := hFpos ω h
      have := hp ω h
      simp only [hG]
      positivity
  rw [sum_mul_div_law hν.1 (fun ω => J (C ω)) G] at s5
  have hY : ∀ t, classSum ν (fun ω => J (C ω)) (fun ω => y (C ω)) t =
      ∑ c ∈ supportImage ν C, law ν C c * (if J c = t then y c else 0) := by
    intro t
    rw [← sum_mul_comp hν.1 C (fun c => if J c = t then y c else 0), classSum]
    refine sum_congr rfl fun ω _ => ?_
    split_ifs <;> simp_all
  have hF : ∀ t, classSum ν (fun ω => J (C ω)) (fun ω' => f t (D ω')) t ≤
      ∑ d ∈ supportImage ν D, law ν D d * f t d := by
    intro t
    rw [← sum_mul_comp hν.1 D (fun d => f t d), classSum]
    refine sum_le_sum fun ω _ => ?_
    split_ifs
    · exact le_refl _
    · exact mul_nonneg (hν.1 ω) (hf0 _ _)
  set T := supportImage ν (fun ω => J (C ω))
  have s6 : ∑ t ∈ T, G t ≤
      ∑ c ∈ supportImage ν C, ∑ d ∈ supportImage ν D, law ν C c * law ν D d * W c d := by
    set Hd : ℤ → ℝ := fun t => ∑ d ∈ supportImage ν D, law ν D d * f t d
    have hHd : ∀ t, 0 ≤ Hd t := fun t => sum_nonneg fun d _ =>
      mul_nonneg (law_nonneg hν.1 _ _) (hf0 _ _)
    calc ∑ t ∈ T, G t
        ≤ ∑ t ∈ T, (∑ c ∈ supportImage ν C, law ν C c * (if J c = t then y c else 0)) * Hd t := by
          refine sum_le_sum fun t _ => ?_
          simp only [hG]
          rw [hY t]
          refine mul_le_mul_of_nonneg_left (hF t) (sum_nonneg fun c _ => ?_)
          exact mul_nonneg (law_nonneg hν.1 _ _) (by split_ifs <;> simp [hy0 c])
      _ = ∑ c ∈ supportImage ν C, ∑ t ∈ T, (if J c = t then law ν C c * y c * Hd t else 0) := by
          simp only [sum_mul]
          rw [sum_comm]
          refine sum_congr rfl fun c _ => sum_congr rfl fun t _ => ?_
          split_ifs <;> ring
      _ = ∑ c ∈ supportImage ν C, (if J c ∈ T then law ν C c * y c * Hd (J c) else 0) := by
          refine sum_congr rfl fun c _ => ?_
          rw [sum_ite_eq]
      _ ≤ ∑ c ∈ supportImage ν C, law ν C c * y c * Hd (J c) := by
          refine sum_le_sum fun c _ => ?_
          split_ifs
          · exact le_refl _
          · exact mul_nonneg (mul_nonneg (law_nonneg hν.1 _ _) (hy0 c)) (hHd _)
      _ ≤ _ := by
          refine sum_le_sum fun c _ => ?_
          simp only [Hd]
          rw [mul_sum]
          refine sum_le_sum fun d _ => ?_
          have := hlow c d
          have h1 := law_nonneg hν.1 C c
          have h2 := law_nonneg hν.1 D d
          have h3 := mul_nonneg h1 h2
          nlinarith
  have hpos : 0 < ∑ t ∈ T, G t := by
    obtain ⟨ω, hω⟩ := exists_pos_of_isLaw hν
    refine sum_pos' (fun t ht => ?_) ⟨J (C ω), mem_supportImage.2 ⟨ω, hω, rfl⟩, ?_⟩
    · obtain ⟨ω', hω', rfl⟩ := mem_supportImage.1 ht
      exact (mul_pos (hYpos ω' hω') (hFpos ω' hω')).le
    · exact mul_pos (hYpos ω hω) (hFpos ω hω)
  have s7 := Real.log_le_log hpos s6
  linarith

end B0184
