module

public import B0165.Information.Basic

@[expose] public section

namespace B0165

open Finset Real Classical

noncomputable section

variable {Ω S T W : Type} [Fintype Ω]

def pairDensity (μ : Ω → ℝ) (f : Ω → S) (g : Ω → T) (s : S) (t : T) : ℝ :=
  log (law μ (fun ω => (f ω, g ω)) (s, t)) - log (law μ f s) - log (law μ g t)

def condDensity (μ : Ω → ℝ) (f : Ω → S) (g : Ω → T) (h : Ω → W) (s : S) (t : T) (w : W) : ℝ :=
  log (law μ (fun ω => (f ω, g ω, h ω)) (s, t, w)) + log (law μ h w) -
    log (law μ (fun ω => (f ω, h ω)) (s, w)) - log (law μ (fun ω => (g ω, h ω)) (t, w))

theorem law_eq_law_of_iff (μ : Ω → ℝ) {f : Ω → S} {g : Ω → T} {s : S} {t : T}
    (h : ∀ ω, f ω = s ↔ g ω = t) : law μ f s = law μ g t := by
  unfold law
  congr 1
  ext ω
  simp only [mem_filter, mem_univ, true_and, h ω]

theorem law_swap (μ : Ω → ℝ) (f : Ω → S) (g : Ω → T) (s : S) (t : T) :
    law μ (fun ω => (g ω, f ω)) (t, s) = law μ (fun ω => (f ω, g ω)) (s, t) :=
  law_eq_law_of_iff μ fun ω => by
    simp only [Prod.mk.injEq]
    tauto

theorem law_triple_swap (μ : Ω → ℝ) (f : Ω → S) (g : Ω → T) (h : Ω → W) (s : S) (t : T)
    (w : W) : law μ (fun ω => (g ω, f ω, h ω)) (t, s, w) =
      law μ (fun ω => (f ω, g ω, h ω)) (s, t, w) :=
  law_eq_law_of_iff μ fun ω => by
    simp only [Prod.mk.injEq]
    tauto

theorem pairDensity_comm (μ : Ω → ℝ) (f : Ω → S) (g : Ω → T) (s : S) (t : T) :
    pairDensity μ g f t s = pairDensity μ f g s t := by
  unfold pairDensity
  rw [law_swap]
  ring

theorem condDensity_comm (μ : Ω → ℝ) (f : Ω → S) (g : Ω → T) (h : Ω → W) (s : S) (t : T)
    (w : W) : condDensity μ g f h t s w = condDensity μ f g h s t w := by
  unfold condDensity
  rw [law_triple_swap]
  ring

theorem mutualInfo_eq_sum_pairDensity {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → S)
    (g : Ω → T) : mutualInfo μ f g = ∑ ω, μ ω * pairDensity μ f g (f ω) (g ω) := by
  rw [mutualInfo_eq hμ]
  refine sum_congr rfl fun ω _ => ?_
  rcases (hμ ω).eq_or_lt with h0 | h0
  · simp [← h0]
  · have h1 := law_pos hμ f h0
    have h2 := law_pos hμ g h0
    have h3 : 0 < law μ (fun ω => (f ω, g ω)) (f ω, g ω) := law_pos hμ (fun ω => (f ω, g ω)) h0
    rw [pairDensity, Real.log_div h3.ne' (by positivity), Real.log_mul h1.ne' h2.ne']
    ring

theorem condMutualInfo_eq_sum_condDensity {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → S)
    (g : Ω → T) (h : Ω → W) :
    condMutualInfo μ f g h = ∑ ω, μ ω * condDensity μ f g h (f ω) (g ω) (h ω) := by
  rw [condMutualInfo_eq hμ]
  refine sum_congr rfl fun ω _ => ?_
  rcases (hμ ω).eq_or_lt with h0 | h0
  · simp [← h0]
  · have h1 : 0 < law μ (fun ω => (f ω, g ω, h ω)) (f ω, g ω, h ω) := law_pos hμ _ h0
    have h2 := law_pos hμ h h0
    have h3 : 0 < law μ (fun ω => (f ω, h ω)) (f ω, h ω) := law_pos hμ _ h0
    have h4 : 0 < law μ (fun ω => (g ω, h ω)) (g ω, h ω) := law_pos hμ _ h0
    rw [condDensity, Real.log_div (by positivity) (by positivity), Real.log_mul h1.ne' h2.ne',
      Real.log_mul h3.ne' h4.ne']
    ring

theorem sum_mul_pair_ratio_le_one {μ : Ω → ℝ} (hμ : IsLaw μ) (f : Ω → S) (g : Ω → T) :
    ∑ ω, μ ω * (law μ f (f ω) * law μ g (g ω) / law μ (fun ω => (f ω, g ω)) (f ω, g ω)) ≤ 1 := by
  have h := sum_mul_div_law hμ.1 (fun ω => (f ω, g ω)) (fun p => law μ f p.1 * law μ g p.2)
  simp only at h ⊢
  rw [h]
  calc ∑ p ∈ supportImage μ (fun ω => (f ω, g ω)), law μ f p.1 * law μ g p.2
      ≤ ∑ p ∈ supportImage μ f ×ˢ supportImage μ g, law μ f p.1 * law μ g p.2 := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ =>
          mul_nonneg (law_nonneg hμ.1 _ _) (law_nonneg hμ.1 _ _)
        intro p hp
        obtain ⟨ω, hω, rfl⟩ := mem_supportImage.1 hp
        exact mem_product.2 ⟨mem_supportImage.2 ⟨ω, hω, rfl⟩, mem_supportImage.2 ⟨ω, hω, rfl⟩⟩
    _ = 1 := by rw [sum_product, ← sum_mul_sum, sum_law hμ, sum_law hμ, one_mul]

theorem sum_mul_cond_ratio_le_one {μ : Ω → ℝ} (hμ : IsLaw μ) (f : Ω → S) (g : Ω → T)
    (h : Ω → W) :
    ∑ ω, μ ω * (law μ (fun ω => (f ω, h ω)) (f ω, h ω) *
      law μ (fun ω => (g ω, h ω)) (g ω, h ω) /
      (law μ (fun ω => (f ω, g ω, h ω)) (f ω, g ω, h ω) * law μ h (h ω))) ≤ 1 := by
  have hs := sum_mul_div_law hμ.1 (fun ω => (f ω, g ω, h ω)) (fun p : S × T × W =>
    law μ (fun ω => (f ω, h ω)) (p.1, p.2.2) * law μ (fun ω => (g ω, h ω)) (p.2.1, p.2.2) /
      law μ h p.2.2)
  simp only at hs ⊢
  have e : ∑ ω, μ ω * (law μ (fun ω => (f ω, h ω)) (f ω, h ω) *
      law μ (fun ω => (g ω, h ω)) (g ω, h ω) /
      (law μ (fun ω => (f ω, g ω, h ω)) (f ω, g ω, h ω) * law μ h (h ω))) =
      ∑ ω, μ ω * (law μ (fun ω => (f ω, h ω)) (f ω, h ω) *
      law μ (fun ω => (g ω, h ω)) (g ω, h ω) / law μ h (h ω) /
      law μ (fun ω => (f ω, g ω, h ω)) (f ω, g ω, h ω)) :=
    sum_congr rfl fun ω _ => by ring
  rw [e, hs]
  calc ∑ p ∈ supportImage μ (fun ω => (f ω, g ω, h ω)),
        law μ (fun ω => (f ω, h ω)) (p.1, p.2.2) *
          law μ (fun ω => (g ω, h ω)) (p.2.1, p.2.2) / law μ h p.2.2
      ≤ ∑ p ∈ supportImage μ f ×ˢ (supportImage μ g ×ˢ supportImage μ h),
        law μ (fun ω => (f ω, h ω)) (p.1, p.2.2) *
          law μ (fun ω => (g ω, h ω)) (p.2.1, p.2.2) / law μ h p.2.2 := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ =>
          div_nonneg (mul_nonneg (law_nonneg hμ.1 _ _) (law_nonneg hμ.1 _ _))
            (law_nonneg hμ.1 _ _)
        intro p hp
        obtain ⟨ω, hω, rfl⟩ := mem_supportImage.1 hp
        exact mem_product.2 ⟨mem_supportImage.2 ⟨ω, hω, rfl⟩, mem_product.2
          ⟨mem_supportImage.2 ⟨ω, hω, rfl⟩, mem_supportImage.2 ⟨ω, hω, rfl⟩⟩⟩
    _ = ∑ q ∈ supportImage μ g ×ˢ supportImage μ h,
        law μ (fun ω => (g ω, h ω)) (q.1, q.2) := by
        rw [sum_product, sum_comm]
        refine sum_congr rfl fun q hq => ?_
        have hc := law_pos_of_mem hμ.1 (mem_product.1 hq).2
        dsimp only
        rw [← sum_div, ← sum_mul, sum_law_pair hμ.1 f h q.2, mul_div_cancel_left₀ _ hc.ne']
    _ = 1 := by
        rw [sum_product, sum_comm]
        dsimp only
        simp_rw [sum_law_pair hμ.1 g h]
        exact sum_law hμ h

theorem sum_filter_le_exp_of_ratio {μ : Ω → ℝ} (hμ : IsLaw μ) (D r : Ω → ℝ) (u : ℝ)
    (hr : ∀ ω, 0 ≤ r ω) (hD : ∀ ω, 0 < μ ω → exp (-D ω) = r ω)
    (hsum : ∑ ω, μ ω * r ω ≤ 1) :
    ∑ ω ∈ univ.filter (fun ω => D ω < -u), μ ω ≤ exp (-u) := by
  calc ∑ ω ∈ univ.filter (fun ω => D ω < -u), μ ω
      ≤ ∑ ω ∈ univ.filter (fun ω => D ω < -u), exp (-u) * (μ ω * r ω) := by
        refine sum_le_sum fun ω hω => ?_
        simp only [mem_filter, mem_univ, true_and] at hω
        rcases (hμ.1 ω).eq_or_lt with h0 | h0
        · rw [← h0]
          simp
        · have h1 : 1 ≤ exp (-u) * r ω := by
            rw [← hD ω h0, ← exp_add]
            exact one_le_exp (by linarith)
          nlinarith
    _ ≤ ∑ ω, exp (-u) * (μ ω * r ω) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω _ _ =>
          mul_nonneg (exp_pos _).le (mul_nonneg (hμ.1 ω) (hr ω))
    _ = exp (-u) * ∑ ω, μ ω * r ω := by rw [mul_sum]
    _ ≤ exp (-u) * 1 := mul_le_mul_of_nonneg_left hsum (exp_pos _).le
    _ = exp (-u) := mul_one _

theorem sum_pairDensity_lt_le {μ : Ω → ℝ} (hμ : IsLaw μ) (f : Ω → S) (g : Ω → T) (u : ℝ) :
    ∑ ω ∈ univ.filter (fun ω => pairDensity μ f g (f ω) (g ω) < -u), μ ω ≤ exp (-u) := by
  refine sum_filter_le_exp_of_ratio hμ (fun ω => pairDensity μ f g (f ω) (g ω))
    (fun ω => law μ f (f ω) * law μ g (g ω) / law μ (fun ω => (f ω, g ω)) (f ω, g ω)) u
    (fun ω => div_nonneg (mul_nonneg (law_nonneg hμ.1 _ _) (law_nonneg hμ.1 _ _))
      (law_nonneg hμ.1 _ _)) (fun ω h0 => ?_) (sum_mul_pair_ratio_le_one hμ f g)
  have h1 := law_pos hμ.1 f h0
  have h2 := law_pos hμ.1 g h0
  have h3 : 0 < law μ (fun ω => (f ω, g ω)) (f ω, g ω) := law_pos hμ.1 (fun ω => (f ω, g ω)) h0
  simp only [pairDensity]
  rw [show -(log (law μ (fun ω => (f ω, g ω)) (f ω, g ω)) - log (law μ f (f ω)) -
      log (law μ g (g ω))) = log (law μ f (f ω)) + log (law μ g (g ω)) -
      log (law μ (fun ω => (f ω, g ω)) (f ω, g ω)) by ring, exp_sub, exp_add, exp_log h1,
    exp_log h2, exp_log h3]

theorem sum_condDensity_lt_le {μ : Ω → ℝ} (hμ : IsLaw μ) (f : Ω → S) (g : Ω → T) (h : Ω → W)
    (u : ℝ) :
    ∑ ω ∈ univ.filter (fun ω => condDensity μ f g h (f ω) (g ω) (h ω) < -u), μ ω ≤
      exp (-u) := by
  refine sum_filter_le_exp_of_ratio hμ (fun ω => condDensity μ f g h (f ω) (g ω) (h ω))
    (fun ω => law μ (fun ω => (f ω, h ω)) (f ω, h ω) * law μ (fun ω => (g ω, h ω)) (g ω, h ω) /
      (law μ (fun ω => (f ω, g ω, h ω)) (f ω, g ω, h ω) * law μ h (h ω))) u
    (fun ω => div_nonneg (mul_nonneg (law_nonneg hμ.1 _ _) (law_nonneg hμ.1 _ _))
      (mul_nonneg (law_nonneg hμ.1 _ _) (law_nonneg hμ.1 _ _))) (fun ω h0 => ?_)
    (sum_mul_cond_ratio_le_one hμ f g h)
  have h1 : 0 < law μ (fun ω => (f ω, g ω, h ω)) (f ω, g ω, h ω) := law_pos hμ.1 _ h0
  have h2 := law_pos hμ.1 h h0
  have h3 : 0 < law μ (fun ω => (f ω, h ω)) (f ω, h ω) := law_pos hμ.1 _ h0
  have h4 : 0 < law μ (fun ω => (g ω, h ω)) (g ω, h ω) := law_pos hμ.1 _ h0
  simp only [condDensity]
  rw [show -(log (law μ (fun ω => (f ω, g ω, h ω)) (f ω, g ω, h ω)) + log (law μ h (h ω)) -
      log (law μ (fun ω => (f ω, h ω)) (f ω, h ω)) -
      log (law μ (fun ω => (g ω, h ω)) (g ω, h ω))) =
      log (law μ (fun ω => (f ω, h ω)) (f ω, h ω)) +
      log (law μ (fun ω => (g ω, h ω)) (g ω, h ω)) -
      (log (law μ (fun ω => (f ω, g ω, h ω)) (f ω, g ω, h ω)) + log (law μ h (h ω))) by ring,
    exp_sub, exp_add, exp_add, exp_log h1, exp_log h2, exp_log h3, exp_log h4]

end

end B0165
