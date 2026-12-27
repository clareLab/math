module

public import B0165.Statements.Main
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace B0165

open Finset Real Classical

noncomputable section

variable {Ω S T W : Type} [Fintype Ω]

def supportImage (μ : Ω → ℝ) (f : Ω → S) : Finset S := (univ.filter fun ω => 0 < μ ω).image f

theorem mem_supportImage {μ : Ω → ℝ} {f : Ω → S} {s : S} :
    s ∈ supportImage μ f ↔ ∃ ω, 0 < μ ω ∧ f ω = s := by
  simp [supportImage]

theorem law_nonneg {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → S) (s : S) : 0 ≤ law μ f s :=
  sum_nonneg fun ω _ => hμ ω

theorem law_le_one {μ : Ω → ℝ} (hμ : IsLaw μ) (f : Ω → S) (s : S) : law μ f s ≤ 1 := by
  rw [← hμ.2]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω _ _ => hμ.1 ω

theorem law_le_law {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {f : Ω → S} {g : Ω → T} {s : S} {t : T}
    (h : ∀ ω, f ω = s → g ω = t) : law μ f s ≤ law μ g t := by
  unfold law
  exact sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [mem_filter, mem_univ, true_and] at hω ⊢; exact h ω hω)
    fun ω _ _ => hμ ω

theorem law_eq_sum_pos {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → S) (s : S) :
    law μ f s = ∑ ω ∈ univ.filter (fun ω => f ω = s ∧ 0 < μ ω), μ ω := by
  unfold law
  symm
  apply sum_subset
  · intro ω hω
    simp only [mem_filter, mem_univ, true_and] at hω ⊢
    exact hω.1
  · intro ω hω hω'
    simp only [mem_filter, mem_univ, true_and, not_and, not_lt] at hω hω'
    exact le_antisymm (hω' hω) (hμ ω)

theorem law_pos {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → S) {ω : Ω} (hω : 0 < μ ω) :
    0 < law μ f (f ω) :=
  lt_of_lt_of_le hω (single_le_sum (f := μ) (fun i _ => hμ i) (by simp))

theorem law_pos_of_mem {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {f : Ω → S} {s : S}
    (hs : s ∈ supportImage μ f) : 0 < law μ f s := by
  obtain ⟨ω, hω, rfl⟩ := mem_supportImage.1 hs
  exact law_pos hμ f hω

theorem law_eq_zero_of_notMem {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {f : Ω → S} {s : S}
    (hs : s ∉ supportImage μ f) : law μ f s = 0 := by
  rw [law_eq_sum_pos hμ]
  apply sum_eq_zero
  intro ω hω
  simp only [mem_filter, mem_univ, true_and] at hω
  exact absurd (mem_supportImage.2 ⟨ω, hω.2, hω.1⟩) hs

theorem sum_eq_sum_pos {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (F : Ω → ℝ) :
    ∑ ω, μ ω * F ω = ∑ ω ∈ univ.filter (fun ω => 0 < μ ω), μ ω * F ω := by
  symm
  apply sum_subset (filter_subset _ _)
  intro ω _ hω
  simp only [mem_filter, mem_univ, true_and, not_lt] at hω
  rw [le_antisymm hω (hμ ω), zero_mul]

theorem sum_mul_comp {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → S) (φ : S → ℝ) :
    ∑ ω, μ ω * φ (f ω) = ∑ s ∈ supportImage μ f, law μ f s * φ s := by
  rw [sum_eq_sum_pos hμ, ← sum_fiberwise_of_maps_to (s := univ.filter fun ω => 0 < μ ω)
    (t := supportImage μ f) (g := f) (fun ω hω => mem_image_of_mem f hω)]
  refine sum_congr rfl fun s _ => ?_
  rw [law_eq_sum_pos hμ, sum_mul]
  refine sum_congr ?_ fun ω hω => ?_
  · ext ω
    simp only [mem_filter, mem_univ, true_and]
    tauto
  · simp only [mem_filter, mem_univ, true_and] at hω
    rw [hω.1]

theorem sum_law {μ : Ω → ℝ} (hμ : IsLaw μ) (f : Ω → S) :
    ∑ s ∈ supportImage μ f, law μ f s = 1 := by
  have h := sum_mul_comp hμ.1 f (fun _ => 1)
  simp only [mul_one] at h
  rw [← h, hμ.2]

theorem sum_mul_div_law {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → S) (φ : S → ℝ) :
    ∑ ω, μ ω * (φ (f ω) / law μ f (f ω)) = ∑ s ∈ supportImage μ f, φ s := by
  rw [sum_mul_comp hμ f (fun s => φ s / law μ f s)]
  refine sum_congr rfl fun s hs => ?_
  field_simp [(law_pos_of_mem hμ hs).ne']

theorem entropy_eq {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → S) :
    entropy μ f = ∑ ω, μ ω * -log (law μ f (f ω)) := by
  rw [sum_mul_comp hμ f (fun s => -log (law μ f s)), entropy]
  have e : ∀ s, law μ f s * -log (law μ f s) = negMulLog (law μ f s) := fun s => by
    rw [negMulLog]
    ring
  simp only [e]
  symm
  apply sum_subset
  · intro s hs
    obtain ⟨ω, -, rfl⟩ := mem_supportImage.1 hs
    exact mem_image_of_mem f (mem_univ ω)
  · intro s _ hs
    simp [law_eq_zero_of_notMem hμ hs]

theorem law_congr {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {f : Ω → S} {g : Ω → T}
    (h : ∀ ω ω', 0 < μ ω → 0 < μ ω' → (f ω = f ω' ↔ g ω = g ω')) {ω : Ω} (hω : 0 < μ ω) :
    law μ f (f ω) = law μ g (g ω) := by
  rw [law_eq_sum_pos hμ, law_eq_sum_pos hμ]
  refine sum_congr ?_ fun _ _ => rfl
  ext ω'
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(h ω' ω h2 hω).1 h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(h ω' ω h2 hω).2 h1, h2⟩

theorem entropy_congr {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {f : Ω → S} {g : Ω → T}
    (h : ∀ ω ω', 0 < μ ω → 0 < μ ω' → (f ω = f ω' ↔ g ω = g ω')) :
    entropy μ f = entropy μ g := by
  rw [entropy_eq hμ, entropy_eq hμ]
  refine sum_congr rfl fun ω _ => ?_
  rcases (hμ ω).eq_or_lt with h0 | h0
  · simp [← h0]
  · rw [law_congr hμ h h0]

theorem sum_mul_log_le (w F : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hF : ∀ ω, 0 < w ω → 0 < F ω) :
    ∑ ω, w ω * log (F ω) ≤ (∑ ω, w ω) * log ((∑ ω, w ω * F ω) / ∑ ω, w ω) := by
  set Wt := ∑ ω, w ω with hWt
  set St := ∑ ω, w ω * F ω with hSt
  have hwF : ∀ ω, 0 ≤ w ω * F ω := fun ω => by
    rcases (hw ω).eq_or_lt with h | h
    · rw [← h, zero_mul]
    · exact (mul_pos h (hF ω h)).le
  rcases (sum_nonneg fun ω _ => hw ω : 0 ≤ Wt).eq_or_lt with h0 | h0
  · have hz : ∀ ω, w ω = 0 := fun ω =>
      (sum_eq_zero_iff_of_nonneg fun ω _ => hw ω).1 h0.symm ω (mem_univ ω)
    rw [show Wt = 0 from h0.symm, zero_mul]
    simp [hz]
  · obtain ⟨ω₀, hω₀⟩ : ∃ ω, 0 < w ω := by
      by_contra hc
      simp only [not_exists, not_lt] at hc
      have : Wt ≤ 0 := sum_nonpos fun ω _ => hc ω
      linarith
    have hS : 0 < St := lt_of_lt_of_le (mul_pos hω₀ (hF ω₀ hω₀))
      (single_le_sum (fun ω _ => hwF ω) (mem_univ ω₀))
    have key : ∀ ω, w ω * log (F ω) ≤
        w ω * log (St / Wt) + w ω * F ω * (Wt / St) - w ω := by
      intro ω
      rcases (hw ω).eq_or_lt with h | h
      · rw [← h]
        simp
      · have hFω := hF ω h
        have h1 := Real.log_le_sub_one_of_pos (show 0 < F ω * (Wt / St) by positivity)
        rw [Real.log_mul hFω.ne' (by positivity), Real.log_div h0.ne' hS.ne'] at h1
        rw [Real.log_div hS.ne' h0.ne']
        nlinarith [mul_le_mul_of_nonneg_left h1 h.le]
    calc ∑ ω, w ω * log (F ω)
        ≤ ∑ ω, (w ω * log (St / Wt) + w ω * F ω * (Wt / St) - w ω) :=
          sum_le_sum fun ω _ => key ω
      _ = Wt * log (St / Wt) + St * (Wt / St) - Wt := by
          rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_mul]
      _ = Wt * log (St / Wt) := by
          rw [mul_div_assoc', mul_comm St Wt, mul_div_assoc, div_self hS.ne', mul_one]
          ring

theorem sum_mul_log_le_log {μ : Ω → ℝ} (hμ : IsLaw μ) (F : Ω → ℝ)
    (hF : ∀ ω, 0 < μ ω → 0 < F ω) : ∑ ω, μ ω * log (F ω) ≤ log (∑ ω, μ ω * F ω) := by
  have h := sum_mul_log_le μ F hμ.1 hF
  rwa [hμ.2, one_mul, div_one] at h

theorem entropy_nonneg {μ : Ω → ℝ} (hμ : IsLaw μ) (f : Ω → S) : 0 ≤ entropy μ f :=
  sum_nonneg fun _ _ => negMulLog_nonneg (law_nonneg hμ.1 _ _) (law_le_one hμ _ _)

theorem entropy_le_log_card {μ : Ω → ℝ} (hμ : IsLaw μ) (f : Ω → S) :
    entropy μ f ≤ log (supportImage μ f).card := by
  rw [entropy_eq hμ.1]
  have e : ∀ ω, μ ω * -log (law μ f (f ω)) = μ ω * log (1 / law μ f (f ω)) := by
    intro ω
    rw [one_div, Real.log_inv]
  simp only [e]
  have h := sum_mul_div_law hμ.1 f (fun _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  rw [← h]
  exact sum_mul_log_le_log hμ _ fun ω hω => by
    have := law_pos hμ.1 f hω
    positivity

theorem condEntropy_nonneg {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → S) (g : Ω → T) :
    0 ≤ condEntropy μ f g := by
  unfold condEntropy
  rw [entropy_eq hμ, entropy_eq hμ, sub_nonneg]
  refine sum_le_sum fun ω _ => ?_
  rcases (hμ ω).eq_or_lt with h | h
  · simp [← h]
  · refine mul_le_mul_of_nonneg_left ?_ (hμ ω)
    rw [neg_le_neg_iff]
    exact Real.log_le_log (law_pos hμ _ h) (law_le_law hμ fun ω' h' => by
      simp only [Prod.mk.injEq] at h'
      exact h'.2)

theorem sum_law_pair {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → S) (h : Ω → W) (c : W) :
    ∑ a ∈ supportImage μ f, law μ (fun ω => (f ω, h ω)) (a, c) = law μ h c := by
  simp_rw [law_eq_sum_pos hμ]
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun ω => h ω = c ∧ 0 < μ ω)
    (t := supportImage μ f) (g := f) ?_]
  · refine sum_congr rfl fun a _ => sum_congr ?_ fun _ _ => rfl
    ext ω
    simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]
    tauto
  · intro ω hω
    simp only [mem_filter, mem_univ, true_and] at hω
    exact mem_supportImage.2 ⟨ω, hω.2, rfl⟩

theorem sum_law_pair' {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → S) (h : Ω → W) (c : W) :
    ∑ a ∈ supportImage μ f, law μ (fun ω => (h ω, f ω)) (c, a) = law μ h c := by
  rw [← sum_law_pair hμ f h c]
  refine sum_congr rfl fun a _ => ?_
  rw [law_eq_sum_pos hμ, law_eq_sum_pos hμ]
  refine sum_congr ?_ fun _ _ => rfl
  ext ω
  simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]
  tauto

theorem mutualInfo_eq {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → S) (g : Ω → T) :
    mutualInfo μ f g = ∑ ω, μ ω * log (law μ (fun ω => (f ω, g ω)) (f ω, g ω) /
      (law μ f (f ω) * law μ g (g ω))) := by
  rw [mutualInfo, entropy_eq hμ, entropy_eq hμ, entropy_eq hμ, ← sum_add_distrib,
    ← sum_sub_distrib]
  refine sum_congr rfl fun ω _ => ?_
  rcases (hμ ω).eq_or_lt with h | h
  · simp [← h]
  · have h1 := law_pos hμ f h
    have h2 := law_pos hμ g h
    have h3 : 0 < law μ (fun ω => (f ω, g ω)) (f ω, g ω) := law_pos hμ (fun ω => (f ω, g ω)) h
    rw [Real.log_div h3.ne' (by positivity), Real.log_mul h1.ne' h2.ne']
    ring

theorem log_div_rev (x y : ℝ) : log (x / y) = -log (y / x) := by
  rw [← Real.log_inv, inv_div]

omit [Fintype Ω] in
theorem mul_nonneg_of_pos_imp {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {F : Ω → ℝ}
    (hF : ∀ ω, 0 < μ ω → 0 ≤ F ω) (ω : Ω) : 0 ≤ μ ω * F ω := by
  rcases (hμ ω).eq_or_lt with h | h
  · rw [← h, zero_mul]
  · exact mul_nonneg h.le (hF ω h)

theorem sum_mul_log_div_nonneg {μ : Ω → ℝ} (hμ : IsLaw μ) (A B : Ω → ℝ)
    (hA : ∀ ω, 0 < μ ω → 0 < A ω) (hB : ∀ ω, 0 < μ ω → 0 < B ω)
    (h : ∑ ω, μ ω * (B ω / A ω) ≤ 1) : 0 ≤ ∑ ω, μ ω * log (A ω / B ω) := by
  have e : ∑ ω, μ ω * log (A ω / B ω) = -∑ ω, μ ω * log (B ω / A ω) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun ω _ => ?_
    rw [log_div_rev]
    ring
  rw [e, neg_nonneg]
  refine (sum_mul_log_le_log hμ _ fun ω hω => div_pos (hB ω hω) (hA ω hω)).trans
    (Real.log_nonpos ?_ h)
  exact sum_nonneg fun ω _ => mul_nonneg_of_pos_imp hμ.1
    (fun ω hω => (div_pos (hB ω hω) (hA ω hω)).le) ω

theorem mutualInfo_nonneg {μ : Ω → ℝ} (hμ : IsLaw μ) (f : Ω → S) (g : Ω → T) :
    0 ≤ mutualInfo μ f g := by
  rw [mutualInfo_eq hμ.1]
  refine sum_mul_log_div_nonneg hμ (fun ω => law μ (fun ω => (f ω, g ω)) (f ω, g ω))
    (fun ω => law μ f (f ω) * law μ g (g ω)) (fun ω h => law_pos hμ.1 (fun ω => (f ω, g ω)) h)
    (fun ω h => mul_pos (law_pos hμ.1 f h) (law_pos hμ.1 g h)) ?_
  · have h := sum_mul_div_law hμ.1 (fun ω => (f ω, g ω))
      (fun p => law μ f p.1 * law μ g p.2)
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

theorem condMutualInfo_eq {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → S) (g : Ω → T)
    (h : Ω → W) : condMutualInfo μ f g h = ∑ ω, μ ω *
      log (law μ (fun ω => (f ω, g ω, h ω)) (f ω, g ω, h ω) * law μ h (h ω) /
        (law μ (fun ω => (f ω, h ω)) (f ω, h ω) * law μ (fun ω => (g ω, h ω)) (g ω, h ω))) := by
  rw [condMutualInfo, entropy_eq hμ, entropy_eq hμ, entropy_eq hμ, entropy_eq hμ,
    ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun ω _ => ?_
  rcases (hμ ω).eq_or_lt with h0 | h0
  · simp [← h0]
  · have h1 : 0 < law μ (fun ω => (f ω, g ω, h ω)) (f ω, g ω, h ω) := law_pos hμ _ h0
    have h2 := law_pos hμ h h0
    have h3 : 0 < law μ (fun ω => (f ω, h ω)) (f ω, h ω) := law_pos hμ _ h0
    have h4 : 0 < law μ (fun ω => (g ω, h ω)) (g ω, h ω) := law_pos hμ _ h0
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul h1.ne' h2.ne',
      Real.log_mul h3.ne' h4.ne']
    ring

theorem condMutualInfo_nonneg {μ : Ω → ℝ} (hμ : IsLaw μ) (f : Ω → S) (g : Ω → T)
    (h : Ω → W) : 0 ≤ condMutualInfo μ f g h := by
  rw [condMutualInfo_eq hμ.1]
  refine sum_mul_log_div_nonneg hμ
    (fun ω => law μ (fun ω => (f ω, g ω, h ω)) (f ω, g ω, h ω) * law μ h (h ω))
    (fun ω => law μ (fun ω => (f ω, h ω)) (f ω, h ω) * law μ (fun ω => (g ω, h ω)) (g ω, h ω))
    (fun ω h0 => mul_pos (law_pos hμ.1 (fun ω => (f ω, g ω, h ω)) h0) (law_pos hμ.1 h h0))
    (fun ω h0 => mul_pos (law_pos hμ.1 (fun ω => (f ω, h ω)) h0)
      (law_pos hμ.1 (fun ω => (g ω, h ω)) h0)) ?_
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

end

end B0165
