module

public import B0154.Parity.Typical

@[expose] public section

namespace B0154

open Finset Real Classical

noncomputable section

variable {Ω S T W : Type} [Fintype Ω]

theorem sum_mul_congr_pos {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {F G : Ω → ℝ}
    (h : ∀ ω, 0 < μ ω → F ω = G ω) : ∑ ω, μ ω * F ω = ∑ ω, μ ω * G ω := by
  refine sum_congr rfl fun ω _ => ?_
  rcases (hμ ω).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, zero_mul]
  · rw [h ω h0]

theorem sum_mul_le_pos {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {F G : Ω → ℝ}
    (h : ∀ ω, 0 < μ ω → F ω ≤ G ω) : ∑ ω, μ ω * F ω ≤ ∑ ω, μ ω * G ω := by
  refine sum_le_sum fun ω _ => ?_
  rcases (hμ ω).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h ω h0) h0.le

theorem sum_mul_log_law {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → S) :
    ∑ ω, μ ω * log (law μ f (f ω)) = -entropy μ f := by
  rw [entropy_eq hμ, ← sum_neg_distrib]
  exact sum_congr rfl fun ω _ => by ring

def condInfoDensity (μ : Ω → ℝ) (f : Ω → S) (g : Ω → T) (h : Ω → W) (x : S) (y : T) (z : W) :
    ℝ :=
  log (law μ (fun ω => (f ω, g ω, h ω)) (x, y, z) * law μ h z /
    (law μ (fun ω => (f ω, h ω)) (x, z) * law μ (fun ω => (g ω, h ω)) (y, z)))

def condSelfInfo (μ : Ω → ℝ) (f : Ω → S) (g : Ω → T) (x : S) (y : T) : ℝ :=
  -log (law μ (fun ω => (f ω, g ω)) (x, y) / law μ g y)

theorem sum_mul_condInfoDensity {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → S) (g : Ω → T)
    (h : Ω → W) :
    ∑ ω, μ ω * condInfoDensity μ f g h (f ω) (g ω) (h ω) = condMutualInfo μ f g h :=
  (condMutualInfo_eq hμ f g h).symm

theorem sum_mul_condSelfInfo {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → S) (g : Ω → T) :
    ∑ ω, μ ω * condSelfInfo μ f g (f ω) (g ω) = condEntropy μ f g := by
  rw [condEntropy, entropy_eq hμ, entropy_eq hμ, ← sum_sub_distrib]
  refine sum_congr rfl fun ω _ => ?_
  rcases (hμ ω).eq_or_lt with h0 | hω
  · rw [← h0]
    ring
  · rw [condSelfInfo, log_div (law_pos hμ (fun ω => (f ω, g ω)) hω).ne' (law_pos hμ g hω).ne']
    ring

theorem condSelfInfo_nonneg {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → S) (g : Ω → T) (x : S)
    (y : T) : 0 ≤ condSelfInfo μ f g x y := by
  rw [condSelfInfo, neg_nonneg]
  refine log_nonpos (div_nonneg (law_nonneg hμ _ _) (law_nonneg hμ _ _)) ?_
  rcases (law_nonneg hμ g y).eq_or_lt with h0 | h0
  · rw [← h0, div_zero]
    exact zero_le_one
  · rw [div_le_one h0]
    exact law_le_law hμ fun ω h' => congrArg Prod.snd h'

theorem sum_sum_law_mul_law_div [Fintype S] [Fintype T] [Fintype W] {μ : Ω → ℝ}
    (hμ : IsLaw μ) (f : Ω → S) (g : Ω → T) (h : Ω → W) :
    ∑ t : S × T × W, law μ (fun ω => (f ω, h ω)) (t.1, t.2.2) *
      law μ (fun ω => (g ω, h ω)) (t.2.1, t.2.2) / law μ h t.2.2 = 1 := by
  have key : ∀ z, ∑ y, ∑ x, law μ (fun ω => (f ω, h ω)) (x, z) *
      law μ (fun ω => (g ω, h ω)) (y, z) / law μ h z = law μ h z := by
    intro z
    have hx := sum_law_pair_univ hμ.1 f h z
    have hy := sum_law_pair_univ hμ.1 g h z
    calc ∑ y, ∑ x, law μ (fun ω => (f ω, h ω)) (x, z) *
          law μ (fun ω => (g ω, h ω)) (y, z) / law μ h z =
          ∑ y, (∑ x, law μ (fun ω => (f ω, h ω)) (x, z)) *
            (law μ (fun ω => (g ω, h ω)) (y, z) / law μ h z) := by
          refine sum_congr rfl fun y _ => ?_
          rw [sum_mul]
          exact sum_congr rfl fun x _ => by ring
      _ = law μ h z * ((∑ y, law μ (fun ω => (g ω, h ω)) (y, z)) / law μ h z) := by
          rw [hx, ← mul_sum, sum_div]
      _ = law μ h z := by
          rw [hy]
          rcases eq_or_ne (law μ h z) 0 with h0 | h0
          · rw [h0, zero_mul]
          · field_simp
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  simp only
  rw [sum_congr rfl fun z _ => key z, sum_law_univ hμ h]

theorem sum_mul_max_neg_condInfoDensity_le [Fintype S] [Fintype T] [Fintype W] {μ : Ω → ℝ}
    (hμ : IsLaw μ) (f : Ω → S) (g : Ω → T) (h : Ω → W) :
    ∑ ω, μ ω * max (-condInfoDensity μ f g h (f ω) (g ω) (h ω)) 0 ≤ 1 := by
  set φ : S × T × W → ℝ := fun t => law μ (fun ω => (f ω, h ω)) (t.1, t.2.2) *
    law μ (fun ω => (g ω, h ω)) (t.2.1, t.2.2) / law μ h t.2.2 with hφ
  have hφ0 : ∀ t, 0 ≤ φ t := fun t =>
    div_nonneg (mul_nonneg (law_nonneg hμ.1 _ _) (law_nonneg hμ.1 _ _)) (law_nonneg hμ.1 _ _)
  have h1 : ∀ ω, μ ω * max (-condInfoDensity μ f g h (f ω) (g ω) (h ω)) 0 ≤
      μ ω * (φ (f ω, g ω, h ω) / law μ (fun ω => (f ω, g ω, h ω)) (f ω, g ω, h ω)) := by
    intro ω
    refine mul_le_mul_of_nonneg_left ?_ (hμ.1 ω)
    have e : -condInfoDensity μ f g h (f ω) (g ω) (h ω) =
        log (φ (f ω, g ω, h ω) / law μ (fun ω => (f ω, g ω, h ω)) (f ω, g ω, h ω)) := by
      simp only [condInfoDensity, φ]
      rw [← log_inv, inv_div, div_div, mul_comm (law μ h (h ω))]
    rw [e]
    exact max_log_le_self (div_nonneg (hφ0 _) (law_nonneg hμ.1 _ _))
  refine (sum_le_sum fun ω _ => h1 ω).trans ?_
  rw [sum_mul_div_law hμ.1 (fun ω => (f ω, g ω, h ω)) φ]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun t _ _ => hφ0 t).trans ?_
  rw [sum_sum_law_mul_law_div hμ f g h]

theorem sum_mul_max_condInfoDensity_le [Fintype S] [Fintype T] [Fintype W] {μ : Ω → ℝ}
    (hμ : IsLaw μ) (f : Ω → S) (g : Ω → T) (h : Ω → W) :
    ∑ ω, μ ω * max (condInfoDensity μ f g h (f ω) (g ω) (h ω)) 0 ≤
      condMutualInfo μ f g h + 1 := by
  have h1 := sum_mul_max_neg_condInfoDensity_le hμ f g h
  rw [← sum_mul_condInfoDensity hμ.1]
  simp_rw [max_zero_eq_add (condInfoDensity μ f g h _ _ _), mul_add]
  rw [sum_add_distrib]
  linarith

theorem sum_mul_ite_condInfoDensity_lt [Fintype S] [Fintype T] [Fintype W] {μ : Ω → ℝ}
    (hμ : IsLaw μ) (f : Ω → S) (g : Ω → T) (h : Ω → W) {M : ℝ} (hM : 0 < M) :
    ∑ ω, μ ω * (if M < condInfoDensity μ f g h (f ω) (g ω) (h ω) then 1 else 0) ≤
      (condMutualInfo μ f g h + 1) / M :=
  sum_mul_ite_lt_le hμ (fun ω => condInfoDensity μ f g h (f ω) (g ω) (h ω)) hM
    (sum_mul_max_condInfoDensity_le hμ f g h)

theorem sum_mul_ite_neg_condInfoDensity_lt [Fintype S] [Fintype T] [Fintype W] {μ : Ω → ℝ}
    (hμ : IsLaw μ) (f : Ω → S) (g : Ω → T) (h : Ω → W) {M : ℝ} (hM : 0 < M) :
    ∑ ω, μ ω * (if M < -condInfoDensity μ f g h (f ω) (g ω) (h ω) then 1 else 0) ≤ 1 / M :=
  sum_mul_ite_lt_le hμ (fun ω => -condInfoDensity μ f g h (f ω) (g ω) (h ω)) hM
    (sum_mul_max_neg_condInfoDensity_le hμ f g h)

end

end B0154
