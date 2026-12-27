module

public import B0154.General.Density

@[expose] public section

namespace B0154

open Finset Real Classical

noncomputable section

variable {Ω S₁ S₂ S₃ S₄ : Type} [Fintype Ω] [Fintype S₁] [Fintype S₂] [Fintype S₃] [Fintype S₄]

def condIndepLaw (μ : Ω → ℝ) (U : Ω → S₁) (A : Ω → S₃) (B : Ω → S₄) (a : S₃) (b : S₄) : ℝ :=
  ∑ u, law μ (fun ω => (A ω, U ω)) (a, u) * law μ (fun ω => (B ω, U ω)) (b, u) / law μ U u

def posteriorLogRatio (μ : Ω → ℝ) (U : Ω → S₁) (V : Ω → S₂) (A : Ω → S₃) (B : Ω → S₄)
    (u : S₁) (v : S₂) (a : S₃) (b : S₄) : ℝ :=
  log (law μ (fun ω => (A ω, U ω)) (a, u) * law μ (fun ω => (B ω, U ω)) (b, u) * law μ V v /
    (law μ U u * condIndepLaw μ U A B a b * law μ (fun ω => (U ω, V ω)) (u, v)))

def jointLogRatio (μ : Ω → ℝ) (U : Ω → S₁) (V : Ω → S₂) (A : Ω → S₃) (B : Ω → S₄)
    (u : S₁) (v : S₂) (a : S₃) (b : S₄) : ℝ :=
  log (law μ (fun ω => (U ω, V ω, A ω, B ω)) (u, v, a, b) * law μ V v * law μ V v /
    (law μ (fun ω => (U ω, V ω)) (u, v) * law μ (fun ω => (A ω, V ω)) (a, v) *
      law μ (fun ω => (B ω, V ω)) (b, v)))

variable (μ : Ω → ℝ) (U : Ω → S₁) (V : Ω → S₂) (A : Ω → S₃) (B : Ω → S₄)

omit [Fintype S₃] [Fintype S₄] in
theorem condIndepLaw_nonneg (hμ : ∀ ω, 0 ≤ μ ω) (a : S₃) (b : S₄) :
    0 ≤ condIndepLaw μ U A B a b :=
  sum_nonneg fun _ _ =>
    div_nonneg (mul_nonneg (law_nonneg hμ _ _) (law_nonneg hμ _ _)) (law_nonneg hμ _ _)

omit [Fintype S₃] [Fintype S₄] in
theorem le_condIndepLaw (hμ : ∀ ω, 0 ≤ μ ω) (u : S₁) (a : S₃) (b : S₄) :
    law μ (fun ω => (A ω, U ω)) (a, u) * law μ (fun ω => (B ω, U ω)) (b, u) / law μ U u ≤
      condIndepLaw μ U A B a b :=
  single_le_sum (f := fun u => law μ (fun ω => (A ω, U ω)) (a, u) *
      law μ (fun ω => (B ω, U ω)) (b, u) / law μ U u)
    (fun _ _ => div_nonneg (mul_nonneg (law_nonneg hμ _ _) (law_nonneg hμ _ _))
      (law_nonneg hμ _ _)) (mem_univ u)

theorem sum_condIndepLaw (hμ : IsLaw μ) :
    ∑ t : S₃ × S₄, condIndepLaw μ U A B t.1 t.2 = 1 := by
  simp only [condIndepLaw]
  rw [sum_comm]
  have key : ∀ u, ∑ t : S₃ × S₄, law μ (fun ω => (A ω, U ω)) (t.1, u) *
      law μ (fun ω => (B ω, U ω)) (t.2, u) / law μ U u = law μ U u := by
    intro u
    rw [Fintype.sum_prod_type]
    simp only
    have ha := sum_law_pair_univ hμ.1 A U u
    have hb := sum_law_pair_univ hμ.1 B U u
    calc ∑ a, ∑ b, law μ (fun ω => (A ω, U ω)) (a, u) *
          law μ (fun ω => (B ω, U ω)) (b, u) / law μ U u =
          ∑ a, law μ (fun ω => (A ω, U ω)) (a, u) *
            ((∑ b, law μ (fun ω => (B ω, U ω)) (b, u)) / law μ U u) := by
          refine sum_congr rfl fun a _ => ?_
          rw [sum_div, mul_sum]
          exact sum_congr rfl fun b _ => by ring
      _ = law μ U u := by
          rw [← sum_mul, ha, hb]
          rcases eq_or_ne (law μ U u) 0 with h0 | h0
          · rw [h0, zero_mul]
          · field_simp
  rw [sum_congr rfl fun u _ => key u, sum_law_univ hμ U]

omit [Fintype S₃] [Fintype S₄] in
theorem condIndepLaw_pos (hμ : ∀ ω, 0 ≤ μ ω) {ω : Ω} (hω : 0 < μ ω) :
    0 < condIndepLaw μ U A B (A ω) (B ω) :=
  lt_of_lt_of_le (div_pos (mul_pos (law_pos hμ (fun ω => (A ω, U ω)) hω)
    (law_pos hμ (fun ω => (B ω, U ω)) hω)) (law_pos hμ U hω))
    (le_condIndepLaw μ U A B hμ (U ω) (A ω) (B ω))

theorem sum_mul_log_condIndepLaw_le (hμ : IsLaw μ) :
    ∑ ω, μ ω * log (condIndepLaw μ U A B (A ω) (B ω)) ≤ -entropy μ (fun ω => (A ω, B ω)) := by
  have hAB := sum_mul_log_law hμ.1 (fun ω => (A ω, B ω))
  have hsplit : ∑ ω, μ ω * log (condIndepLaw μ U A B (A ω) (B ω)) =
      ∑ ω, μ ω * log (condIndepLaw μ U A B (A ω) (B ω) /
        law μ (fun ω => (A ω, B ω)) (A ω, B ω)) +
      ∑ ω, μ ω * log (law μ (fun ω => (A ω, B ω)) (A ω, B ω)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun ω _ => ?_
    rcases (hμ.1 ω).eq_or_lt with h0 | hω
    · rw [← h0]
      ring
    · rw [← mul_add, log_div (condIndepLaw_pos μ U A B hμ.1 hω).ne'
        (law_pos hμ.1 (fun ω => (A ω, B ω)) hω).ne', sub_add_cancel]
  have hJ := sum_mul_log_le_log hμ (fun ω => condIndepLaw μ U A B (A ω) (B ω) /
      law μ (fun ω => (A ω, B ω)) (A ω, B ω))
    fun ω hω => div_pos (condIndepLaw_pos μ U A B hμ.1 hω)
      (law_pos hμ.1 (fun ω => (A ω, B ω)) hω)
  have hS : ∑ ω, μ ω * (condIndepLaw μ U A B (A ω) (B ω) /
      law μ (fun ω => (A ω, B ω)) (A ω, B ω)) ≤ 1 := by
    have e := sum_mul_div_law hμ.1 (fun ω => (A ω, B ω))
      (fun t => condIndepLaw μ U A B t.1 t.2)
    simp only at e
    rw [e, ← sum_condIndepLaw μ U A B hμ]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun t _ _ => condIndepLaw_nonneg μ U A B hμ.1 t.1 t.2
  have hS0 : 0 ≤ ∑ ω, μ ω * (condIndepLaw μ U A B (A ω) (B ω) /
      law μ (fun ω => (A ω, B ω)) (A ω, B ω)) :=
    sum_nonneg fun ω _ => mul_nonneg (hμ.1 ω)
      (div_nonneg (condIndepLaw_nonneg μ U A B hμ.1 _ _) (law_nonneg hμ.1 _ _))
  have hlog := log_nonpos hS0 hS
  linarith

theorem entropy_pair_comm (hμ : ∀ ω, 0 ≤ μ ω) {S T : Type} (f : Ω → S) (g : Ω → T) :
    entropy μ (fun ω => (f ω, g ω)) = entropy μ (fun ω => (g ω, f ω)) :=
  entropy_congr hμ fun ω ω' _ _ => by simp only [Prod.mk.injEq]; exact and_comm

theorem entropy_triple_swap (hμ : ∀ ω, 0 ≤ μ ω) {S T R : Type} (f : Ω → S) (g : Ω → T)
    (h : Ω → R) :
    entropy μ (fun ω => (f ω, g ω, h ω)) = entropy μ (fun ω => (f ω, h ω, g ω)) :=
  entropy_congr hμ fun ω ω' _ _ => by simp only [Prod.mk.injEq]; tauto

theorem entropy_triple_rotate (hμ : ∀ ω, 0 ≤ μ ω) {S T R : Type} (f : Ω → S) (g : Ω → T)
    (h : Ω → R) :
    entropy μ (fun ω => (f ω, g ω, h ω)) = entropy μ (fun ω => (h ω, f ω, g ω)) :=
  entropy_congr hμ fun ω ω' _ _ => by simp only [Prod.mk.injEq]; tauto

set_option maxHeartbeats 1000000 in
omit [Fintype S₂] in
theorem ingletonDeficit_add_le_sum_mul_posteriorLogRatio (hμ : IsLaw μ) :
    ingletonDeficit μ U V A B + condMutualInfo μ U A V + condMutualInfo μ U B V ≤
      ∑ ω, μ ω * posteriorLogRatio μ U V A B (U ω) (V ω) (A ω) (B ω) := by
  have h1 : ∑ ω, μ ω * posteriorLogRatio μ U V A B (U ω) (V ω) (A ω) (B ω) =
      ∑ ω, μ ω * log (law μ (fun ω => (A ω, U ω)) (A ω, U ω)) +
      ∑ ω, μ ω * log (law μ (fun ω => (B ω, U ω)) (B ω, U ω)) +
      ∑ ω, μ ω * log (law μ V (V ω)) - ∑ ω, μ ω * log (law μ U (U ω)) -
      ∑ ω, μ ω * log (condIndepLaw μ U A B (A ω) (B ω)) -
      ∑ ω, μ ω * log (law μ (fun ω => (U ω, V ω)) (U ω, V ω)) := by
    simp only [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun ω _ => ?_
    rcases (hμ.1 ω).eq_or_lt with h0 | hω
    · rw [← h0]
      ring
    · have ha := law_pos hμ.1 (fun ω => (A ω, U ω)) hω
      have hb := law_pos hμ.1 (fun ω => (B ω, U ω)) hω
      have hv := law_pos hμ.1 V hω
      have hu := law_pos hμ.1 U hω
      have hq := condIndepLaw_pos μ U A B hμ.1 hω
      have huv := law_pos hμ.1 (fun ω => (U ω, V ω)) hω
      rw [posteriorLogRatio, log_div (mul_pos (mul_pos ha hb) hv).ne'
        (mul_pos (mul_pos hu hq) huv).ne', log_mul (mul_pos ha hb).ne' hv.ne',
        log_mul ha.ne' hb.ne', log_mul (mul_pos hu hq).ne' huv.ne', log_mul hu.ne' hq.ne']
      ring
  have hAU := sum_mul_log_law hμ.1 (fun ω => (A ω, U ω))
  have hBU := sum_mul_log_law hμ.1 (fun ω => (B ω, U ω))
  have hV := sum_mul_log_law hμ.1 V
  have hU := sum_mul_log_law hμ.1 U
  have hUV := sum_mul_log_law hμ.1 (fun ω => (U ω, V ω))
  have hQ := sum_mul_log_condIndepLaw_le μ U A B hμ
  have c1 := entropy_pair_comm μ hμ.1 A U
  have c2 := entropy_pair_comm μ hμ.1 B U
  have c3 := entropy_pair_comm μ hμ.1 A V
  have c4 := entropy_pair_comm μ hμ.1 B V
  have c5 := entropy_triple_swap μ hμ.1 U A V
  have c6 := entropy_triple_swap μ hμ.1 U B V
  rw [h1]
  unfold ingletonDeficit mutualInfo condMutualInfo
  linarith

omit [Fintype S₂] [Fintype S₃] [Fintype S₄] in
theorem posteriorLogRatio_le_condSelfInfo (hμ : ∀ ω, 0 ≤ μ ω) {ω : Ω} (hω : 0 < μ ω) :
    posteriorLogRatio μ U V A B (U ω) (V ω) (A ω) (B ω) ≤ condSelfInfo μ U V (U ω) (V ω) := by
  have ha := law_pos hμ (fun ω => (A ω, U ω)) hω
  have hb := law_pos hμ (fun ω => (B ω, U ω)) hω
  have hv := law_pos hμ V hω
  have hu := law_pos hμ U hω
  have hq := condIndepLaw_pos μ U A B hμ hω
  have huv := law_pos hμ (fun ω => (U ω, V ω)) hω
  have key := le_condIndepLaw μ U A B hμ (U ω) (A ω) (B ω)
  rw [div_le_iff₀ hu] at key
  rw [posteriorLogRatio, condSelfInfo, ← log_div_rev]
  refine log_le_log (div_pos (mul_pos (mul_pos ha hb) hv) (mul_pos (mul_pos hu hq) huv)) ?_
  rw [div_le_div_iff₀ (mul_pos (mul_pos hu hq) huv) huv]
  nlinarith [mul_pos hv huv]

omit [Fintype S₁] [Fintype S₂] in
theorem sum_supportImage_law_le (hμ : IsLaw μ) {K : ℝ}
    (hK : ∀ v, (((univ.filter fun ω => V ω = v ∧ 0 < μ ω).image U).card : ℝ) ≤ K) :
    ∑ t ∈ supportImage μ (fun ω => (U ω, V ω)), law μ V t.2 ≤ K := by
  set S := supportImage μ (fun ω => (U ω, V ω)) with hS
  calc ∑ t ∈ S, law μ V t.2 = ∑ t ∈ S, ∑ ω, μ ω * (if V ω = t.2 then 1 else 0) := by
        simp_rw [law_eq_sum_ite]
    _ = ∑ ω, μ ω * ∑ t ∈ S, (if V ω = t.2 then 1 else 0) := by
        rw [sum_comm]
        simp_rw [mul_sum]
    _ ≤ ∑ ω, μ ω * K := by
        refine sum_mul_le_pos hμ.1 fun ω hω => ?_
        rw [sum_boole]
        refine le_trans ?_ (hK (V ω))
        norm_cast
        refine card_le_card_of_injOn Prod.fst ?_ ?_
        · intro t ht
          simp only [mem_coe, mem_filter] at ht
          obtain ⟨ht1, ht2⟩ := ht
          obtain ⟨ω', hω', he⟩ := mem_supportImage.1 ht1
          simp only [mem_coe, mem_image, mem_filter, mem_univ, true_and]
          refine ⟨ω', ⟨?_, hω'⟩, ?_⟩
          · rw [ht2, ← he]
          · rw [← he]
        · intro t ht t' ht' h
          simp only [mem_coe, mem_filter] at ht ht'
          exact Prod.ext h (ht.2.symm.trans ht'.2)
    _ = K := by rw [← sum_mul, hμ.2, one_mul]

omit [Fintype S₁] [Fintype S₂] in
theorem sum_mul_law_div_law_pair (hμ : ∀ ω, 0 ≤ μ ω) :
    ∑ ω, μ ω * (law μ V (V ω) / law μ (fun ω => (U ω, V ω)) (U ω, V ω)) =
      ∑ t ∈ supportImage μ (fun ω => (U ω, V ω)), law μ V t.2 := by
  have e := sum_mul_div_law hμ (fun ω => (U ω, V ω)) (fun t => law μ V t.2)
  simp only at e
  exact e

omit [Fintype S₁] [Fintype S₂] in
theorem condEntropy_le_log_of_card_le (hμ : IsLaw μ) {K : ℝ}
    (hK : ∀ v, (((univ.filter fun ω => V ω = v ∧ 0 < μ ω).image U).card : ℝ) ≤ K) :
    condEntropy μ U V ≤ log K := by
  rw [← sum_mul_condSelfInfo hμ.1]
  have hle : ∀ ω, 0 < μ ω → law μ (fun ω => (U ω, V ω)) (U ω, V ω) ≤ law μ V (V ω) :=
    fun ω _ => law_le_law hμ.1 fun ω' h' => congrArg Prod.snd h'
  have e : ∑ ω, μ ω * condSelfInfo μ U V (U ω) (V ω) =
      ∑ ω, μ ω * log (law μ V (V ω) / law μ (fun ω => (U ω, V ω)) (U ω, V ω)) :=
    sum_mul_congr_pos hμ.1 fun ω _ => by rw [condSelfInfo, log_div_rev, neg_neg]
  rw [e]
  refine (sum_mul_log_le_log hμ _ fun ω hω => div_pos (law_pos hμ.1 V hω)
    (law_pos hμ.1 (fun ω => (U ω, V ω)) hω)).trans ?_
  have h1 : 1 ≤ ∑ ω, μ ω * (law μ V (V ω) / law μ (fun ω => (U ω, V ω)) (U ω, V ω)) := by
    have := sum_mul_le_pos hμ.1 (F := fun _ => (1 : ℝ)) (G := fun ω => law μ V (V ω) /
      law μ (fun ω => (U ω, V ω)) (U ω, V ω)) fun ω hω =>
        (one_le_div (law_pos hμ.1 (fun ω => (U ω, V ω)) hω)).2 (hle ω hω)
    simp only [mul_one, hμ.2] at this
    exact this
  refine log_le_log (by linarith) ?_
  rw [sum_mul_law_div_law_pair μ U V hμ.1]
  exact sum_supportImage_law_le μ U V hμ hK

omit [Fintype S₁] [Fintype S₂] in
theorem sum_mul_tail_condSelfInfo_le (hμ : IsLaw μ) {K s : ℝ} (hs : 1 ≤ s)
    (hK : ∀ v, (((univ.filter fun ω => V ω = v ∧ 0 < μ ω).image U).card : ℝ) ≤ K) :
    ∑ ω, μ ω * (if s < condSelfInfo μ U V (U ω) (V ω) then condSelfInfo μ U V (U ω) (V ω)
      else 0) ≤ K * (s * exp (-s)) := by
  have hse : 0 ≤ s * exp (-s) := mul_nonneg (by linarith) (exp_pos _).le
  have hpt : ∀ ω, 0 < μ ω → (if s < condSelfInfo μ U V (U ω) (V ω) then
      condSelfInfo μ U V (U ω) (V ω) else 0) ≤
      law μ V (V ω) / law μ (fun ω => (U ω, V ω)) (U ω, V ω) * (s * exp (-s)) := by
    intro ω hω
    have huv := law_pos hμ.1 (fun ω => (U ω, V ω)) hω
    have hv := law_pos hμ.1 V hω
    split_ifs with h
    · have hq0 : 0 < law μ (fun ω => (U ω, V ω)) (U ω, V ω) / law μ V (V ω) := div_pos huv hv
      have h' : log (law μ (fun ω => (U ω, V ω)) (U ω, V ω) / law μ V (V ω)) < -s := by
        simp only [condSelfInfo] at h
        linarith
      have hqs := ((log_lt_iff_lt_exp hq0).1 h').le
      have hm := mul_neg_log_le_of_le_exp hq0.le hqs hs
      have e : law μ V (V ω) / law μ (fun ω => (U ω, V ω)) (U ω, V ω) =
          (law μ (fun ω => (U ω, V ω)) (U ω, V ω) / law μ V (V ω))⁻¹ := (inv_div _ _).symm
      rw [e, condSelfInfo, le_inv_mul_iff₀ hq0]
      exact hm
    · exact mul_nonneg (div_nonneg hv.le huv.le) hse
  refine (sum_mul_le_pos hμ.1 hpt).trans ?_
  have e : ∑ ω, μ ω * (law μ V (V ω) / law μ (fun ω => (U ω, V ω)) (U ω, V ω) *
      (s * exp (-s))) = (∑ ω, μ ω * (law μ V (V ω) / law μ (fun ω => (U ω, V ω)) (U ω, V ω))) *
        (s * exp (-s)) := by
    rw [sum_mul]
    exact sum_congr rfl fun ω _ => by ring
  rw [e, sum_mul_law_div_law_pair μ U V hμ.1]
  exact mul_le_mul_of_nonneg_right (sum_supportImage_law_le μ U V hμ hK) hse

set_option maxHeartbeats 1000000 in
omit [Fintype S₂] [Fintype S₃] [Fintype S₄] in
theorem sum_mul_posteriorLogRatio_le (hμ : IsLaw μ) {K h₀ s : ℝ} (hh₀ : 0 ≤ h₀) (hs : 1 ≤ s)
    (hK : ∀ v, (((univ.filter fun ω => V ω = v ∧ 0 < μ ω).image U).card : ℝ) ≤ K) :
    ∑ ω, μ ω * posteriorLogRatio μ U V A B (U ω) (V ω) (A ω) (B ω) ≤
      h₀ + s * ∑ ω, μ ω * (if h₀ ≤ posteriorLogRatio μ U V A B (U ω) (V ω) (A ω) (B ω)
        then 1 else 0) + K * (s * exp (-s)) := by
  have htail := sum_mul_tail_condSelfInfo_le μ U V hμ hs hK
  have hpt : ∀ ω, 0 < μ ω → posteriorLogRatio μ U V A B (U ω) (V ω) (A ω) (B ω) ≤
      h₀ + s * (if h₀ ≤ posteriorLogRatio μ U V A B (U ω) (V ω) (A ω) (B ω) then 1 else 0) +
      (if s < condSelfInfo μ U V (U ω) (V ω) then condSelfInfo μ U V (U ω) (V ω) else 0) := by
    intro ω hω
    have hGT := posteriorLogRatio_le_condSelfInfo μ U V A B hμ.1 hω
    have hT := condSelfInfo_nonneg hμ.1 U V (U ω) (V ω)
    split_ifs with h1 h2 h2 <;> linarith
  have h := sum_mul_le_pos hμ.1 hpt
  have e : ∑ ω, μ ω * (h₀ + s * (if h₀ ≤ posteriorLogRatio μ U V A B (U ω) (V ω) (A ω) (B ω)
      then 1 else 0) + (if s < condSelfInfo μ U V (U ω) (V ω) then
        condSelfInfo μ U V (U ω) (V ω) else 0)) =
      h₀ * ∑ ω, μ ω + s * ∑ ω, μ ω * (if h₀ ≤ posteriorLogRatio μ U V A B (U ω) (V ω) (A ω) (B ω)
        then 1 else 0) + ∑ ω, μ ω * (if s < condSelfInfo μ U V (U ω) (V ω) then
          condSelfInfo μ U V (U ω) (V ω) else 0) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun ω _ => by ring
  rw [e, hμ.2, mul_one] at h
  linarith

omit [Fintype S₁] [Fintype S₂] [Fintype S₃] [Fintype S₄] in
theorem sum_mul_jointLogRatio_eq (hμ : IsLaw μ) :
    ∑ ω, μ ω * jointLogRatio μ U V A B (U ω) (V ω) (A ω) (B ω) =
      entropy μ (fun ω => (U ω, V ω)) + entropy μ (fun ω => (A ω, V ω)) +
        entropy μ (fun ω => (B ω, V ω)) - 2 * entropy μ V -
          entropy μ (fun ω => (U ω, V ω, A ω, B ω)) := by
  have h1 : ∑ ω, μ ω * jointLogRatio μ U V A B (U ω) (V ω) (A ω) (B ω) =
      ∑ ω, μ ω * log (law μ (fun ω => (U ω, V ω, A ω, B ω)) (U ω, V ω, A ω, B ω)) +
      ∑ ω, μ ω * log (law μ V (V ω)) + ∑ ω, μ ω * log (law μ V (V ω)) -
      ∑ ω, μ ω * log (law μ (fun ω => (U ω, V ω)) (U ω, V ω)) -
      ∑ ω, μ ω * log (law μ (fun ω => (A ω, V ω)) (A ω, V ω)) -
      ∑ ω, μ ω * log (law μ (fun ω => (B ω, V ω)) (B ω, V ω)) := by
    simp only [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun ω _ => ?_
    rcases (hμ.1 ω).eq_or_lt with h0 | hω
    · rw [← h0]
      ring
    · have hj := law_pos hμ.1 (fun ω => (U ω, V ω, A ω, B ω)) hω
      have hv := law_pos hμ.1 V hω
      have huv := law_pos hμ.1 (fun ω => (U ω, V ω)) hω
      have hav := law_pos hμ.1 (fun ω => (A ω, V ω)) hω
      have hbv := law_pos hμ.1 (fun ω => (B ω, V ω)) hω
      rw [jointLogRatio, log_div (mul_pos (mul_pos hj hv) hv).ne'
        (mul_pos (mul_pos huv hav) hbv).ne', log_mul (mul_pos hj hv).ne' hv.ne',
        log_mul hj.ne' hv.ne', log_mul (mul_pos huv hav).ne' hbv.ne', log_mul huv.ne' hav.ne']
      ring
  have e1 := sum_mul_log_law hμ.1 (fun ω => (U ω, V ω, A ω, B ω))
  have e2 := sum_mul_log_law hμ.1 V
  have e3 := sum_mul_log_law hμ.1 (fun ω => (U ω, V ω))
  have e4 := sum_mul_log_law hμ.1 (fun ω => (A ω, V ω))
  have e5 := sum_mul_log_law hμ.1 (fun ω => (B ω, V ω))
  rw [h1]
  linarith

set_option maxHeartbeats 1000000 in
omit [Fintype S₁] [Fintype S₂] [Fintype S₃] [Fintype S₄] in
theorem sum_mul_jointLogRatio_le (hμ : IsLaw μ) :
    ∑ ω, μ ω * jointLogRatio μ U V A B (U ω) (V ω) (A ω) (B ω) ≤
      condEntropy μ U V + condEntropy μ V U - ingletonDeficit μ U V A B := by
  rw [sum_mul_jointLogRatio_eq μ U V A B hμ]
  have n1 := condMutualInfo_nonneg hμ V A U
  have n2 := condMutualInfo_nonneg hμ V B U
  have n3 := condEntropy_nonneg hμ.1 U (fun ω => (V ω, A ω, B ω))
  have n4 := condEntropy_nonneg hμ.1 V (fun ω => (A ω, B ω))
  have c1 := entropy_pair_comm μ hμ.1 A U
  have c2 := entropy_pair_comm μ hμ.1 B U
  have c3 := entropy_pair_comm μ hμ.1 A V
  have c4 := entropy_pair_comm μ hμ.1 B V
  have c5 := entropy_pair_comm μ hμ.1 V U
  have c6 := entropy_triple_rotate μ hμ.1 V A U
  have c7 := entropy_triple_rotate μ hμ.1 V B U
  unfold condEntropy at n3 n4 ⊢
  unfold condMutualInfo at n1 n2
  unfold ingletonDeficit mutualInfo condMutualInfo
  linarith

theorem sum_sum_law_pair_mul_div (hμ : IsLaw μ) :
    ∑ t : S₁ × S₂ × S₃ × S₄, law μ (fun ω => (U ω, V ω)) (t.1, t.2.1) *
      law μ (fun ω => (A ω, V ω)) (t.2.2.1, t.2.1) * law μ (fun ω => (B ω, V ω)) (t.2.2.2, t.2.1) /
        (law μ V t.2.1 * law μ V t.2.1) = 1 := by
  have key : ∀ u v, ∑ a, ∑ b, law μ (fun ω => (U ω, V ω)) (u, v) *
      law μ (fun ω => (A ω, V ω)) (a, v) * law μ (fun ω => (B ω, V ω)) (b, v) /
        (law μ V v * law μ V v) = law μ (fun ω => (U ω, V ω)) (u, v) := by
    intro u v
    have ha := sum_law_pair_univ hμ.1 A V v
    have hb := sum_law_pair_univ hμ.1 B V v
    have hle : law μ (fun ω => (U ω, V ω)) (u, v) ≤ law μ V v :=
      law_le_law hμ.1 fun ω' h' => congrArg Prod.snd h'
    calc ∑ a, ∑ b, law μ (fun ω => (U ω, V ω)) (u, v) * law μ (fun ω => (A ω, V ω)) (a, v) *
          law μ (fun ω => (B ω, V ω)) (b, v) / (law μ V v * law μ V v) =
          ∑ a, law μ (fun ω => (U ω, V ω)) (u, v) / (law μ V v * law μ V v) *
            law μ (fun ω => (A ω, V ω)) (a, v) * ∑ b, law μ (fun ω => (B ω, V ω)) (b, v) := by
          refine sum_congr rfl fun a _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun b _ => by ring
      _ = law μ (fun ω => (U ω, V ω)) (u, v) / (law μ V v * law μ V v) *
            (∑ a, law μ (fun ω => (A ω, V ω)) (a, v)) *
              ∑ b, law μ (fun ω => (B ω, V ω)) (b, v) := by
          rw [← sum_mul, ← mul_sum]
      _ = law μ (fun ω => (U ω, V ω)) (u, v) := by
          rw [ha, hb]
          rcases eq_or_ne (law μ V v) 0 with h0 | h0
          · have : law μ (fun ω => (U ω, V ω)) (u, v) = 0 :=
              le_antisymm (h0 ▸ hle) (law_nonneg hμ.1 _ _)
            rw [this, h0]
            simp
          · field_simp
  have h1 := sum_law_univ hμ (fun ω => (U ω, V ω))
  rw [Fintype.sum_prod_type] at h1
  simp only [Fintype.sum_prod_type]
  rw [← h1]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => key u v

theorem sum_mul_max_neg_jointLogRatio_le (hμ : IsLaw μ) :
    ∑ ω, μ ω * max (-jointLogRatio μ U V A B (U ω) (V ω) (A ω) (B ω)) 0 ≤ 1 := by
  set φ : S₁ × S₂ × S₃ × S₄ → ℝ := fun t => law μ (fun ω => (U ω, V ω)) (t.1, t.2.1) *
    law μ (fun ω => (A ω, V ω)) (t.2.2.1, t.2.1) * law μ (fun ω => (B ω, V ω)) (t.2.2.2, t.2.1) /
      (law μ V t.2.1 * law μ V t.2.1) with hφ
  have hφ0 : ∀ t, 0 ≤ φ t := fun t => div_nonneg (mul_nonneg (mul_nonneg (law_nonneg hμ.1 _ _)
    (law_nonneg hμ.1 _ _)) (law_nonneg hμ.1 _ _))
    (mul_nonneg (law_nonneg hμ.1 _ _) (law_nonneg hμ.1 _ _))
  have h1 : ∀ ω, μ ω * max (-jointLogRatio μ U V A B (U ω) (V ω) (A ω) (B ω)) 0 ≤
      μ ω * (φ (U ω, V ω, A ω, B ω) /
        law μ (fun ω => (U ω, V ω, A ω, B ω)) (U ω, V ω, A ω, B ω)) := by
    intro ω
    refine mul_le_mul_of_nonneg_left ?_ (hμ.1 ω)
    have e : -jointLogRatio μ U V A B (U ω) (V ω) (A ω) (B ω) =
        log (φ (U ω, V ω, A ω, B ω) /
          law μ (fun ω => (U ω, V ω, A ω, B ω)) (U ω, V ω, A ω, B ω)) := by
      simp only [jointLogRatio, φ]
      rw [← log_inv, inv_div, div_div, mul_assoc (law μ _ _) (law μ V (V ω)) (law μ V (V ω)),
        mul_comm (law μ (fun ω => (U ω, V ω, A ω, B ω)) (U ω, V ω, A ω, B ω))]
    rw [e]
    exact max_log_le_self (div_nonneg (hφ0 _) (law_nonneg hμ.1 _ _))
  refine (sum_le_sum fun ω _ => h1 ω).trans ?_
  have e := sum_mul_div_law hμ.1 (fun ω => (U ω, V ω, A ω, B ω)) φ
  rw [e]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun t _ _ => hφ0 t).trans ?_
  rw [sum_sum_law_pair_mul_div μ U V A B hμ]

end

end B0154
