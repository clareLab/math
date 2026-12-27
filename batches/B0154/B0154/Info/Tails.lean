module

public import B0154.Info.Basic

@[expose] public section

namespace B0154

open Finset Real Classical

noncomputable section

variable {Ω S T : Type} [Fintype Ω]

theorem mul_neg_log_le_of_le_exp {p s : ℝ} (hp : 0 ≤ p) (hps : p ≤ exp (-s)) (hs : 1 ≤ s) :
    p * -log p ≤ s * exp (-s) := by
  rcases hp.eq_or_lt with h | h
  · rw [← h, zero_mul]
    positivity
  · set u := exp (-s) with hu
    have hu0 : 0 < u := exp_pos _
    have h1 := Real.log_le_sub_one_of_pos (div_pos hu0 h)
    rw [Real.log_div hu0.ne' h.ne', hu, Real.log_exp] at h1
    have h2 : p * (-s - log p) ≤ p * (u / p - 1) := mul_le_mul_of_nonneg_left h1 h.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ u h.ne', mul_one] at h2
    nlinarith [mul_nonneg (sub_nonneg.2 hps) (sub_nonneg.2 hs)]

theorem max_log_le_self {t : ℝ} (ht : 0 ≤ t) : max (log t) 0 ≤ t := by
  rcases ht.eq_or_lt with h | h
  · rw [← h]
    simp
  · exact max_le ((log_le_sub_one_of_pos h).trans (by linarith)) h.le

theorem sum_mul_max_log_le {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (A B : Ω → ℝ)
    (hA : ∀ ω, 0 ≤ A ω) (hB : ∀ ω, 0 ≤ B ω) :
    ∑ ω, μ ω * max (log (B ω / A ω)) 0 ≤ ∑ ω, μ ω * (B ω / A ω) :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
    (max_log_le_self (div_nonneg (hB ω) (hA ω))) (hμ ω)

theorem law_eq_zero_of_notMem_image {μ : Ω → ℝ} {f : Ω → S} {s : S}
    (hs : s ∉ univ.image f) : law μ f s = 0 := by
  unfold law
  apply sum_eq_zero
  intro ω hω
  simp only [mem_filter, mem_univ, true_and] at hω
  exact absurd (hω ▸ mem_image_of_mem f (mem_univ ω)) hs

theorem entropy_eq_sum_univ [Fintype S] (μ : Ω → ℝ) (f : Ω → S) :
    entropy μ f = ∑ s, negMulLog (law μ f s) := by
  unfold entropy
  apply sum_subset (subset_univ _)
  intro s _ hs
  rw [law_eq_zero_of_notMem_image hs, negMulLog_zero]

theorem sum_law_univ [Fintype S] {μ : Ω → ℝ} (hμ : IsLaw μ) (f : Ω → S) :
    ∑ s, law μ f s = 1 := by
  unfold law
  rw [sum_fiberwise univ f μ, hμ.2]

theorem sum_mul_div_law_pair_le {μ : Ω → ℝ} (hμ : IsLaw μ) (f : Ω → S) (g : Ω → T) :
    ∑ ω, μ ω * (law μ f (f ω) * law μ g (g ω) /
      law μ (fun ω => (f ω, g ω)) (f ω, g ω)) ≤ 1 := by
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

theorem sum_mul_max_log_pair_le {μ : Ω → ℝ} (hμ : IsLaw μ) (f : Ω → S) (g : Ω → T) :
    ∑ ω, μ ω * max (log (law μ f (f ω) * law μ g (g ω) /
      law μ (fun ω => (f ω, g ω)) (f ω, g ω))) 0 ≤ 1 :=
  (sum_mul_max_log_le hμ.1 _ _ (fun _ => law_nonneg hμ.1 _ _)
    (fun _ => mul_nonneg (law_nonneg hμ.1 _ _) (law_nonneg hμ.1 _ _))).trans
    (sum_mul_div_law_pair_le hμ f g)

theorem entropy_le_of_atom {μ : Ω → ℝ} (hμ : IsLaw μ) {d : ℕ} (Z : Ω → Fin d) (z₀ : Fin d) :
    entropy μ Z ≤ (1 - law μ Z z₀) * -log (1 - law μ Z z₀) + (1 - law μ Z z₀) +
      (1 - law μ Z z₀) * log d := by
  set q : Fin d → ℝ := fun z => law μ Z z with hq
  set p := 1 - q z₀ with hp
  have hq0 : ∀ z, 0 ≤ q z := fun z => law_nonneg hμ.1 _ _
  have hsum : ∑ z, q z = 1 := sum_law_univ hμ Z
  have hrest : ∑ z ∈ univ.erase z₀, q z = p := by
    rw [hp, ← hsum, ← add_sum_erase _ _ (mem_univ z₀)]
    ring
  have hp0 : 0 ≤ p := by
    rw [← hrest]
    exact sum_nonneg fun z _ => hq0 z
  rw [entropy_eq_sum_univ, ← add_sum_erase _ _ (mem_univ z₀)]
  have h1 : negMulLog (q z₀) ≤ p := by
    rw [hp]
    exact negMulLog_le_one_sub_self (hq0 z₀)
  have h2 : ∑ z ∈ univ.erase z₀, negMulLog (q z) ≤ p * -log p + p * log d := by
    rcases hp0.eq_or_lt with h | h
    · have hz : ∀ z ∈ univ.erase z₀, q z = 0 := by
        have := hrest
        rw [← h] at this
        exact (sum_eq_zero_iff_of_nonneg fun z _ => hq0 z).1 this
      rw [sum_congr rfl fun z hz' => by rw [hz z hz', negMulLog_zero], sum_const_zero, ← h]
      simp
    · set w : Fin d → ℝ := fun z => if z = z₀ then 0 else q z with hw
      set F : Fin d → ℝ := fun z => p / q z with hF
      have hw0 : ∀ z, 0 ≤ w z := fun z => by
        simp only [hw]
        split_ifs
        · exact le_rfl
        · exact hq0 z
      have hwF : ∀ z, 0 < w z → 0 < F z := fun z hz => by
        simp only [hw] at hz
        split_ifs at hz with hzz
        · exact absurd hz (lt_irrefl 0)
        · exact div_pos h hz
      have hW : ∑ z, w z = p := by
        rw [← hrest, ← add_sum_erase _ _ (mem_univ z₀)]
        simp only [hw, ite_true, zero_add]
        refine sum_congr rfl fun z hz => ?_
        rw [ite_eq_right (ne_of_mem_erase hz)]
      have hWF : ∑ z, w z * F z ≤ d * p := by
        calc ∑ z, w z * F z ≤ ∑ _z : Fin d, p := sum_le_sum fun z _ => by
              simp only [hw, hF]
              split_ifs
              · simp [h.le]
              · rcases (hq0 z).eq_or_lt with hz | hz
                · rw [← hz]
                  simp [h.le]
                · rw [mul_div_cancel₀ _ hz.ne']
          _ = d * p := by simp
      have hJ := sum_mul_log_le w F hw0 hwF
      rw [hW] at hJ
      have hlog : p * log ((∑ z, w z * F z) / p) ≤ p * log d := by
        refine mul_le_mul_of_nonneg_left ?_ h.le
        have hx0 : 0 ≤ (∑ z, w z * F z) / p :=
          div_nonneg (sum_nonneg fun z _ => mul_nonneg (hw0 z) (div_nonneg h.le (hq0 z)))
            h.le
        have hxd : (∑ z, w z * F z) / p ≤ d := by
          rw [div_le_iff₀ h]
          exact hWF
        rcases hx0.eq_or_lt with hx | hx
        · rw [← hx, Real.log_zero]
          exact Real.log_natCast_nonneg d
        · exact Real.log_le_log hx hxd
      have e : ∑ z ∈ univ.erase z₀, negMulLog (q z) = ∑ z, w z * log (F z) + p * -log p := by
        rw [← hW, sum_mul, ← sum_add_distrib, ← add_sum_erase _ _ (mem_univ z₀)]
        simp only [hw, ite_true, zero_mul, zero_add]
        refine sum_congr rfl fun z hz => ?_
        rw [ite_eq_right (ne_of_mem_erase hz)]
        rcases (hq0 z).eq_or_lt with hz0 | hz0
        · rw [← hz0]
          simp
        · simp only [hF]
          rw [negMulLog, Real.log_div h.ne' hz0.ne',
            show (∑ x, if x = z₀ then (0 : ℝ) else q x) = p from hW]
          ring
      rw [e]
      linarith
  linarith

theorem exists_max_law {μ : Ω → ℝ} (hμ : IsLaw μ) {d : ℕ} (hd : 0 < d) (Z : Ω → Fin d) :
    ∃ z₀ : Fin d, (∀ z, law μ Z z ≤ law μ Z z₀) ∧ 1 / (d : ℝ) ≤ law μ Z z₀ := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨z₀, -, hz₀⟩ := exists_max_image (univ : Finset (Fin d)) (fun z => law μ Z z)
    univ_nonempty
  refine ⟨z₀, fun z => hz₀ z (mem_univ z), ?_⟩
  have hsum := sum_law_univ hμ Z
  have : (1 : ℝ) ≤ d * law μ Z z₀ := by
    calc (1 : ℝ) = ∑ z, law μ Z z := hsum.symm
      _ ≤ ∑ _z : Fin d, law μ Z z₀ := sum_le_sum fun z _ => hz₀ z (mem_univ z)
      _ = d * law μ Z z₀ := by simp
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ hd']
  linarith

theorem sum_neg_log_le_mutualInfo {μ : Ω → ℝ} (hμ : IsLaw μ) (X : Ω → S) (Z : Ω → T)
    (F : S → Finset T) (hF : ∀ ω, 0 < μ ω → Z ω ∈ F (X ω)) :
    ∑ ω, μ ω * -log (∑ t ∈ F (X ω), law μ Z t) ≤ mutualInfo μ X Z := by
  set pF : S → ℝ := fun x => ∑ t ∈ F x, law μ Z t with hpF
  have hpF0 : ∀ ω, 0 < μ ω → 0 < pF (X ω) := fun ω hω =>
    lt_of_lt_of_le (law_pos hμ.1 Z hω)
      (single_le_sum (fun t _ => law_nonneg hμ.1 Z t) (hF ω hω))
  have hpos : ∀ ω, 0 < μ ω → 0 < law μ (fun ω => (X ω, Z ω)) (X ω, Z ω) := fun ω hω =>
    law_pos hμ.1 (fun ω => (X ω, Z ω)) hω
  have hB : ∑ ω, μ ω * (law μ X (X ω) * law μ Z (Z ω) /
      (law μ (fun ω => (X ω, Z ω)) (X ω, Z ω) * pF (X ω))) ≤ 1 := by
    have h := sum_mul_div_law hμ.1 (fun ω => (X ω, Z ω))
      (fun p => law μ X p.1 * law μ Z p.2 / pF p.1)
    simp only at h
    have e : ∀ ω, law μ X (X ω) * law μ Z (Z ω) /
        (law μ (fun ω => (X ω, Z ω)) (X ω, Z ω) * pF (X ω)) =
        law μ X (X ω) * law μ Z (Z ω) / pF (X ω) /
          law μ (fun ω => (X ω, Z ω)) (X ω, Z ω) := fun ω => by
      rw [div_div, mul_comm (pF (X ω))]
    simp only [e]
    rw [h]
    have hsub : ∀ x ∈ supportImage μ X,
        ∑ p ∈ (supportImage μ (fun ω => (X ω, Z ω))).filter (fun p => p.1 = x),
          law μ X p.1 * law μ Z p.2 / pF p.1 ≤ law μ X x := by
      intro x hx
      have hx0 : 0 < pF x := by
        obtain ⟨ω, hω, rfl⟩ := mem_supportImage.1 hx
        exact hpF0 ω hω
      calc ∑ p ∈ (supportImage μ (fun ω => (X ω, Z ω))).filter (fun p => p.1 = x),
            law μ X p.1 * law μ Z p.2 / pF p.1
          = ∑ t ∈ ((supportImage μ (fun ω => (X ω, Z ω))).filter (fun p => p.1 = x)).image
              Prod.snd, law μ X x * law μ Z t / pF x := by
            rw [sum_image]
            · refine sum_congr rfl fun p hp => ?_
              rw [(mem_filter.1 hp).2]
            · intro p hp p' hp' he
              exact Prod.ext ((mem_filter.1 hp).2.trans (mem_filter.1 hp').2.symm) he
        _ ≤ ∑ t ∈ F x, law μ X x * law μ Z t / pF x := by
            refine sum_le_sum_of_subset_of_nonneg ?_ fun t _ _ =>
              div_nonneg (mul_nonneg (law_nonneg hμ.1 _ _) (law_nonneg hμ.1 _ _)) hx0.le
            intro t ht
            obtain ⟨p, hp, rfl⟩ := mem_image.1 ht
            obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
            obtain ⟨ω, hω, he⟩ := mem_supportImage.1 hp1
            rw [← he] at hp2 ⊢
            simp only at hp2 ⊢
            rw [← hp2]
            exact hF ω hω
        _ = law μ X x := by
            rw [← sum_div, ← mul_sum]
            exact mul_div_cancel_right₀ _ hx0.ne'
    calc ∑ p ∈ supportImage μ (fun ω => (X ω, Z ω)), law μ X p.1 * law μ Z p.2 / pF p.1
        = ∑ x ∈ supportImage μ X,
            ∑ p ∈ (supportImage μ (fun ω => (X ω, Z ω))).filter (fun p => p.1 = x),
              law μ X p.1 * law μ Z p.2 / pF p.1 := by
          refine (sum_fiberwise_of_maps_to (g := Prod.fst) (fun p hp => ?_) _).symm
          obtain ⟨ω, hω, rfl⟩ := mem_supportImage.1 hp
          exact mem_supportImage.2 ⟨ω, hω, rfl⟩
      _ ≤ ∑ x ∈ supportImage μ X, law μ X x := sum_le_sum hsub
      _ = 1 := sum_law hμ X
  have hnn := sum_mul_log_div_nonneg hμ
    (fun ω => law μ (fun ω => (X ω, Z ω)) (X ω, Z ω) * pF (X ω))
    (fun ω => law μ X (X ω) * law μ Z (Z ω))
    (fun ω hω => mul_pos (hpos ω hω) (hpF0 ω hω))
    (fun ω hω => mul_pos (law_pos hμ.1 X hω) (law_pos hμ.1 Z hω)) hB
  rw [mutualInfo_eq hμ.1]
  have e : ∀ ω, μ ω * log (law μ (fun ω => (X ω, Z ω)) (X ω, Z ω) * pF (X ω) /
      (law μ X (X ω) * law μ Z (Z ω))) =
      μ ω * log (law μ (fun ω => (X ω, Z ω)) (X ω, Z ω) / (law μ X (X ω) * law μ Z (Z ω))) -
        μ ω * -log (pF (X ω)) := by
    intro ω
    rcases (hμ.1 ω).eq_or_lt with h0 | h0
    · rw [← h0]
      simp
    · have h1 := hpos ω h0
      have h2 := hpF0 ω h0
      have h3 := law_pos hμ.1 X h0
      have h4 := law_pos hμ.1 Z h0
      rw [mul_div_right_comm, Real.log_mul (by positivity) h2.ne']
      ring
  simp only [e, sum_sub_distrib] at hnn
  simp only [hpF] at hnn ⊢
  linarith

end

end B0154
