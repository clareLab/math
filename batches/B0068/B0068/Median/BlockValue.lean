module

public import B0049.Median.Odd
public import B0068.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace B0068

open Real Set Filter Topology B0049

theorem blockSum_id (s : Fin 3 → ℝ) (j : Fin 3) : blockSum s id j = s j := by
  simp [blockSum, Finset.sum_filter]

theorem sum_fiber_eq_blockSum {α : Type*} [DecidableEq α] (S : Finset α) {k : ℕ}
    (w : Fin k → ℝ) (ρ : Fin k → α) (hρ : ∀ i, ρ i ∈ S) (τ : α → Fin 3) (j : Fin 3) :
    ∑ y ∈ S with τ y = j, ∑ i with ρ i = y, w i = blockSum w (fun i ↦ τ (ρ i)) j := by
  unfold blockSum
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun i ↦ τ (ρ i) = j)
    (t := S.filter fun y ↦ τ y = j) (g := ρ)
    (fun i hi ↦ Finset.mem_filter.2 ⟨hρ i, (Finset.mem_filter.1 hi).2⟩)]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [Finset.filter_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  constructor
  · intro h
    exact ⟨by rw [h]; exact hy.2, h⟩
  · exact fun h ↦ h.2

theorem bestBlockValue_fiber_le {α : Type*} [DecidableEq α] (S : Finset α) {k : ℕ}
    (w : Fin k → ℝ) (ρ : Fin k → α) (hρ : ∀ i, ρ i ∈ S) (τ : α → Fin 3) :
    bestBlockValue (fun j ↦ ∑ y ∈ S with τ y = j, ∑ i with ρ i = y, w i) ≤
      bestBlockValue w := by
  simp only [sum_fiber_eq_blockSum S w ρ hρ τ]
  refine Finset.sup'_le _ _ fun σ _ ↦ ?_
  have hb : ∀ j, blockSum (blockSum w fun i ↦ τ (ρ i)) σ j =
      blockSum w (fun i ↦ σ (τ (ρ i))) j := fun j ↦
    sum_fiber_eq_blockSum Finset.univ w _ (fun _ ↦ Finset.mem_univ _) σ j
  have e : blockValue (blockSum w fun i ↦ τ (ρ i)) σ = blockValue w fun i ↦ σ (τ (ρ i)) := by
    rw [blockValue_def, blockValue_def]
    simp only [hb]
  exact e.le.trans (blockValue_le_best w _)

theorem bestBlockValue_mono {s A : Fin 3 → ℝ} (hs : ∀ j, 0 ≤ s j) (h : ∀ j, s j ≤ A j) :
    bestBlockValue s ≤ bestBlockValue A := by
  classical
  have hA : ∀ j, 0 ≤ A j := fun j ↦ (hs j).trans (h j)
  rcases (bestBlockValue_nonneg s hs).eq_or_lt with h0 | hpos0
  · rw [← h0]
    exact bestBlockValue_nonneg A hA
  obtain ⟨β, -, hβ⟩ := Finset.exists_max_image Finset.univ (blockValue s) Finset.univ_nonempty
  have hβ' : blockValue s β = bestBlockValue s :=
    le_antisymm (Finset.le_sup' _ (Finset.mem_univ β))
      (Finset.sup'_le _ _ fun β' _ ↦ hβ β' (Finset.mem_univ β'))
  obtain ⟨y, hpos, heq⟩ := medianValue_attained_of_eq s hs β hβ' hpos0
  have h1 := medianValue_le_firstIntrinsicVolume A hA (fun i ↦ y (β i))
  have h2 := medianValue_mono hs h (fun i ↦ y (β i))
  have h3 : bestBlockValue s * firstIntrinsicVolume (fun i ↦ y (β i)) ≤
      bestBlockValue A * firstIntrinsicVolume (fun i ↦ y (β i)) := by
    rw [← heq]
    exact h2.trans h1
  exact le_of_mul_le_mul_right h3 hpos

theorem sin_add_lt_sin_add_sin {x y : ℝ} (hx0 : 0 < x) (hx1 : x < π / 2) (hy0 : 0 < y)
    (hy1 : y < π / 2) : sin (x + y) < sin x + sin y := by
  have hcx : cos x < 1 := by
    rw [← cos_zero]
    exact cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) hx0
  have hcy : cos y < 1 := by
    rw [← cos_zero]
    exact cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) hy0
  have hsx : 0 < sin x := sin_pos_of_pos_of_lt_pi hx0 (by linarith)
  have hsy : 0 < sin y := sin_pos_of_pos_of_lt_pi hy0 (by linarith)
  rw [sin_add]
  nlinarith

theorem one_lt_sin_add_sin {x y : ℝ} (hx0 : 0 < x) (hx1 : x < π / 2)
    (hy1 : y < π / 2) (hxy : π / 2 ≤ x + y) : 1 < sin x + sin y := by
  have h1 : cos x ≤ sin y := by
    rw [← sin_pi_div_two_sub]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) hy1.le (by linarith)
  have hsx : 0 < sin x := sin_pos_of_pos_of_lt_pi hx0 (by linarith)
  have hcx : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith, hx1⟩
  have h2 : 1 < sin x + cos x := by nlinarith [sin_sq_add_cos_sq x, mul_pos hsx hcx]
  linarith

theorem exists_lt_bestBlockValue_of_two {α : Type*} [DecidableEq α] (S : Finset α)
    (a : α → ℝ) (ha : ∀ y ∈ S, 0 ≤ a y) (T : Finset α) {V : ℝ}
    (h0 : V < ∑ y ∈ S with y ∈ T, a y) (h1 : V < ∑ y ∈ S with y ∉ T, a y) :
    ∃ τ : α → Fin 3, V < bestBlockValue fun j ↦ ∑ y ∈ S with τ y = j, a y := by
  refine ⟨fun y ↦ if y ∈ T then 0 else 1, ?_⟩
  set A : Fin 3 → ℝ := fun j ↦ ∑ y ∈ S with (if y ∈ T then 0 else 1 : Fin 3) = j, a y with hA
  have hnn : ∀ (q : α → Prop) [DecidablePred q], 0 ≤ ∑ y ∈ S with q y, a y := fun q _ ↦
    Finset.sum_nonneg fun y hy ↦ ha y (Finset.mem_filter.1 hy).1
  have e0 : A 0 = ∑ y ∈ S with y ∈ T, a y := by
    simp only [hA]
    congr 1
    ext y
    simp only [Finset.mem_filter]
    split_ifs with hy <;> simp [hy]
  have e1 : A 1 = ∑ y ∈ S with y ∉ T, a y := by
    simp only [hA]
    congr 1
    ext y
    simp only [Finset.mem_filter]
    split_ifs with hy <;> simp [hy]
  have e2 : A 2 = 0 := by
    simp only [hA]
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    simp only [Finset.mem_filter] at hy
    split_ifs at hy with h <;> simp at hy
  have hv := blockValue_of_two A id (by rw [blockSum_id, e0]; exact hnn _)
    (by rw [blockSum_id, e1]; exact hnn _) (by rw [blockSum_id, e2])
  rw [blockSum_id, blockSum_id, e0, e1] at hv
  have hle := blockValue_le_best A id
  rw [hv] at hle
  exact (lt_min h0 h1).trans_le hle

theorem exists_lt_bestBlockValue_of_arcsin {α : Type*} [DecidableEq α] (S : Finset α)
    (a : α → ℝ) {V : ℝ} (hV : 0 < V) (ha : ∀ y ∈ S, 0 ≤ a y ∧ a y < V)
    (h : π < ∑ y ∈ S, arcsin (a y / V)) :
    ∃ τ : α → Fin 3, V < bestBlockValue fun j ↦ ∑ y ∈ S with τ y = j, a y := by
  have hcont : Tendsto (fun t ↦ ∑ y ∈ S, arcsin (a y / t)) (𝓝 V)
      (𝓝 (∑ y ∈ S, arcsin (a y / V))) :=
    tendsto_finsetSum S fun y _ ↦
      continuous_arcsin.continuousAt.comp (continuousAt_const.div continuousAt_id hV.ne')
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually (lt_mem_nhds h))
  have ht : π < ∑ y ∈ S, arcsin (a y / (V + ε / 2)) :=
    hball (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
  have hVt : V < V + ε / 2 := by linarith
  by_cases hT : ∃ T : Finset α,
      V + ε / 2 ≤ ∑ y ∈ S with y ∈ T, a y ∧ V + ε / 2 ≤ ∑ y ∈ S with y ∉ T, a y
  · obtain ⟨T, h0, h1⟩ := hT
    exact exists_lt_bestBlockValue_of_two S a (fun y hy ↦ (ha y hy).1) T (hVt.trans_le h0)
      (hVt.trans_le h1)
  · push Not at hT
    have h3 : ∀ T : Finset α, ∑ y ∈ S with y ∈ T, a y < V + ε / 2 ∨
        ∑ y ∈ S with y ∉ T, a y < V + ε / 2 := by
      intro T
      rcases lt_or_ge (∑ y ∈ S with y ∈ T, a y) (V + ε / 2) with h' | h'
      · exact Or.inl h'
      · exact Or.inr (hT T h')
    obtain ⟨γ, hγ1, hγ2⟩ := exists_three_block_partition S a (fun y hy ↦ (ha y hy).1)
      (hV.trans hVt) (fun y hy ↦ (ha y hy).2.trans hVt) ht.le h3
    refine ⟨γ, hVt.trans_le ?_⟩
    set A : Fin 3 → ℝ := fun j ↦ ∑ y ∈ S with γ y = j, a y with hA
    have h7 := le_blockValue_of_arcsin A id (hV.trans hVt)
      (fun j ↦ by
        rw [blockSum_id]
        exact Finset.sum_nonneg fun y hy ↦ (ha y (Finset.mem_filter.1 hy).1).1)
      (fun j ↦ by rw [blockSum_id]; exact hγ1 j) (by simp_rw [blockSum_id]; exact hγ2)
    exact h7.trans (blockValue_le_best A id)

theorem exists_lt_bestBlockValue_of_lt_weight {α : Type*} [DecidableEq α] (S : Finset α)
    (q a : α → ℝ) {V : ℝ} (hV : 0 < V) (hq : ∀ y ∈ S, 0 ≤ q y ∧ q y < 1 / 2)
    (hsum : ∑ y ∈ S, q y = 1) (ha : ∀ y ∈ S, V * sin (π * q y) ≤ a y) {y₀ : α}
    (hy₀ : y₀ ∈ S) (hlt : V * sin (π * q y₀) < a y₀) :
    ∃ τ : α → Fin 3, V < bestBlockValue fun j ↦ ∑ y ∈ S with τ y = j, a y := by
  have hσ : ∀ y ∈ S, 0 ≤ sin (π * q y) ∧ sin (π * q y) < 1 ∧
      arcsin (sin (π * q y)) = π * q y := by
    intro y hy
    obtain ⟨h0, h1⟩ := hq y hy
    have hp0 : 0 ≤ π * q y := mul_nonneg pi_pos.le h0
    have hp1 : π * q y < π / 2 := by nlinarith [pi_pos]
    refine ⟨sin_nonneg_of_nonneg_of_le_pi hp0 (by linarith [pi_pos]), ?_,
      arcsin_sin (by linarith [pi_pos]) hp1.le⟩
    rw [← sin_pi_div_two]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) le_rfl hp1
  obtain ⟨hs0, hs1, hs2⟩ := hσ y₀ hy₀
  set b : α → ℝ := fun y ↦ if y = y₀ then min (a y₀) (V * (1 + sin (π * q y₀)) / 2)
    else V * sin (π * q y) with hb
  have hb₀ : b y₀ = min (a y₀) (V * (1 + sin (π * q y₀)) / 2) := by simp [hb]
  have hb₁ : ∀ y, y ≠ y₀ → b y = V * sin (π * q y) := fun y h ↦ by simp [hb, h]
  have hσb : sin (π * q y₀) < b y₀ / V := by
    rw [lt_div_iff₀ hV, hb₀]
    exact lt_min (by linarith) (by nlinarith)
  have hbV : b y₀ ≤ V := by
    rw [hb₀]
    exact (min_le_right _ _).trans (by nlinarith)
  have hbarc₀ : π * q y₀ < arcsin (b y₀ / V) := by
    rw [← hs2]
    exact arcsin_lt_arcsin (by linarith) hσb ((div_le_one hV).2 hbV)
  have hb0 : ∀ y ∈ S, 0 ≤ b y ∧ b y < V := by
    intro y hy
    obtain ⟨h0, h1, -⟩ := hσ y hy
    by_cases h : y = y₀
    · subst h
      rw [hb₀]
      exact ⟨le_min (by nlinarith) (by nlinarith), (min_le_right _ _).trans_lt (by nlinarith)⟩
    · rw [hb₁ y h]
      exact ⟨mul_nonneg hV.le h0, by nlinarith⟩
  have hba : ∀ y ∈ S, b y ≤ a y := by
    intro y hy
    by_cases h : y = y₀
    · subst h
      rw [hb₀]
      exact min_le_left _ _
    · rw [hb₁ y h]
      exact ha y hy
  have hbarc : ∀ y ∈ S, π * q y ≤ arcsin (b y / V) := by
    intro y hy
    by_cases h : y = y₀
    · subst h
      exact hbarc₀.le
    · exact le_of_eq (by rw [hb₁ y h, mul_div_cancel_left₀ _ hV.ne', (hσ y hy).2.2])
  have hsum' : π < ∑ y ∈ S, arcsin (b y / V) := by
    calc π = ∑ y ∈ S, π * q y := by rw [← Finset.mul_sum, hsum, mul_one]
      _ < _ := Finset.sum_lt_sum hbarc ⟨y₀, hy₀, hbarc₀⟩
  obtain ⟨τ, hτ⟩ := exists_lt_bestBlockValue_of_arcsin S b hV hb0 hsum'
  refine ⟨τ, hτ.trans_le (bestBlockValue_mono (fun j ↦ ?_) (fun j ↦ ?_))⟩
  · exact Finset.sum_nonneg fun y hy ↦ (hb0 y (Finset.mem_filter.1 hy).1).1
  · exact Finset.sum_le_sum fun y hy ↦ hba y (Finset.mem_filter.1 hy).1

theorem exists_lt_bestBlockValue_of_four_le_card {α : Type*} [DecidableEq α] (S : Finset α)
    (q a : α → ℝ) {V : ℝ} (hV : 0 < V) (hS : 4 ≤ S.card) (hq : ∀ y ∈ S, 0 < q y ∧ q y < 1 / 2)
    (hsum : ∑ y ∈ S, q y = 1) (ha : ∀ y ∈ S, V * sin (π * q y) ≤ a y) :
    ∃ τ : α → Fin 3, V < bestBlockValue fun j ↦ ∑ y ∈ S with τ y = j, a y := by
  have hpi : ∀ y ∈ S, 0 < π * q y ∧ π * q y < π / 2 := fun y hy ↦
    ⟨mul_pos pi_pos (hq y hy).1, by nlinarith [pi_pos, (hq y hy).2]⟩
  have ha0 : ∀ y ∈ S, 0 ≤ a y := fun y hy ↦
    (mul_nonneg hV.le (sin_nonneg_of_nonneg_of_le_pi (hpi y hy).1.le
      (by linarith [(hpi y hy).2, pi_pos]))).trans (ha y hy)
  by_cases hpair : ∃ b ∈ S, ∃ c ∈ S, b ≠ c ∧ q b + q c < 1 / 2
  · obtain ⟨b, hb, c, hc, hbc, hlt⟩ := hpair
    have hbS : b ∈ S.erase c := Finset.mem_erase.2 ⟨hbc, hb⟩
    obtain ⟨τ, hτ⟩ := exists_lt_bestBlockValue_of_lt_weight (S.erase c)
      (fun y ↦ q y + if y = b then q c else 0) (fun y ↦ a y + if y = b then a c else 0) hV
      (by
        intro y hy
        have hyS := Finset.mem_of_mem_erase hy
        by_cases h : y = b
        · rw [ite_eq_left h, h]
          exact ⟨by linarith [(hq b hb).1, (hq c hc).1], hlt⟩
        · rw [ite_eq_right h, add_zero]
          exact ⟨(hq y hyS).1.le, (hq y hyS).2⟩)
      (by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' _ b, ite_eq_left hbS,
          Finset.sum_erase_add _ _ hc, hsum])
      (by
        intro y hy
        have hyS := Finset.mem_of_mem_erase hy
        by_cases h : y = b
        · rw [ite_eq_left h, ite_eq_left h, h]
          have h1 := sin_add_lt_sin_add_sin (hpi b hb).1 (hpi b hb).2 (hpi c hc).1 (hpi c hc).2
          rw [mul_add]
          nlinarith [ha b hb, ha c hc]
        · rw [ite_eq_right h, ite_eq_right h, add_zero, add_zero]
          exact ha y hyS)
      hbS
      (by
        rw [ite_eq_left rfl, ite_eq_left rfl]
        have h1 := sin_add_lt_sin_add_sin (hpi b hb).1 (hpi b hb).2 (hpi c hc).1 (hpi c hc).2
        rw [mul_add]
        nlinarith [ha b hb, ha c hc])
    refine ⟨Function.update τ c (τ b), ?_⟩
    have key : ∀ j, ∑ y ∈ S with Function.update τ c (τ b) y = j, a y =
        ∑ y ∈ S.erase c with τ y = j, (a y + if y = b then a c else 0) := by
      intro j
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.add_sum_erase S _ hc,
        Function.update_self]
      have e2 : ∀ y ∈ S.erase c, (if Function.update τ c (τ b) y = j then a y else 0) =
          if τ y = j then a y else 0 := fun y hy ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]
      rw [Finset.sum_congr rfl e2]
      have e3 : ∑ y ∈ S.erase c, (if τ y = j then a y + (if y = b then a c else 0) else 0) =
          ∑ y ∈ S.erase c, (if τ y = j then a y else 0) +
            ∑ y ∈ S.erase c, (if y = b then (if τ b = j then a c else 0) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases h2 : y = b
        · rw [h2]
          by_cases h1 : τ b = j <;> simp [h1]
        · simp [h2]
      rw [e3, Finset.sum_ite_eq' _ b, ite_eq_left hbS]
      ring
    simp only [key]
    exact hτ
  · push Not at hpair
    obtain ⟨b, hb⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
    have h3 : 2 < (S.erase b).card := by
      rw [Finset.card_erase_of_mem hb]
      omega
    obtain ⟨c, hc, d, hd, e, he, hcd, hce, hde⟩ := Finset.two_lt_card.1 h3
    rw [Finset.mem_erase] at hc hd he
    have hpos : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → V < a y + a z := by
      intro y hy z hz hyz
      have h1 := one_lt_sin_add_sin (hpi y hy).1 (hpi y hy).2 (hpi z hz).2
        (by nlinarith [hpair y hy z hz hyz, pi_pos])
      nlinarith [ha y hy, ha z hz]
    refine exists_lt_bestBlockValue_of_two S a ha0 {b, c} ?_ ?_
    · calc V < a b + a c := hpos b hb c hc.2 (Ne.symm hc.1)
        _ = ∑ y ∈ ({b, c} : Finset α), a y := (Finset.sum_pair (Ne.symm hc.1)).symm
        _ ≤ ∑ y ∈ S with y ∈ ({b, c} : Finset α), a y := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy ↦ ?_)
            fun y hy _ ↦ ha0 y (Finset.mem_filter.1 hy).1
          refine Finset.mem_filter.2 ⟨?_, hy⟩
          rcases Finset.mem_insert.1 hy with h | h
          · rw [h]
            exact hb
          · rw [Finset.mem_singleton.1 h]
            exact hc.2
    · calc V < a d + a e := hpos d hd.2 e he.2 hde
        _ = ∑ y ∈ ({d, e} : Finset α), a y := (Finset.sum_pair hde).symm
        _ ≤ ∑ y ∈ S with y ∉ ({b, c} : Finset α), a y := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy ↦ ?_)
            fun y hy _ ↦ ha0 y (Finset.mem_filter.1 hy).1
          rcases Finset.mem_insert.1 hy with h | h
          · rw [h, Finset.mem_filter]
            refine ⟨hd.2, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hd.1, hcd.symm⟩
          · rw [Finset.mem_singleton.1 h, Finset.mem_filter]
            refine ⟨he.2, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨he.1, hce.symm⟩

end B0068
