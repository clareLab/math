module

public import B0173.Graph.Cheeger
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace B0173

open Finset

noncomputable section

variable {n : ℕ}

def decompositionConductance (n : ℕ) : ℝ := 1 / (16 * Real.log (2 * n))

def degreePotential (n v : ℕ) : ℝ :=
  (if v = 0 then 0 else 1 + Real.log v) / (16 * Real.log (2 * n))

def cutPotential (n : ℕ) : ℝ := 2 * decompositionConductance n / Real.log 2

def inducedEdges (F : Finset (Fin n × Fin n)) (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  F.filter fun e => e.1 ∈ S ∧ e.2 ∈ S

def IsExpanderBlock (n : ℕ) (b : Finset (Fin n) × Finset (Fin n × Fin n)) : Prop :=
  b.2.Nonempty ∧ (∀ e ∈ b.2, e.1 ≠ e.2 ∧ e.1 ∈ b.1 ∧ e.2 ∈ b.1) ∧
    HasConductance b.1 b.2 (decompositionConductance n) ∧
    ∀ x ∈ b.1, (b.2.card : ℝ) / (16 * b.1.card * Real.log (2 * n)) ≤ vertexDegree b.2 x

def IsRoundDecomposition (n : ℕ) (U : Finset (Fin n)) (F : Finset (Fin n × Fin n))
    (B : Finset (Finset (Fin n) × Finset (Fin n × Fin n))) : Prop :=
  (∀ b ∈ B, IsExpanderBlock n b ∧ b.1 ⊆ U ∧ b.2 ⊆ F) ∧
    ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → Disjoint b.1 b'.1

theorem log_two_mul_pos (hn : 2 ≤ n) : 0 < Real.log (2 * n) := by
  apply Real.log_pos
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

theorem degreePotential_nonneg (hn : 2 ≤ n) (v : ℕ) : 0 ≤ degreePotential n v := by
  have hL := log_two_mul_pos hn
  unfold degreePotential
  split_ifs with hv
  · simp
  · have : 0 ≤ Real.log v := Real.log_natCast_nonneg v
    positivity

theorem degreePotential_succ (hn : 2 ≤ n) (v : ℕ) :
    degreePotential n v + 1 / (16 * ((v + 1 : ℕ) : ℝ) * Real.log (2 * n)) ≤
      degreePotential n (v + 1) := by
  have hL := log_two_mul_pos hn
  unfold degreePotential
  rw [ite_eq_right (Nat.succ_ne_zero v)]
  have e : 1 / (16 * ((v + 1 : ℕ) : ℝ) * Real.log (2 * n)) =
      (1 / ((v : ℝ) + 1)) / (16 * Real.log (2 * n)) := by
    push_cast
    field_simp
  rw [e, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  push_cast
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · simp
  · rw [ite_eq_right hv.ne']
    have hvR : (0 : ℝ) < v := by exact_mod_cast hv
    have h1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < ((v : ℝ) + 1) / v by positivity)
    rw [Real.log_div (by positivity) hvR.ne', inv_div] at h1
    have e2 : 1 - (v : ℝ) / (v + 1) = 1 / (v + 1) := by
      field_simp
      ring
    linarith

theorem degreePotential_mono (hn : 2 ≤ n) {v v' : ℕ} (h : v ≤ v') :
    degreePotential n v ≤ degreePotential n v' := by
  have hL := log_two_mul_pos hn
  induction v', h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    refine ih.trans (le_trans ?_ (degreePotential_succ hn m))
    have : 0 ≤ 1 / (16 * ((m + 1 : ℕ) : ℝ) * Real.log (2 * n)) := by positivity
    linarith

theorem potential_le_half (hn : 2 ≤ n) {k e : ℕ} (hk : k ≤ n) (he1 : 1 ≤ e) (he : e ≤ n * n) :
    degreePotential n k + cutPotential n * Real.log (2 * e) ≤ 1 / 2 := by
  have hL := log_two_mul_pos hn
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hl2p : 0 < Real.log 2 := by linarith
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hsplit : Real.log (2 * n) = Real.log 2 + Real.log n :=
    Real.log_mul (by norm_num) (by positivity)
  have h1 : degreePotential n k ≤ 1 / (16 * Real.log 2) := by
    refine (degreePotential_mono hn hk).trans ?_
    unfold degreePotential
    rw [ite_eq_right (by omega)]
    rw [div_le_div_iff₀ (by positivity) (by positivity), hsplit]
    nlinarith
  have heR : (1 : ℝ) ≤ e := by exact_mod_cast he1
  have heR' : (e : ℝ) ≤ n * n := by exact_mod_cast he
  have h2 : Real.log (2 * e) ≤ 2 * Real.log (2 * n) := by
    have e2 : Real.log ((2 * n) ^ 2) = 2 * Real.log (2 * n) := by
      rw [Real.log_pow]
      norm_num
    rw [← e2]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have h3 : cutPotential n * Real.log (2 * e) ≤ 1 / (4 * Real.log 2) := by
    unfold cutPotential decompositionConductance
    have hlog0 : 0 ≤ Real.log (2 * e) := Real.log_nonneg (by linarith)
    calc 2 * (1 / (16 * Real.log (2 * n))) / Real.log 2 * Real.log (2 * e) ≤
          2 * (1 / (16 * Real.log (2 * n))) / Real.log 2 * (2 * Real.log (2 * n)) := by
          gcongr
      _ = 1 / (4 * Real.log 2) := by
          field_simp
          ring
  have h4 : 1 / (16 * Real.log 2) + 1 / (4 * Real.log 2) ≤ 1 / 2 := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
      (by norm_num)]
    nlinarith
  linarith

theorem vertexVolume_eq_sum (F : Finset (Fin n × Fin n)) (hloop : ∀ e ∈ F, e.1 ≠ e.2)
    (S : Finset (Fin n)) :
    vertexVolume F S = ∑ e ∈ F, ((if e.1 ∈ S then 1 else 0) + (if e.2 ∈ S then 1 else 0)) := by
  unfold vertexVolume vertexDegree
  simp only [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  have h : ∀ x, (if e.1 = x ∨ e.2 = x then 1 else 0) =
      (if e.1 = x then 1 else 0) + (if e.2 = x then 1 else 0) := by
    intro x
    by_cases h1 : e.1 = x <;> by_cases h2 : e.2 = x
    · exact absurd (h1.trans h2.symm) (hloop e he)
    all_goals simp [h1, h2]
  simp only [h, sum_add_distrib, sum_ite_eq]

theorem vertexVolume_eq_two_mul (F : Finset (Fin n × Fin n)) (hloop : ∀ e ∈ F, e.1 ≠ e.2)
    {U : Finset (Fin n)} (hFU : ∀ e ∈ F, e.1 ∈ U ∧ e.2 ∈ U) : vertexVolume F U = 2 * F.card := by
  rw [vertexVolume_eq_sum F hloop, card_eq_sum_ones, mul_sum]
  refine sum_congr rfl fun e he => ?_
  rw [ite_eq_left (hFU e he).1, ite_eq_left (hFU e he).2]
  norm_num

theorem vertexVolume_eq_induced (F : Finset (Fin n × Fin n)) (hloop : ∀ e ∈ F, e.1 ≠ e.2)
    (S : Finset (Fin n)) :
    vertexVolume F S = 2 * (inducedEdges F S).card + edgeBoundary F S := by
  rw [vertexVolume_eq_sum F hloop, inducedEdges, edgeBoundary, card_eq_sum_ones,
    card_eq_sum_ones, sum_filter, sum_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases h1 : e.1 ∈ S <;> by_cases h2 : e.2 ∈ S <;> simp [h1, h2]

theorem mul_log_two_mul_le {a b : ℕ} (h : a ≤ b) :
    (a : ℝ) * Real.log (2 * a) ≤ b * Real.log (2 * b) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [Nat.cast_zero, zero_mul]
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    · have : (1 : ℝ) ≤ b := by exact_mod_cast hb
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * b by linarith)
      positivity
  · have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hab : (a : ℝ) ≤ b := by exact_mod_cast h
    have h1 : Real.log (2 * a) ≤ Real.log (2 * b) := Real.log_le_log (by positivity) (by linarith)
    have h2 : 0 ≤ Real.log (2 * a) := Real.log_nonneg (by linarith)
    nlinarith

set_option maxHeartbeats 3200000 in
theorem exists_expander_round (hn : 2 ≤ n) (k : ℕ) :
    ∀ (U : Finset (Fin n)) (F : Finset (Fin n × Fin n)), U.card = k →
      (∀ e ∈ F, e.1 ≠ e.2) → (∀ e ∈ F, e.1 ∈ U ∧ e.2 ∈ U) →
      ∃ B, IsRoundDecomposition n U F B ∧ ((F \ B.biUnion Prod.snd).card : ℝ) ≤
        F.card * (degreePotential n k + cutPotential n * Real.log (2 * F.card)) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro U F hk hloop hFU
  have hL := log_two_mul_pos hn
  set φ := decompositionConductance n with hφ
  have hφ0 : 0 < φ := by
    rw [hφ, decompositionConductance]
    positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set β := cutPotential n with hβdef
  have hβ : β * Real.log 2 = 2 * φ := by
    rw [hβdef, cutPotential, ← hφ]
    field_simp
  have hβ0 : 0 ≤ β := by
    rw [hβdef, cutPotential, ← hφ]
    positivity
  have hk0 := degreePotential_nonneg hn k
  rcases F.eq_empty_or_nonempty with hF | hF
  · refine ⟨∅, ⟨fun b hb => absurd hb (notMem_empty b), fun b hb => absurd hb (notMem_empty b)⟩,
      ?_⟩
    rw [hF]
    simp
  set U' := U.filter fun x => 1 ≤ vertexDegree F x with hU'
  have hdeg1 : ∀ e ∈ F, 1 ≤ vertexDegree F e.1 ∧ 1 ≤ vertexDegree F e.2 := fun e he =>
    ⟨card_pos.2 ⟨e, mem_filter.2 ⟨he, Or.inl rfl⟩⟩, card_pos.2 ⟨e, mem_filter.2 ⟨he, Or.inr rfl⟩⟩⟩
  have hFU' : ∀ e ∈ F, e.1 ∈ U' ∧ e.2 ∈ U' := fun e he =>
    ⟨mem_filter.2 ⟨(hFU e he).1, (hdeg1 e he).1⟩, mem_filter.2 ⟨(hFU e he).2, (hdeg1 e he).2⟩⟩
  have hU'U : U' ⊆ U := filter_subset _ _
  have hU'k : U'.card ≤ k := hk ▸ card_le_card hU'U
  set e := F.card with he
  have he1 : 1 ≤ e := card_pos.2 hF
  have heR : (1 : ℝ) ≤ e := by exact_mod_cast he1
  have hlogpos : Real.log 2 ≤ Real.log (2 * e) := Real.log_le_log (by norm_num) (by linarith)
  by_cases hlow : ∃ x ∈ U', (vertexDegree F x : ℝ) < e / (16 * U'.card * Real.log (2 * n))
  · obtain ⟨x, hxU', hx⟩ := hlow
    set F₁ := F.filter fun f => ¬ (f.1 = x ∨ f.2 = x) with hF₁
    set U₁ := U'.erase x with hU₁
    have hlt : U₁.card < k := (card_erase_lt_of_mem hxU').trans_le hU'k
    obtain ⟨B, hB, hD⟩ := ih _ hlt U₁ F₁ rfl (fun f hf => hloop f (mem_filter.1 hf).1)
      (fun f hf => by
        obtain ⟨hfF, hfx⟩ := mem_filter.1 hf
        push Not at hfx
        exact ⟨mem_erase.2 ⟨hfx.1, (hFU' f hfF).1⟩, mem_erase.2 ⟨hfx.2, (hFU' f hfF).2⟩⟩)
    refine ⟨B, ⟨fun b hb => ⟨(hB.1 b hb).1,
      (hB.1 b hb).2.1.trans ((erase_subset _ _).trans hU'U),
      (hB.1 b hb).2.2.trans (filter_subset _ _)⟩, hB.2⟩, ?_⟩
    have hsub : F \ B.biUnion Prod.snd ⊆
        F.filter (fun f => f.1 = x ∨ f.2 = x) ∪ (F₁ \ B.biUnion Prod.snd) := by
      intro f hf
      obtain ⟨hfF, hfB⟩ := mem_sdiff.1 hf
      by_cases h : f.1 = x ∨ f.2 = x
      · exact mem_union_left _ (mem_filter.2 ⟨hfF, h⟩)
      · exact mem_union_right _ (mem_sdiff.2 ⟨mem_filter.2 ⟨hfF, h⟩, hfB⟩)
    have hc1 := (card_le_card hsub).trans (card_union_le _ _)
    have hsplit : (F.filter (fun f => f.1 = x ∨ f.2 = x)).card + F₁.card = e :=
      card_filter_add_card_filter_not _
    have hdegx : (F.filter (fun f => f.1 = x ∨ f.2 = x)).card = vertexDegree F x := rfl
    have hU₁c : U₁.card + 1 = U'.card := card_erase_add_one hxU'
    have hτ := degreePotential_succ hn U₁.card
    rw [hU₁c] at hτ
    have hmono := degreePotential_mono hn hU'k
    have hh₁ := degreePotential_nonneg hn U₁.card
    have hF₁e : F₁.card ≤ e := by omega
    have hF₁R : (F₁.card : ℝ) ≤ e := by exact_mod_cast hF₁e
    have hA : (F₁.card : ℝ) * degreePotential n U₁.card ≤ e * degreePotential n U₁.card :=
      mul_le_mul_of_nonneg_right hF₁R hh₁
    have hBb : (e : ℝ) * (degreePotential n U₁.card +
        1 / (16 * (U'.card : ℝ) * Real.log (2 * n))) ≤ e * degreePotential n k :=
      mul_le_mul_of_nonneg_left (hτ.trans hmono) (by positivity)
    have hC : β * (F₁.card * Real.log (2 * F₁.card)) ≤ β * (e * Real.log (2 * e)) :=
      mul_le_mul_of_nonneg_left (mul_log_two_mul_le hF₁e) hβ0
    have hx' : (vertexDegree F x : ℝ) <
        e * (1 / (16 * (U'.card : ℝ) * Real.log (2 * n))) := by
      rw [mul_one_div]
      exact hx
    have hc1R : ((F \ B.biUnion Prod.snd).card : ℝ) ≤
        (vertexDegree F x : ℝ) + ((F₁ \ B.biUnion Prod.snd).card : ℝ) := by
      rw [← hdegx]
      exact_mod_cast hc1
    have hD' : ((F₁ \ B.biUnion Prod.snd).card : ℝ) ≤ F₁.card * degreePotential n U₁.card +
        β * (F₁.card * Real.log (2 * F₁.card)) := by
      have := hD
      rw [mul_add] at this
      linarith
    linarith
  · push Not at hlow
    by_cases hcut : ∃ S ⊆ U', 2 * vertexVolume F S ≤ vertexVolume F U' ∧
        (edgeBoundary F S : ℝ) < φ * vertexVolume F S
    · obtain ⟨S, hSU', hSvol, hSc⟩ := hcut
      set T := U' \ S with hT
      set FS := inducedEdges F S with hFS
      set FT := inducedEdges F T with hFT
      have hvolU' : vertexVolume F U' = 2 * e := vertexVolume_eq_two_mul F hloop hFU'
      have hvolS : vertexVolume F S = 2 * FS.card + edgeBoundary F S :=
        vertexVolume_eq_induced F hloop S
      have hvolT : vertexVolume F T = 2 * FT.card + edgeBoundary F T :=
        vertexVolume_eq_induced F hloop T
      have hbd : edgeBoundary F T = edgeBoundary F S := by
        unfold edgeBoundary
        congr 1
        refine filter_congr fun f hf => ?_
        have h1 := (hFU' f hf).1
        have h2 := (hFU' f hf).2
        simp only [hT, mem_sdiff]
        by_cases a1 : f.1 ∈ S <;> by_cases a2 : f.2 ∈ S <;> simp [a1, a2, h1, h2]
      have hvolsum : vertexVolume F U' = vertexVolume F S + vertexVolume F T := by
        unfold vertexVolume
        rw [← sum_union disjoint_sdiff, union_sdiff_of_subset hSU']
      have hSne : S.Nonempty := by
        rcases S.eq_empty_or_nonempty with h | h
        · rw [h] at hSc
          simp only [vertexVolume, sum_empty, Nat.cast_zero, mul_zero] at hSc
          exact absurd hSc (not_lt.2 (Nat.cast_nonneg _))
        · exact h
      have hTne : T.Nonempty := by
        rcases T.eq_empty_or_nonempty with h | h
        · have hSU : S = U' := by
            refine subset_antisymm hSU' fun x hx => ?_
            by_contra hxS
            have : x ∈ T := mem_sdiff.2 ⟨hx, hxS⟩
            rw [h] at this
            exact notMem_empty x this
          rw [hSU, hvolU'] at hSvol
          omega
        · exact h
      have hSk : S.card < k := by
        refine lt_of_lt_of_le (card_lt_card ⟨hSU', fun h => ?_⟩) hU'k
        obtain ⟨y, hy⟩ := hTne
        exact (mem_sdiff.1 hy).2 (h (mem_sdiff.1 hy).1)
      have hTk : T.card < k := by
        refine lt_of_lt_of_le (card_lt_card ⟨sdiff_subset, fun h => ?_⟩) hU'k
        obtain ⟨y, hy⟩ := hSne
        exact (mem_sdiff.1 (h (hSU' hy))).2 hy
      obtain ⟨BS, hBS, hDS⟩ := ih _ hSk S FS rfl (fun f hf => hloop f (mem_filter.1 hf).1)
        (fun f hf => (mem_filter.1 hf).2)
      obtain ⟨BT, hBT, hDT⟩ := ih _ hTk T FT rfl (fun f hf => hloop f (mem_filter.1 hf).1)
        (fun f hf => (mem_filter.1 hf).2)
      have hST : Disjoint S T := disjoint_sdiff
      have hne1 : ∀ b ∈ BS, b.1.Nonempty := fun b hb => by
        obtain ⟨f, hf⟩ := (hBS.1 b hb).1.1
        exact ⟨f.1, ((hBS.1 b hb).1.2.1 f hf).2.1⟩
      have hcross : ∀ b ∈ BS, ∀ b' ∈ BT, Disjoint b.1 b'.1 := fun b hb b' hb' =>
        disjoint_of_subset_left (hBS.1 b hb).2.1
          (disjoint_of_subset_right (hBT.1 b' hb').2.1 hST)
      refine ⟨BS ∪ BT, ⟨fun b hb => ?_, fun b hb b' hb' hbb => ?_⟩, ?_⟩
      · rcases mem_union.1 hb with h | h
        · exact ⟨(hBS.1 b h).1, (hBS.1 b h).2.1.trans (hSU'.trans hU'U),
            (hBS.1 b h).2.2.trans (filter_subset _ _)⟩
        · exact ⟨(hBT.1 b h).1, (hBT.1 b h).2.1.trans (sdiff_subset.trans hU'U),
            (hBT.1 b h).2.2.trans (filter_subset _ _)⟩
      · rcases mem_union.1 hb with h | h <;> rcases mem_union.1 hb' with h' | h'
        · exact hBS.2 b h b' h' hbb
        · exact hcross b h b' h'
        · exact (hcross b' h' b h).symm
        · exact hBT.2 b h b' h' hbb
      · have hsub : F \ (BS ∪ BT).biUnion Prod.snd ⊆
            (F.filter fun f => (f.1 ∈ S ∧ f.2 ∉ S) ∨ (f.1 ∉ S ∧ f.2 ∈ S)) ∪
              (FS \ BS.biUnion Prod.snd) ∪ (FT \ BT.biUnion Prod.snd) := by
          intro f hf
          obtain ⟨hfF, hfB⟩ := mem_sdiff.1 hf
          rw [union_biUnion, mem_union, not_or] at hfB
          have h1 := (hFU' f hfF).1
          have h2 := (hFU' f hfF).2
          by_cases a1 : f.1 ∈ S <;> by_cases a2 : f.2 ∈ S
          · exact mem_union_left _ (mem_union_right _
              (mem_sdiff.2 ⟨mem_filter.2 ⟨hfF, a1, a2⟩, hfB.1⟩))
          · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hfF, Or.inl ⟨a1, a2⟩⟩))
          · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hfF, Or.inr ⟨a1, a2⟩⟩))
          · exact mem_union_right _ (mem_sdiff.2 ⟨mem_filter.2 ⟨hfF, mem_sdiff.2 ⟨h1, a1⟩,
              mem_sdiff.2 ⟨h2, a2⟩⟩, hfB.2⟩)
        have hc := (card_le_card hsub).trans ((card_union_le _ _).trans
          (Nat.add_le_add_right (card_union_le _ _) _))
        have hcard : ((F \ (BS ∪ BT).biUnion Prod.snd).card : ℝ) ≤ edgeBoundary F S +
            (FS \ BS.biUnion Prod.snd).card + (FT \ BT.biUnion Prod.snd).card := by
          exact_mod_cast hc
        have heq : e = edgeBoundary F S + FS.card + FT.card := by omega
        have hSe : 2 * FS.card + edgeBoundary F S ≤ e := by omega
        set c := edgeBoundary F S with hcdef
        set a := FS.card with hadef
        set b := FT.card with hbdef
        have heqR : (e : ℝ) = c + a + b := by exact_mod_cast heq
        have hSeR : (2 * a + c : ℝ) ≤ e := by exact_mod_cast hSe
        have hScR : (c : ℝ) < φ * (2 * a + c) := by
          rw [hvolS] at hSc
          push_cast at hSc
          exact hSc
        have hmS := degreePotential_mono hn (show S.card ≤ k by omega)
        have hmT := degreePotential_mono hn (show T.card ≤ k by omega)
        have hhS := degreePotential_nonneg hn S.card
        have hhT := degreePotential_nonneg hn T.card
        have haR : (0 : ℝ) ≤ a := Nat.cast_nonneg _
        have hbR : (0 : ℝ) ≤ b := Nat.cast_nonneg _
        have hcR : (0 : ℝ) ≤ c := Nat.cast_nonneg _
        have P1 : (a : ℝ) * degreePotential n S.card ≤ a * degreePotential n k :=
          mul_le_mul_of_nonneg_left hmS haR
        have P2 : (b : ℝ) * degreePotential n T.card ≤ b * degreePotential n k :=
          mul_le_mul_of_nonneg_left hmT hbR
        have P3 : β * (a * Real.log (2 * a)) ≤ β * (a * (Real.log (2 * e) - Real.log 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ hβ0
          rcases Nat.eq_zero_or_pos a with h0 | h0
          · rw [h0]
            simp
          · have h0R : (1 : ℝ) ≤ a := by exact_mod_cast h0
            have : Real.log (2 * a) + Real.log 2 ≤ Real.log (2 * e) := by
              rw [← Real.log_mul (by positivity) (by norm_num)]
              exact Real.log_le_log (by positivity) (by linarith)
            exact mul_le_mul_of_nonneg_left (by linarith) haR
        have P4 : β * (b * Real.log (2 * b)) ≤ β * (b * Real.log (2 * e)) := by
          refine mul_le_mul_of_nonneg_left ?_ hβ0
          rcases Nat.eq_zero_or_pos b with h0 | h0
          · rw [h0]
            simp
          · have h0R : (1 : ℝ) ≤ b := by exact_mod_cast h0
            have hbe : (b : ℝ) ≤ e := by exact_mod_cast (show b ≤ e by omega)
            exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) hbR
        have P3' : β * (a * Real.log (2 * a)) ≤ β * (a * Real.log (2 * e)) - 2 * φ * a := by
          have h := P3
          rw [show β * (a * (Real.log (2 * e) - Real.log 2)) =
              β * (a * Real.log (2 * e)) - (β * Real.log 2) * a by ring,
            hβ] at h
          exact h
        have P6 : 0 ≤ φ * c := mul_nonneg hφ0.le hcR
        have P5 : c * (2 * φ) ≤ c * (degreePotential n k + β * Real.log (2 * e)) := by
          refine mul_le_mul_of_nonneg_left ?_ hcR
          have : β * Real.log 2 ≤ β * Real.log (2 * e) := mul_le_mul_of_nonneg_left hlogpos hβ0
          linarith
        have hDS' : ((FS \ BS.biUnion Prod.snd).card : ℝ) ≤
            a * degreePotential n S.card + β * (a * Real.log (2 * a)) := by
          have := hDS
          rw [mul_add] at this
          linarith
        have hDT' : ((FT \ BT.biUnion Prod.snd).card : ℝ) ≤
            b * degreePotential n T.card + β * (b * Real.log (2 * b)) := by
          have := hDT
          rw [mul_add] at this
          linarith
        have hexp : (e : ℝ) * (degreePotential n k + β * Real.log (2 * e)) =
            (c + a + b) * (degreePotential n k + β * Real.log (2 * e)) := by
          rw [← heqR]
        linarith
    · push Not at hcut
      refine ⟨{(U', F)}, ⟨fun b hb => ?_, fun b hb b' hb' hbb => ?_⟩, ?_⟩
      · rw [mem_singleton] at hb
        subst hb
        refine ⟨⟨hF, fun f hf => ⟨hloop f hf, hFU' f hf⟩, fun S hS hvol => hcut S hS hvol,
          fun x hx => hlow x hx⟩, hU'U, subset_rfl⟩
      · rw [mem_singleton] at hb hb'
        exact absurd (hb.trans hb'.symm) hbb
      · rw [singleton_biUnion, sdiff_self, bot_eq_empty, card_empty, Nat.cast_zero]
        have : 0 ≤ β * Real.log (2 * e) :=
          mul_nonneg hβ0 (le_trans hl2.le hlogpos)
        positivity

theorem exists_expander_decomposition (hn : 2 ≤ n) (k : ℕ) :
    ∀ (U : Finset (Fin n)) (F : Finset (Fin n × Fin n)), F.card = k →
      (∀ e ∈ F, e.1 ≠ e.2) → (∀ e ∈ F, e.1 ∈ U ∧ e.2 ∈ U) →
      ∃ B : Finset (Finset (Fin n) × Finset (Fin n × Fin n)),
        (∀ b ∈ B, IsExpanderBlock n b ∧ b.1 ⊆ U ∧ b.2 ⊆ F) ∧
        (∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → Disjoint b.2 b'.2) ∧ B.biUnion Prod.snd = F ∧
        ∑ b ∈ B, b.1.card ≤ Nat.log 2 (2 * F.card) * U.card := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro U F hk hloop hFU
  rcases F.eq_empty_or_nonempty with hF | hF
  · refine ⟨∅, fun b hb => absurd hb (notMem_empty b), fun b hb => absurd hb (notMem_empty b),
      by rw [hF, biUnion_empty], by simp⟩
  obtain ⟨B₀, hB₀, hD₀⟩ := exists_expander_round hn U.card U F rfl hloop hFU
  have he1 : 1 ≤ F.card := card_pos.2 hF
  have hUn : U.card ≤ n := by
    have := card_le_univ U
    rwa [Fintype.card_fin] at this
  have hFn : F.card ≤ n * n := by
    have := card_le_univ F
    rwa [Fintype.card_prod, Fintype.card_fin] at this
  have hhalf := potential_le_half hn hUn he1 hFn
  set D := F \ B₀.biUnion Prod.snd with hD
  have hDle : 2 * D.card ≤ F.card := by
    have h1 : (D.card : ℝ) ≤ F.card * (1 / 2) :=
      hD₀.trans (mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg _))
    have h2 : ((2 * D.card : ℕ) : ℝ) ≤ F.card := by
      push_cast
      linarith
    exact_mod_cast h2
  have hlt : D.card < k := by omega
  obtain ⟨B₁, hB₁, hdis₁, hcov₁, hsum₁⟩ := ih _ hlt U D rfl
    (fun f hf => hloop f (mem_sdiff.1 hf).1) (fun f hf => hFU f (mem_sdiff.1 hf).1)
  have hedge₀ : ∀ b ∈ B₀, ∀ b' ∈ B₀, b ≠ b' → Disjoint b.2 b'.2 := by
    intro b hb b' hb' hbb
    rw [disjoint_left]
    intro f hf hf'
    have h1 := ((hB₀.1 b hb).1.2.1 f hf).2.1
    have h2 := ((hB₀.1 b' hb').1.2.1 f hf').2.1
    exact disjoint_left.1 (hB₀.2 b hb b' hb' hbb) h1 h2
  have hcross : ∀ b ∈ B₀, ∀ b' ∈ B₁, Disjoint b.2 b'.2 := by
    intro b hb b' hb'
    rw [disjoint_left]
    intro f hf hf'
    have h1 : f ∈ B₀.biUnion Prod.snd := mem_biUnion.2 ⟨b, hb, hf⟩
    have h2 := (hB₁ b' hb').2.2 hf'
    exact (mem_sdiff.1 h2).2 h1
  refine ⟨B₀ ∪ B₁, fun b hb => ?_, fun b hb b' hb' hbb => ?_, ?_, ?_⟩
  · rcases mem_union.1 hb with h | h
    · exact (hB₀.1 b h)
    · exact ⟨(hB₁ b h).1, (hB₁ b h).2.1, (hB₁ b h).2.2.trans sdiff_subset⟩
  · rcases mem_union.1 hb with h | h <;> rcases mem_union.1 hb' with h' | h'
    · exact hedge₀ b h b' h' hbb
    · exact hcross b h b' h'
    · exact (hcross b' h' b h).symm
    · exact hdis₁ b h b' h' hbb
  · rw [union_biUnion, hcov₁, hD, union_sdiff_of_subset]
    intro f hf
    obtain ⟨b, hb, hfb⟩ := mem_biUnion.1 hf
    exact (hB₀.1 b hb).2.2 hfb
  · have hs₀ : ∑ b ∈ B₀, b.1.card ≤ U.card := by
      rw [← card_biUnion hB₀.2]
      refine card_le_card fun x hx => ?_
      obtain ⟨b, hb, hxb⟩ := mem_biUnion.1 hx
      exact (hB₀.1 b hb).2.1 hxb
    have hlog : 1 + Nat.log 2 (2 * D.card) ≤ Nat.log 2 (2 * F.card) := by
      rcases Nat.eq_zero_or_pos D.card with h0 | h0
      · rw [h0, mul_zero, Nat.log_zero_right]
        have : 1 ≤ Nat.log 2 (2 * F.card) :=
          Nat.le_log_of_pow_le (by norm_num) (by rw [pow_one]; omega)
        omega
      · have e1 : Nat.log 2 (2 * D.card * 2) = Nat.log 2 (2 * D.card) + 1 :=
          Nat.log_mul_base (by norm_num) (by omega)
        have e2 : Nat.log 2 (2 * D.card * 2) ≤ Nat.log 2 (2 * F.card) :=
          Nat.log_mono_right (by omega)
        omega
    have hu := sum_union_inter (s₁ := B₀) (s₂ := B₁) (f := fun b => b.1.card)
    calc ∑ b ∈ B₀ ∪ B₁, b.1.card ≤ ∑ b ∈ B₀, b.1.card + ∑ b ∈ B₁, b.1.card := by omega
      _ ≤ U.card + Nat.log 2 (2 * D.card) * U.card := Nat.add_le_add hs₀ hsum₁
      _ = (1 + Nat.log 2 (2 * D.card)) * U.card := by ring
      _ ≤ Nat.log 2 (2 * F.card) * U.card := Nat.mul_le_mul_right _ hlog

end

end B0173
