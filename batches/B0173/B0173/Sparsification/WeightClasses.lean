module

public import B0173.Sparsification.Merging
public import B0173.Sparsification.BiasedBipartiteSparsification

@[expose] public section

namespace B0173

open Finset Matrix

noncomputable section

variable {n : ℕ}

open scoped Classical in
def weightClass (κ W x : ℝ) : ℕ :=
  if h : ∃ j : ℕ, κ ^ (j + 1) * W < x then Nat.find h else 0

theorem weightClass_spec {κ W x : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) (hW : 0 < W) (hx : 0 < x)
    (hxW : x ≤ W) :
    κ ^ (weightClass κ W x + 1) * W < x ∧ x ≤ κ ^ weightClass κ W x * W := by
  classical
  have hex : ∃ j : ℕ, κ ^ (j + 1) * W < x := by
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos hx hW) hκ1
    refine ⟨j, ?_⟩
    have h1 : κ ^ (j + 1) ≤ κ ^ j := pow_le_pow_of_le_one hκ.le hκ1.le (Nat.le_succ j)
    rw [lt_div_iff₀ hW] at hj
    nlinarith
  unfold weightClass
  rw [dite_eq_left hex]
  refine ⟨Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
  · rw [h0, pow_zero, one_mul]
    exact hxW
  · have h1 := Nat.find_min hex (Nat.sub_lt h0 one_pos)
    rw [Nat.sub_add_cancel (show 1 ≤ Nat.find hex from h0)] at h1
    exact not_lt.1 h1

theorem heavyGraph_anti (w : Matrix (Fin n) (Fin n) ℝ) {τ τ' : ℝ} (h : τ' ≤ τ) :
    heavyGraph w τ ≤ heavyGraph w τ' := fun _ _ hij =>
  ⟨hij.1, hij.2.imp (le_trans h) (le_trans h)⟩

theorem sum_range_two_mul (f : ℕ → ℕ) (N : ℕ) :
    ∑ j ∈ range (2 * N), f j = ∑ k ∈ range N, f (2 * k) + ∑ k ∈ range N, f (2 * k + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, sum_range_succ]
    ring

theorem natLog_floor_add_one_le {A : ℝ} (hA : 1 ≤ A) (hn : 2 ≤ n) :
    (Nat.log 2 ⌊4 * A * n ^ 9⌋₊ + 1 : ℝ) ≤
      ((Real.log (4 * A) + 9) / Real.log 2 + 1) * Real.log (2 * n) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn9 : (1 : ℝ) ≤ (n : ℝ) ^ 9 := one_le_pow₀ (by linarith)
  have hR1 : (1 : ℝ) ≤ 4 * A * n ^ 9 := by nlinarith
  have hfl : ⌊4 * A * (n : ℝ) ^ 9⌋₊ ≠ 0 := (Nat.floor_pos.2 hR1).ne'
  have h1 := natLog_le_log_div hfl
  have h2 : Real.log (⌊4 * A * (n : ℝ) ^ 9⌋₊ : ℝ) ≤ Real.log (4 * A * n ^ 9) :=
    Real.log_le_log (by exact_mod_cast Nat.floor_pos.2 hR1) (Nat.floor_le (by linarith))
  have h3 : Real.log (4 * A * n ^ 9) = Real.log (4 * A) + 9 * Real.log n := by
    rw [Real.log_mul (ne_of_gt (by linarith)) (ne_of_gt (by linarith)), Real.log_pow]
    push_cast
    ring
  have h4 : Real.log n ≤ Real.log (2 * n) := Real.log_le_log (by linarith) (by linarith)
  have h5 : 0 ≤ Real.log (4 * A) := Real.log_nonneg (by linarith)
  have hL1 := one_le_log_two_mul hn
  have h6 : Real.log (4 * A) + 9 * Real.log n ≤ (Real.log (4 * A) + 9) * Real.log (2 * n) := by
    nlinarith [mul_le_mul_of_nonneg_left hL1 h5]
  rw [h3] at h2
  have h7 : (Nat.log 2 ⌊4 * A * (n : ℝ) ^ 9⌋₊ : ℝ) ≤
      (Real.log (4 * A) + 9) * Real.log (2 * n) / Real.log 2 :=
    h1.trans (div_le_div_of_nonneg_right (h2.trans h6) hl2.le)
  rw [add_mul, div_mul_eq_mul_div, one_mul]
  linarith

set_option maxHeartbeats 3200000 in
theorem biasedBipartiteSparsification : BiasedBipartiteSparsification := by
  classical
  intro K hK m
  have hC9 := boundedRatioConstant_pos K m
  have hCK := one_le_comparisonConstant K
  set A : ℝ := 60000 * K ^ 2 * comparisonConstant K with hA
  have hK2 : 1 ≤ K ^ 2 := by nlinarith
  have hA1 : 1 ≤ A := by nlinarith [mul_le_mul hK2 hCK zero_le_one (by linarith)]
  have hA0 : 0 < A := by linarith
  set cR : ℝ := (Real.log (4 * A) + 9) / Real.log 2 + 1 with hcR
  have hcR0 : 0 < cR := by
    have : 0 ≤ Real.log (4 * A) := Real.log_nonneg (by linarith)
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  refine ⟨800 * boundedRatioConstant K m * cR + 1, rfl, by positivity, ?_⟩
  intro n hn L α β hαβ w hw0 hwL ε hε hε1
  set C := 800 * boundedRatioConstant K m * cR + 1 with hC
  have hL1 := one_le_log_two_mul hn
  set ℓ := Real.log (2 * n) with hℓ
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hε2 : 0 < ε ^ 2 := by positivity
  have hC1 : 1 ≤ C := by
    have : 0 ≤ 800 * boundedRatioConstant K m * cR := by positivity
    linarith
  have hC0 : 0 < C := by linarith
  have hbound0 : 0 ≤ C * n * ℓ ^ 7 / ε ^ 2 := by positivity
  have hsc : ∀ v : Matrix (Fin n) (Fin n) ℝ, (supportCount v : ℝ) ≤ (n : ℝ) ^ 2 := by
    intro v
    have h1 : supportCount v ≤ n * n := by
      unfold supportCount
      exact (card_le_univ _).trans (by simp)
    have h2 : (supportCount v : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    nlinarith
  have hself : ∀ ν ψ, (1 - ε) * bipartiteEnergy (sideField L (α ν) (β ν)) w ψ ≤
        bipartiteEnergy (sideField L (α ν) (β ν)) w ψ ∧
      bipartiteEnergy (sideField L (α ν) (β ν)) w ψ ≤
        (1 + ε) * bipartiteEnergy (sideField L (α ν) (β ν)) w ψ := fun ν ψ => by
    have := bipartiteEnergy_nonneg (sideField L (α ν) (β ν)) hw0 ψ
    constructor <;> nlinarith
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    refine ⟨0, fun _ _ => le_rfl, fun _ _ _ => rfl, ?_, fun ν => Fin.elim0 ν⟩
    have : supportCount (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
      unfold supportCount
      simp
    rw [this, Nat.cast_zero]
    exact hbound0
  by_cases hsmall : ε * n < 1
  · refine ⟨w, hw0, fun _ _ h => h, (hsc w).trans ?_, hself⟩
    rw [le_div_iff₀ hε2]
    have h0 : 0 ≤ ε * n := by positivity
    have h1 : (n : ℝ) ^ 2 * ε ^ 2 < 1 := by
      nlinarith [mul_le_mul_of_nonneg_left hsmall.le h0]
    have h7 : 1 ≤ ℓ ^ 7 := one_le_pow₀ hL1
    have h2 : 1 * 1 * 1 ≤ C * n * ℓ ^ 7 :=
      mul_le_mul (mul_le_mul hC1 (by linarith) zero_le_one (by linarith)) h7 zero_le_one
        (mul_nonneg (by linarith) (by linarith))
    linarith
  rw [not_lt] at hsmall
  by_cases hwz : ∀ i j, w i j = 0
  · refine ⟨w, hw0, fun _ _ h => h, ?_, hself⟩
    have : supportCount w = 0 := by
      unfold supportCount
      rw [card_eq_zero, filter_eq_empty_iff]
      intro e _ h
      exact h.2 (hwz _ _)
    rw [this, Nat.cast_zero]
    exact hbound0
  simp only [not_forall] at hwz
  obtain ⟨i₀, j₀, hij₀⟩ := hwz
  have : NeZero n := ⟨by omega⟩
  set ν₀ : Fin m := ⟨0, hm⟩
  set W : ℝ := univ.sup' univ_nonempty (fun e : Fin n × Fin n => w e.1 e.2) with hWdef
  have hwW : ∀ i j, w i j ≤ W := fun i j =>
    le_sup' (fun e : Fin n × Fin n => w e.1 e.2) (mem_univ (i, j))
  have hW : 0 < W := lt_of_lt_of_le (lt_of_le_of_ne (hw0 i₀ j₀) (Ne.symm hij₀)) (hwW i₀ j₀)
  have hn7 : (1 : ℝ) ≤ (n : ℝ) ^ 7 := one_le_pow₀ (by linarith)
  set κ : ℝ := 1 / (4 * A * n ^ 7) with hκdef
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ < 1 := by
    rw [hκdef, div_lt_one (by positivity)]
    nlinarith
  set cls : Fin n × Fin n → ℕ := fun e => weightClass κ W (w e.1 e.2) with hclsdef
  have hcls : ∀ e : Fin n × Fin n, w e.1 e.2 ≠ 0 →
      κ ^ (cls e + 1) * W < w e.1 e.2 ∧ w e.1 e.2 ≤ κ ^ cls e * W := fun e h =>
    weightClass_spec hκ0 hκ1 hW (lt_of_le_of_ne (hw0 _ _) (Ne.symm h)) (hwW _ _)
  set N := univ.sup cls + 1 with hNdef
  have hclsN : ∀ e, cls e < 2 * N := fun e => by
    have := le_sup (f := cls) (mem_univ e)
    omega
  set I : ℕ → Finset (Fin n × Fin n) :=
    fun j => univ.filter fun e => w e.1 e.2 ≠ 0 ∧ cls e = j with hIdef
  set wj : ℕ → Matrix (Fin n) (Fin n) ℝ := fun j => restrictWeight w (I j) with hwjdef
  set τ : ℕ → ℝ := fun j => κ ^ j * W / κ with hτdef
  have hτ0 : ∀ j, 0 < τ j := fun j => by
    simp only [hτdef]
    positivity
  set G : ℕ → SimpleGraph (Fin n) := fun j => heavyGraph w (τ j) with hGdef
  set R : ℝ := 4 * A * n ^ 9 with hRdef
  have hRκ : R * κ = (n : ℝ) ^ 2 := by
    rw [hRdef, hκdef]
    field_simp
  have hdiag : ∀ i, w i i = 0 := fun i => by
    by_contra h
    exact (hwL i i h).2 (hwL i i h).1
  set D : ℕ → Fin m → ((Fin n → Fin 2) → ℂ) → ℝ := fun j ν ψ =>
    2 * comparisonConstant K * n / τ j * bipartiteEnergy (sideField L (α ν) (β ν)) w ψ with hDdef
  have hwjI : ∀ j i k, wj j i k ≠ 0 → (i, k) ∈ I j ∧ wj j i k = w i k := fun j i k h => by
    simp only [hwjdef, restrictWeight] at h ⊢
    by_cases hm' : (i, k) ∈ I j
    · rw [ite_eq_left hm']
      exact ⟨hm', rfl⟩
    · rw [ite_eq_right hm'] at h
      exact absurd rfl h
  have hwj0 : ∀ j i k, 0 ≤ wj j i k := fun j i k => by
    simp only [hwjdef, restrictWeight]
    split_ifs
    · exact hw0 i k
    · exact le_rfl
  have hwjz : ∀ j i k, w i k = 0 → wj j i k = 0 := fun j i k h => restrictWeight_eq_zero h _
  have hwjlow : ∀ j i k, wj j i k ≠ 0 → κ ^ (j + 1) * W < w i k := fun j i k h => by
    obtain ⟨hI, _⟩ := hwjI j i k h
    obtain ⟨hne, hc⟩ := (mem_filter.1 hI).2
    have := (hcls (i, k) hne).1
    rw [hc] at this
    exact this
  have hwjt : ∀ j i k, wj j i k ≤ κ ^ j * W := fun j i k => by
    by_cases h : wj j i k = 0
    · rw [h]
      positivity
    · obtain ⟨hI, he⟩ := hwjI j i k h
      obtain ⟨hne, hc⟩ := (mem_filter.1 hI).2
      have := (hcls (i, k) hne).2
      rw [hc] at this
      rw [he]
      exact this
  have hclass : ∀ j, ∃ w' : Matrix (Fin n) (Fin n) ℝ, (∀ i k, 0 ≤ w' i k) ∧
      (∀ i k, wj j i k = 0 → w' i k = 0) ∧
      (supportCount w' : ℝ) ≤ boundedRatioConstant K m *
        (2 * ((G j).connectedComponentMk '' (externalEndpoints (G j) (wj j) : Set (Fin n))).ncard) *
        ℓ ^ 6 * (Nat.log 2 ⌊R⌋₊ + 1) / (ε / 10) ^ 2 ∧
      ∀ ν ψ, (1 - ε / 4) * bipartiteEnergy (sideField L (α ν) (β ν)) (wj j) ψ -
            30000 * K ^ 2 * n ^ 2 * (κ ^ j * W) * D j ν ψ / ε ≤
          bipartiteEnergy (sideField L (α ν) (β ν)) w' ψ ∧
        bipartiteEnergy (sideField L (α ν) (β ν)) w' ψ ≤
          (1 + ε / 4) * bipartiteEnergy (sideField L (α ν) (β ν)) (wj j) ψ +
            30000 * K ^ 2 * n ^ 2 * (κ ^ j * W) * D j ν ψ / ε := by
    intro j
    refine exists_class_sparsifier (θ := κ * (κ ^ j * W)) (t := κ ^ j * W) (R := R) hK α β hαβ
      ν₀ hn (G j) (D j) ?_ (hwj0 j) ?_ (by positivity) ?_ (hwjt j) ?_ hε hε1
    · intro ν ψ x y hxy
      exact biasedEnergy_le_of_reachable hK (fun i => sideField_bounds
        ⟨(hαβ ν).1, (hαβ ν).2.1⟩ ⟨(hαβ ν).2.2.1, (hαβ ν).2.2.2⟩ i) hw0 hdiag (hτ0 j) hxy ψ
    · intro i k h
      exact hwL i k fun h0 => h (hwjz j i k h0)
    · intro i k h
      have := hwjlow j i k h
      rw [(hwjI j i k h).2, show κ * (κ ^ j * W) = κ ^ (j + 1) * W by ring]
      exact this.le
    · rw [show R * (κ * (κ ^ j * W)) = (R * κ) * (κ ^ j * W) by ring, hRκ]
  choose w'' hw''0 hw''z hw''c hw''E using hclass
  have hdis : ∀ j ∈ range (2 * N), ∀ j' ∈ range (2 * N), j ≠ j' → Disjoint (I j) (I j') := by
    intro j _ j' _ hjj
    rw [disjoint_left]
    intro e he he'
    exact hjj ((mem_filter.1 he).2.2.symm.trans (mem_filter.1 he').2.2)
  have hcov : (range (2 * N)).biUnion I = univ.filter fun e => w e.1 e.2 ≠ 0 := by
    ext e
    simp only [mem_biUnion, mem_range, mem_filter, mem_univ, true_and, hIdef]
    constructor
    · rintro ⟨j, _, h, _⟩
      exact h
    · intro h
      exact ⟨_, hclsN e, h, rfl⟩
  have hsplit : ∑ j ∈ range (2 * N), wj j = w := by
    simp only [hwjdef]
    rw [sum_restrictWeight w _ I hdis _ hcov, restrictWeight_univ]
  have hτ2 : ∀ j, τ (j + 2) = κ ^ (j + 1) * W := fun j => by
    simp only [hτdef]
    field_simp
    ring
  have hτanti : ∀ j, τ (j + 2) ≤ τ j := fun j => by
    simp only [hτdef]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hW.le) hκ0.le
    exact pow_le_pow_of_le_one hκ0.le hκ1.le (by omega)
  have hext : ∀ j, ∀ x ∈ externalEndpoints (G j) (wj j), ∃ y, (G (j + 2)).Reachable x y ∧
      ¬ (G j).Reachable x y := by
    intro j x hx
    obtain ⟨y, hy, hr⟩ := (mem_filter.1 hx).2
    refine ⟨y, SimpleGraph.Adj.reachable ⟨fun h => hr (h ▸ SimpleGraph.Reachable.refl x), ?_⟩, hr⟩
    rcases hy with hy | hy
    · left
      rw [hτ2]
      exact (hwjlow j x y hy).le
    · right
      rw [hτ2]
      exact (hwjlow j y x hy).le
  set T : ℕ → ℕ := fun j =>
    ((G j).connectedComponentMk '' (externalEndpoints (G j) (wj j) : Set (Fin n))).ncard with hTdef
  have hparity : ∀ π : ℕ, ∑ k ∈ range N, T (2 * k + π) ≤ 2 * n := by
    intro π
    refine sum_ncard_image_connectedComponent_le (fun k => G (2 * k + π)) (fun k => ?_)
      (fun k => externalEndpoints (G (2 * k + π)) (wj (2 * k + π))) (fun k x hx => ?_) N
    · simp only [hGdef]
      rw [show 2 * (k + 1) + π = 2 * k + π + 2 by ring]
      exact heavyGraph_anti w (hτanti _)
    · have := hext (2 * k + π) x hx
      rw [show 2 * (k + 1) + π = 2 * k + π + 2 by ring]
      exact this
  have hTsum : ∑ j ∈ range (2 * N), T j ≤ 4 * n := by
    rw [sum_range_two_mul]
    have h0 := hparity 0
    have h1 := hparity 1
    simp only [add_zero] at h0
    omega
  refine ⟨∑ j ∈ range (2 * N), w'' j, fun i k => ?_, fun i k h => ?_, ?_, fun ν ψ => ?_⟩
  · rw [Matrix.sum_apply]
    exact sum_nonneg fun j _ => hw''0 j i k
  · rw [Matrix.sum_apply]
    exact sum_eq_zero fun j _ => hw''z j i k (hwjz j i k h)
  · set B := boundedRatioConstant K m * ℓ ^ 6 * (Nat.log 2 ⌊R⌋₊ + 1) / (ε / 10) ^ 2 with hB
    have hB0 : 0 ≤ B := by positivity
    have hc1 : (supportCount (∑ j ∈ range (2 * N), w'' j) : ℝ) ≤
        ∑ j ∈ range (2 * N), (supportCount (w'' j) : ℝ) := by
      exact_mod_cast supportCount_sum_le_sum _ _
    have hc2 : ∀ j, (supportCount (w'' j) : ℝ) ≤ 2 * B * (T j : ℝ) := fun j => by
      refine (hw''c j).trans (le_of_eq ?_)
      simp only [hB, hTdef]
      ring
    have hc3 : (∑ j ∈ range (2 * N), (T j : ℝ)) ≤ 4 * n := by exact_mod_cast hTsum
    have hρ : (Nat.log 2 ⌊R⌋₊ + 1 : ℝ) ≤ cR * ℓ := natLog_floor_add_one_le hA1 hn
    calc (supportCount (∑ j ∈ range (2 * N), w'' j) : ℝ)
        ≤ ∑ j ∈ range (2 * N), 2 * B * (T j : ℝ) := hc1.trans (sum_le_sum fun j _ => hc2 j)
      _ = 2 * B * ∑ j ∈ range (2 * N), (T j : ℝ) := by rw [mul_sum]
      _ ≤ 2 * B * (4 * n) := mul_le_mul_of_nonneg_left hc3 (by positivity)
      _ = 800 * boundedRatioConstant K m * (Nat.log 2 ⌊R⌋₊ + 1) * n * ℓ ^ 6 / ε ^ 2 := by
          rw [hB]
          field_simp
          ring
      _ ≤ 800 * boundedRatioConstant K m * (cR * ℓ) * n * ℓ ^ 6 / ε ^ 2 := by
          gcongr
      _ ≤ C * n * ℓ ^ 7 / ε ^ 2 := by
          refine div_le_div_of_nonneg_right ?_ hε2.le
          rw [hC]
          have : 0 ≤ (n : ℝ) * ℓ ^ 7 := by positivity
          nlinarith
  · have herr : ∀ j, 30000 * K ^ 2 * n ^ 2 * (κ ^ j * W) * D j ν ψ / ε =
        A * n ^ 3 * κ * bipartiteEnergy (sideField L (α ν) (β ν)) w ψ / ε := fun j => by
      simp only [hDdef, hτdef, hA]
      field_simp
      ring
    set s := sideField L (α ν) (β ν) with hsdef
    set Q := bipartiteEnergy s w ψ with hQdef
    have hQ0 : 0 ≤ Q := bipartiteEnergy_nonneg s hw0 ψ
    have hQsum : Q = ∑ j ∈ range (2 * N), bipartiteEnergy s (wj j) ψ := by
      have := bipartiteEnergy_sum s (range (2 * N)) wj ψ
      rw [hsplit] at this
      exact this
    have hQ'sum : bipartiteEnergy s (∑ j ∈ range (2 * N), w'' j) ψ =
        ∑ j ∈ range (2 * N), bipartiteEnergy s (w'' j) ψ := bipartiteEnergy_sum s _ _ ψ
    set e₀ : ℝ := A * n ^ 3 * κ * Q / ε with he₀
    have he₀0 : 0 ≤ e₀ := by positivity
    have hper : ∀ j, (1 - ε / 4) * bipartiteEnergy s (wj j) ψ -
          (if (I j).Nonempty then e₀ else 0) ≤ bipartiteEnergy s (w'' j) ψ ∧
        bipartiteEnergy s (w'' j) ψ ≤ (1 + ε / 4) * bipartiteEnergy s (wj j) ψ +
          (if (I j).Nonempty then e₀ else 0) := by
      intro j
      by_cases hIj : (I j).Nonempty
      · rw [ite_eq_left hIj, ← herr j]
        exact hw''E j ν ψ
      · rw [ite_eq_right hIj]
        have hz : ∀ i k, wj j i k = 0 := fun i k => by
          by_contra h
          exact hIj ⟨_, (hwjI j i k h).1⟩
        have hz' : ∀ i k, w'' j i k = 0 := fun i k => hw''z j i k (hz i k)
        have e1 : bipartiteEnergy s (wj j) ψ = 0 := by
          rw [bipartiteEnergy_eq_sum_pairs]
          simp [hz]
        have e2 : bipartiteEnergy s (w'' j) ψ = 0 := by
          rw [bipartiteEnergy_eq_sum_pairs]
          simp [hz']
        rw [e1, e2]
        constructor <;> simp
    have hcardJ : ((range (2 * N)).filter fun j => (I j).Nonempty).card ≤ n ^ 2 := by
      calc _ ≤ ((univ.filter fun e : Fin n × Fin n => w e.1 e.2 ≠ 0).image cls).card := by
            refine card_le_card fun j hj => ?_
            obtain ⟨_, e, he⟩ := mem_filter.1 hj
            have := (mem_filter.1 he).2
            exact mem_image.2 ⟨e, mem_filter.2 ⟨mem_univ _, this.1⟩, this.2⟩
        _ ≤ (univ.filter fun e : Fin n × Fin n => w e.1 e.2 ≠ 0).card := card_image_le
        _ ≤ Fintype.card (Fin n × Fin n) := card_le_univ _
        _ = n ^ 2 := by
            simp only [Fintype.card_prod, Fintype.card_fin]
            ring
    have hsumerr : ∑ j ∈ range (2 * N), (if (I j).Nonempty then e₀ else 0) ≤ ε / 4 * Q := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have h1 : (((range (2 * N)).filter fun j => (I j).Nonempty).card : ℝ) ≤ (n : ℝ) ^ 2 := by
        exact_mod_cast hcardJ
      have h2 : (n : ℝ) ^ 2 * e₀ ≤ ε / 4 * Q := by
        have hk : A * (n : ℝ) ^ 5 * κ = 1 / (4 * n ^ 2) := by
          rw [hκdef]
          field_simp
        have e : (n : ℝ) ^ 2 * e₀ = A * n ^ 5 * κ * Q / ε := by
          rw [he₀]
          ring
        rw [e, hk, div_le_iff₀ hε]
        have hnε : 1 ≤ (n : ℝ) ^ 2 * ε ^ 2 := by
          nlinarith [mul_le_mul hsmall hsmall zero_le_one (by positivity)]
        have : 1 / (4 * (n : ℝ) ^ 2) * Q = Q / (4 * n ^ 2) := by ring
        rw [this, div_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hnε hQ0]
      calc _ ≤ (n : ℝ) ^ 2 * e₀ := mul_le_mul_of_nonneg_right h1 he₀0
        _ ≤ _ := h2
    rw [hQ'sum]
    constructor
    · have := sum_le_sum fun j (_ : j ∈ range (2 * N)) => (hper j).1
      rw [sum_sub_distrib, ← mul_sum, ← hQsum] at this
      nlinarith
    · have := sum_le_sum fun j (_ : j ∈ range (2 * N)) => (hper j).2
      rw [sum_add_distrib, ← mul_sum, ← hQsum] at this
      nlinarith

end

end B0173
