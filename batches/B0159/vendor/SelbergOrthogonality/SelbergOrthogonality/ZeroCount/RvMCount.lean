module

public import SelbergOrthogonality.ZeroCount.RvMConj
public import SelbergOrthogonality.ZeroCount.RvMLocal

@[expose] public section

noncomputable section

open Complex Filter Topology Set
open scoped ComplexConjugate

namespace Selberg.ZeroCount

section Strip

variable {f : ℂ → ℂ}

theorem strip_finite (hf : Differentiable ℂ f) {c : ℂ} (hc : f c ≠ 0)
    (hz : ∀ s, f s = 0 → 0 ≤ s.re ∧ s.re ≤ 1) (t₀ t₁ : ℝ) :
    {ρ : ℂ | f ρ = 0 ∧ t₀ ≤ ρ.im ∧ ρ.im ≤ t₁}.Finite := by
  refine (finite_zeros_compact hf hc ((isCompact_uIcc (a := (0 : ℝ)) (b := 1)).reProdIm
    (isCompact_uIcc (a := t₀) (b := t₁)))).subset fun ρ hρ => ⟨?_, hρ.1⟩
  obtain ⟨h0, h1, h2⟩ := hρ
  obtain ⟨r0, r1⟩ := hz ρ h0
  exact Complex.mem_reProdIm.mpr ⟨Set.mem_uIcc_of_le r0 r1, Set.mem_uIcc_of_le h1 h2⟩

open Classical in
theorem zerosIn_eq_finset {Z : Finset ℂ} {t₀ U : ℝ}
    (hZ : ∀ ρ, f ρ = 0 → t₀ ≤ ρ.im → ρ.im ≤ t₀ + U → ρ ∈ Z) :
    zerosIn f t₀ U = ∑ ρ ∈ Z.filter (fun ρ => f ρ = 0 ∧ t₀ ≤ ρ.im ∧ ρ.im ≤ t₀ + U),
      (analyticOrderNatAt f ρ : ℝ) := by
  unfold zerosIn
  refine finsum_cond_eq_sum_of_cond_iff _ fun {ρ} _ => ?_
  rw [Finset.mem_filter]
  exact ⟨fun h => ⟨hZ ρ h.1 h.2.1 h.2.2, h⟩, fun h => h.2⟩

theorem sum_le_zerosIn (hf : Differentiable ℂ f) {c : ℂ} (hc : f c ≠ 0)
    (hz : ∀ s, f s = 0 → 0 ≤ s.re ∧ s.re ≤ 1) {S : Finset ℂ} {t₀ U : ℝ}
    (hS : ∀ ρ ∈ S, f ρ = 0 ∧ t₀ ≤ ρ.im ∧ ρ.im ≤ t₀ + U) :
    ∑ ρ ∈ S, (analyticOrderNatAt f ρ : ℝ) ≤ zerosIn f t₀ U := by
  classical
  have hfin := strip_finite hf hc hz t₀ (t₀ + U)
  rw [zerosIn_eq_finset (Z := hfin.toFinset) fun ρ h1 h2 h3 => hfin.mem_toFinset.mpr ⟨h1, h2, h3⟩]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun ρ hρ => ?_) fun _ _ _ => by positivity
  rw [Finset.mem_filter]
  exact ⟨hfin.mem_toFinset.mpr (hS ρ hρ), hS ρ hρ⟩

theorem sum_sub_le_zerosIn (hf : Differentiable ℂ f) {c : ℂ} (hc : f c ≠ 0)
    (hz : ∀ s, f s = 0 → 0 ≤ s.re ∧ s.re ≤ 1) {S : Finset {ρ : ℂ // f ρ = 0}} {t₀ U : ℝ}
    (hS : ∀ x ∈ S, t₀ ≤ x.1.im ∧ x.1.im ≤ t₀ + U) :
    ∑ x ∈ S, (analyticOrderNatAt f x.1 : ℝ) ≤ zerosIn f t₀ U := by
  have e := Finset.sum_map S (Function.Embedding.subtype fun ρ : ℂ => f ρ = 0)
    fun ρ => (analyticOrderNatAt f ρ : ℝ)
  rw [show (∑ x ∈ S, (analyticOrderNatAt f x.1 : ℝ)) = _ from e.symm]
  refine sum_le_zerosIn hf hc hz fun ρ hρ => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hρ
  exact ⟨x.2, (hS x hx).1, (hS x hx).2⟩

theorem exists_unit_window {x : ℝ} {n : ℕ} (hn : 0 < n) (h0 : 0 ≤ x) (h1 : x ≤ n) :
    ∃ k : ℕ, k < n ∧ (k : ℝ) ≤ x ∧ x ≤ k + 1 := by
  by_cases hk : ⌊x⌋₊ < n
  · exact ⟨⌊x⌋₊, hk, Nat.floor_le h0, (Nat.lt_floor_add_one x).le⟩
  · push Not at hk
    have hx : (n : ℝ) ≤ x := (Nat.le_floor_iff h0).mp hk
    have e : ((n - 1 : ℕ) : ℝ) = n - 1 := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn.ne'), Nat.cast_one]
    refine ⟨n - 1, Nat.sub_lt hn one_pos, ?_, ?_⟩ <;> rw [e] <;> linarith

theorem zerosIn_le_windows (hf : Differentiable ℂ f) {c : ℂ} (hc : f c ≠ 0)
    (hz : ∀ s, f s = 0 → 0 ≤ s.re ∧ s.re ≤ 1) (t₀ U : ℝ) {n : ℕ} (hn : 0 < n) (hU : U ≤ n) :
    zerosIn f t₀ U ≤ ∑ k ∈ Finset.range n, zerosIn f (t₀ + k) 1 := by
  classical
  have hfin := strip_finite hf hc hz t₀ (t₀ + n)
  have hZ : ∀ ρ, f ρ = 0 → t₀ ≤ ρ.im → ρ.im ≤ t₀ + n → ρ ∈ hfin.toFinset :=
    fun ρ h1 h2 h3 => hfin.mem_toFinset.mpr ⟨h1, h2, h3⟩
  rw [zerosIn_eq_finset (Z := hfin.toFinset) fun ρ h1 h2 h3 => hZ ρ h1 h2 (by linarith)]
  have hk : ∀ k ∈ Finset.range n, zerosIn f (t₀ + k) 1 =
      ∑ ρ ∈ hfin.toFinset.filter (fun ρ => f ρ = 0 ∧ t₀ + k ≤ ρ.im ∧ ρ.im ≤ t₀ + k + 1),
        (analyticOrderNatAt f ρ : ℝ) := by
    intro k hk
    have hkn : (k : ℝ) + 1 ≤ n := by
      have := Finset.mem_range.mp hk
      exact_mod_cast this
    exact zerosIn_eq_finset fun ρ h1 h2 h3 =>
      hZ ρ h1 (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) (by linarith)
  rw [Finset.sum_congr rfl hk]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ρ _ => ?_
  split_ifs with hρ
  · obtain ⟨h0, h1, h2⟩ := hρ
    obtain ⟨k, hkn, hk1, hk2⟩ :=
      exists_unit_window hn (by linarith : 0 ≤ ρ.im - t₀) (by linarith : ρ.im - t₀ ≤ n)
    refine le_trans ?_ (Finset.single_le_sum (f := fun k : ℕ =>
      if f ρ = 0 ∧ t₀ + k ≤ ρ.im ∧ ρ.im ≤ t₀ + k + 1 then (analyticOrderNatAt f ρ : ℝ) else 0)
      (fun k _ => by split_ifs <;> positivity) (Finset.mem_range.mpr hkn))
    rw [ite_eq_left ⟨h0, by linarith, by linarith⟩]
  · exact Finset.sum_nonneg fun k _ => by split_ifs <;> positivity

end Strip

theorem log_sq_summable : Summable fun k : ℕ => Real.log ((k : ℝ) + 3) / ((k : ℝ) + 1) ^ 2 := by
  have hg : Summable fun k : ℕ => ((k : ℝ) + 3) ^ (-(3 / 2 : ℝ)) := by
    have := (summable_nat_add_iff 3).mpr
      (Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1))
    simpa [Nat.cast_add] using this
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) (hg.mul_left 18)
  · have : 0 ≤ Real.log ((k : ℝ) + 3) :=
      Real.log_nonneg (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    positivity
  · have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hx : (0 : ℝ) < k + 3 := by linarith
    have hlog := Real.log_le_rpow_div hx.le (by norm_num : (0 : ℝ) < 1 / 2)
    have hs : 0 ≤ ((k : ℝ) + 3) ^ (1 / 2 : ℝ) := by positivity
    have e : ((k : ℝ) + 3) ^ (-(3 / 2 : ℝ)) =
        ((k : ℝ) + 3) ^ (1 / 2 : ℝ) / ((k : ℝ) + 3) ^ 2 := by
      rw [show (-(3 / 2 : ℝ)) = 1 / 2 - 2 by norm_num, Real.rpow_sub hx, Real.rpow_two]
    have h2 : 0 < ((k : ℝ) + 3) ^ 2 := by positivity
    have h3 : 1 / 9 ≤ ((k : ℝ) + 1) ^ 2 / ((k : ℝ) + 3) ^ 2 := by
      rw [le_div_iff₀ h2]
      nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 hs
    have e2 : ((k : ℝ) + 3) ^ (1 / 2 : ℝ) / (1 / 2) = 2 * ((k : ℝ) + 3) ^ (1 / 2 : ℝ) := by ring
    rw [e, div_le_iff₀ (by positivity)]
    rw [show 18 * (((k : ℝ) + 3) ^ (1 / 2 : ℝ) / ((k : ℝ) + 3) ^ 2) * ((k : ℝ) + 1) ^ 2 =
      18 * (((k : ℝ) + 3) ^ (1 / 2 : ℝ) * (((k : ℝ) + 1) ^ 2 / ((k : ℝ) + 3) ^ 2)) by ring]
    linarith

section Generic

variable {f : ℂ → ℂ}

theorem window_of (hf : Differentiable ℂ f) {c₀ : ℂ} (hc : f c₀ ≠ 0)
    (hz : ∀ s, f s = 0 → 0 ≤ s.re ∧ s.re ≤ 1)
    (hu : ∃ K T : ℝ, ∀ t : ℝ, T ≤ t → zerosIn f t 1 ≤ K * Real.log t)
    (hl : ∃ K T : ℝ, ∀ t : ℝ, T ≤ t → zerosIn f (-(t + 1)) 1 ≤ K * Real.log t) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ c : ℝ, zerosIn f c 1 ≤ K * Real.log (2 + |c|) := by
  classical
  obtain ⟨K₁', T₁', h1'⟩ := hu
  obtain ⟨K₂', T₂', h2'⟩ := hl
  set K₁ := |K₁'|
  set K₂ := |K₂'|
  have hK₁ : 0 ≤ K₁ := abs_nonneg _
  have hK₂ : 0 ≤ K₂ := abs_nonneg _
  set T := max (max T₁' T₂') 3 with hTdef
  have hT1 : T₁' ≤ T := le_trans (le_max_left _ _) (le_max_left _ _)
  have hT2 : T₂' ≤ T := le_trans (le_max_right _ _) (le_max_left _ _)
  have hT3 : 3 ≤ T := le_max_right _ _
  have h1 : ∀ t : ℝ, T ≤ t → zerosIn f t 1 ≤ K₁ * Real.log t := fun t ht =>
    (h1' t (by linarith)).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
      (Real.log_nonneg (by linarith)))
  have h2 : ∀ t : ℝ, T ≤ t → zerosIn f (-(t + 1)) 1 ≤ K₂ * Real.log t := fun t ht =>
    (h2' t (by linarith)).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
      (Real.log_nonneg (by linarith)))
  have hfin := strip_finite hf hc hz (-(T + 1)) (T + 1)
  set N₀ := ∑ ρ ∈ hfin.toFinset, (analyticOrderNatAt f ρ : ℝ) with hN₀def
  have hN₀ : 0 ≤ N₀ := Finset.sum_nonneg fun _ _ => by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨K₁ + K₂ + N₀ / Real.log 2, by positivity, fun c => ?_⟩
  have hl : Real.log 2 ≤ Real.log (2 + |c|) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg c])
  have hl0 : 0 ≤ Real.log (2 + |c|) := by linarith
  have hN : N₀ ≤ N₀ / Real.log 2 * Real.log (2 + |c|) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    exact mul_le_mul_of_nonneg_left hl hN₀
  have hA : K₁ * 0 ≤ K₁ * Real.log (2 + |c|) := mul_le_mul_of_nonneg_left hl0 hK₁
  have hB : K₂ * 0 ≤ K₂ * Real.log (2 + |c|) := mul_le_mul_of_nonneg_left hl0 hK₂
  have hC : 0 ≤ N₀ / Real.log 2 * Real.log (2 + |c|) := by positivity
  have key : zerosIn f c 1 ≤ K₁ * Real.log (2 + |c|) + K₂ * Real.log (2 + |c|) + N₀ := by
    by_cases hc1 : T ≤ c
    · have hc0 : 0 < c := by linarith
      have hlc : Real.log c ≤ Real.log (2 + |c|) :=
        Real.log_le_log hc0 (by rw [abs_of_pos hc0]; linarith)
      have := h1 c hc1
      have := mul_le_mul_of_nonneg_left hlc hK₁
      linarith
    · by_cases hc3 : c ≤ -(T + 1)
      · have ht : T ≤ -c - 1 := by linarith
        have e : c = -((-c - 1) + 1) := by ring
        have hlc : Real.log (-c - 1) ≤ Real.log (2 + |c|) :=
          Real.log_le_log (by linarith) (by rw [abs_of_neg (by linarith)]; linarith)
        have := h2 (-c - 1) ht
        rw [← e] at this
        have := mul_le_mul_of_nonneg_left hlc hK₂
        linarith
      · push Not at hc1 hc3
        have hle : zerosIn f c 1 ≤ N₀ := by
          rw [zerosIn_eq_finset (Z := hfin.toFinset) fun ρ h0 h3 h4 =>
            hfin.mem_toFinset.mpr ⟨h0, by linarith, by linarith⟩]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => by positivity
        linarith
  linarith

theorem count_of (hf : Differentiable ℂ f) {c₀ : ℂ} (hc : f c₀ ≠ 0)
    (hz : ∀ s, f s = 0 → 0 ≤ s.re ∧ s.re ≤ 1)
    (hW : ∃ K : ℝ, 0 ≤ K ∧ ∀ c : ℝ, zerosIn f c 1 ≤ K * Real.log (2 + |c|)) :
    ∃ K : ℝ, ∀ t : ℝ, 1 ≤ t → zerosIn f (-t) (2 * t) ≤ K * t * Real.log (2 + t) := by
  obtain ⟨K, hK0, hK⟩ := hW
  refine ⟨3 * K, fun t ht => ?_⟩
  set n := ⌈2 * t⌉₊ with hndef
  have hn : 0 < n := Nat.ceil_pos.mpr (by linarith)
  have hn2 : 2 * t ≤ n := Nat.le_ceil _
  have hn3 : (n : ℝ) ≤ 3 * t := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 2 * t)
    linarith
  have hw := zerosIn_le_windows hf hc hz (-t) (2 * t) hn hn2
  have hlt : 0 ≤ Real.log (2 + t) := Real.log_nonneg (by linarith)
  have hterm : ∀ k ∈ Finset.range n, zerosIn f (-t + k) 1 ≤ K * Real.log (2 + t) := by
    intro k hk
    have hk' : (k : ℝ) < 2 * t := Nat.lt_ceil.mp (Finset.mem_range.mp hk)
    have habs : |(-t + k)| ≤ t :=
      abs_le.mpr ⟨by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)], by linarith⟩
    exact (hK _).trans
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) hK0)
  calc zerosIn f (-t) (2 * t) ≤ ∑ k ∈ Finset.range n, zerosIn f (-t + k) 1 := hw
    _ ≤ ∑ k ∈ Finset.range n, K * Real.log (2 + t) := Finset.sum_le_sum hterm
    _ = n * (K * Real.log (2 + t)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ 3 * t * (K * Real.log (2 + t)) :=
        mul_le_mul_of_nonneg_right hn3 (mul_nonneg hK0 hlt)
    _ = 3 * K * t * Real.log (2 + t) := by ring

theorem summ_of (hf : Differentiable ℂ f) {c₀ : ℂ} (hc : f c₀ ≠ 0)
    (hz : ∀ s, f s = 0 → 0 ≤ s.re ∧ s.re ≤ 1)
    (hW : ∃ K : ℝ, 0 ≤ K ∧ ∀ c : ℝ, zerosIn f c 1 ≤ K * Real.log (2 + |c|)) :
    Summable fun ρ : {ρ : ℂ // f ρ = 0} =>
      (analyticOrderNatAt f ρ.1 : ℝ) / (1 + |ρ.1.im|) ^ 2 := by
  classical
  obtain ⟨K, hK0, hK⟩ := hW
  set b : ℕ → ℝ := fun k => 2 * K * (Real.log ((k : ℝ) + 3) / ((k : ℝ) + 1) ^ 2) with hb
  have hbs : Summable b := log_sq_summable.mul_left (2 * K)
  have hb0 : ∀ k, 0 ≤ b k := fun k => by
    have : 0 ≤ Real.log ((k : ℝ) + 3) :=
      Real.log_nonneg (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    exact mul_nonneg (by positivity) (by positivity)
  refine summable_of_sum_le (c := ∑' k, b k) (fun ρ => by positivity) fun u => ?_
  set nf : {ρ : ℂ // f ρ = 0} → ℕ := fun x => ⌊|x.1.im|⌋₊ with hnf
  rw [← Finset.sum_fiberwise_of_maps_to (t := u.image nf) (g := nf)
    fun x hx => Finset.mem_image_of_mem nf hx]
  refine le_trans (Finset.sum_le_sum fun k _ => ?_) (hbs.sum_le_tsum _ fun k _ => hb0 k)
  set F := u.filter fun x => nf x = k with hF
  have hfl : ∀ x ∈ F, (k : ℝ) ≤ |x.1.im| ∧ |x.1.im| < k + 1 := by
    intro x hx
    have hk : ⌊|x.1.im|⌋₊ = k := (Finset.mem_filter.mp hx).2
    rw [← hk]
    exact ⟨Nat.floor_le (abs_nonneg _), Nat.lt_floor_add_one _⟩
  have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hstep : ∑ x ∈ F, (analyticOrderNatAt f x.1 : ℝ) / (1 + |x.1.im|) ^ 2 ≤
      (∑ x ∈ F, (analyticOrderNatAt f x.1 : ℝ)) / ((k : ℝ) + 1) ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun x hx => ?_
    have := hfl x hx
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hk0.le (by linarith) 2)
  have hpos : ∑ x ∈ F.filter (fun x => 0 ≤ x.1.im), (analyticOrderNatAt f x.1 : ℝ) ≤
      zerosIn f k 1 := by
    refine sum_sub_le_zerosIn hf hc hz fun x hx => ?_
    obtain ⟨hxF, hx0⟩ := Finset.mem_filter.mp hx
    have := hfl x hxF
    rw [abs_of_nonneg hx0] at this
    exact ⟨this.1, by linarith⟩
  have hneg : ∑ x ∈ F.filter (fun x => ¬ 0 ≤ x.1.im), (analyticOrderNatAt f x.1 : ℝ) ≤
      zerosIn f (-((k : ℝ) + 1)) 1 := by
    refine sum_sub_le_zerosIn hf hc hz fun x hx => ?_
    obtain ⟨hxF, hx0⟩ := Finset.mem_filter.mp hx
    have := hfl x hxF
    rw [abs_of_neg (not_le.mp hx0)] at this
    exact ⟨by linarith, by linarith⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not F (fun x => 0 ≤ x.1.im)
    fun x => (analyticOrderNatAt f x.1 : ℝ)
  have hw1 := hK (k : ℝ)
  have hw2 := hK (-((k : ℝ) + 1))
  have hk' : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [abs_of_nonneg hk'] at hw1
  rw [abs_of_neg (by linarith), neg_neg] at hw2
  have hl1 : Real.log (2 + k) ≤ Real.log ((k : ℝ) + 3) :=
    Real.log_le_log (by linarith) (by linarith)
  have hl2 : Real.log (2 + ((k : ℝ) + 1)) = Real.log ((k : ℝ) + 3) := by ring_nf
  rw [hl2] at hw2
  have hsum : ∑ x ∈ F, (analyticOrderNatAt f x.1 : ℝ) ≤ 2 * K * Real.log ((k : ℝ) + 3) := by
    have := mul_le_mul_of_nonneg_left hl1 hK0
    linarith
  refine hstep.trans ?_
  show (∑ x ∈ F, (analyticOrderNatAt f x.1 : ℝ)) / ((k : ℝ) + 1) ^ 2 ≤
    2 * K * (Real.log ((k : ℝ) + 3) / ((k : ℝ) + 1) ^ 2)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hsum (by positivity)

end Generic

variable {a : Coeff} {A : Archimedean} {C : ℝ} {M : ℂ → ℂ}

theorem Completed.upper (h : Completed a A C M) (ha : a 1 = 1) (he : GlobalEuler a) :
    ∃ K T : ℝ, ∀ t : ℝ, T ≤ t → zerosIn M t 1 ≤ K * Real.log t := by
  obtain ⟨K, T₀, hK⟩ := h.rvm ha he
  refine ⟨|A.degree / (2 * Real.pi)| + 2 * |K|, max T₀ 3, fun t ht => ?_⟩
  have ht3 : 3 ≤ t := le_trans (le_max_right _ _) ht
  have hlog : 1 ≤ Real.log t := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have h2 := (abs_sub_le_iff.mp (hK t 1 (le_trans (le_max_left _ _) ht) le_rfl (by linarith))).1
  have h3 : A.degree / (2 * Real.pi) * 1 * Real.log t ≤
      |A.degree / (2 * Real.pi)| * Real.log t := by
    rw [mul_one]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have h4 : K * (1 + Real.log t) ≤ |K| * (1 + Real.log t) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have h5 : |K| * 1 ≤ |K| * Real.log t := mul_le_mul_of_nonneg_left hlog (abs_nonneg K)
  linarith

theorem Completed.lower (h : Completed a A C M) (ha : a 1 = 1) (he : GlobalEuler a) :
    ∃ K T : ℝ, ∀ t : ℝ, T ≤ t → zerosIn M (-(t + 1)) 1 ≤ K * Real.log t := by
  obtain ⟨K, T, hK⟩ := h.conj.upper (coeffConj_one ha) (globalEuler_conj he)
  refine ⟨K, T, fun t ht => ?_⟩
  rw [← zerosIn_conj h.diff]
  exact hK t ht

theorem Completed.counts (h : Completed a A C M) (ha : a 1 = 1) (he : GlobalEuler a) :
    (∃ C₀ T₁ : ℝ, ∀ t₀ U : ℝ, T₁ ≤ t₀ → 1 ≤ U → U ≤ t₀ →
      zerosIn M t₀ U ≤ A.degree / (2 * Real.pi) * U * Real.log t₀ + C₀ * (U + Real.log t₀)) ∧
    (∃ K : ℝ, ∀ t : ℝ, 1 ≤ t → zerosIn M (-t) (2 * t) ≤ K * t * Real.log (2 + t)) ∧
    Summable fun ρ : {ρ : ℂ // M ρ = 0} =>
      (analyticOrderNatAt M ρ.1 : ℝ) / (1 + |ρ.1.im|) ^ 2 := by
  have hz : ∀ s, M s = 0 → 0 ≤ s.re ∧ s.re ≤ 1 := fun s hs => h.zero_re he hs
  have hW := window_of h.diff (h.ne_two he) hz (h.upper ha he) (h.lower ha he)
  refine ⟨?_, count_of h.diff (h.ne_two he) hz hW, summ_of h.diff (h.ne_two he) hz hW⟩
  obtain ⟨K, T₀, hK⟩ := h.rvm ha he
  exact ⟨K, T₀, fun t₀ U ht hU hUt => by linarith [(abs_sub_le_iff.mp (hK t₀ U ht hU hUt)).1]⟩

end Selberg.ZeroCount
