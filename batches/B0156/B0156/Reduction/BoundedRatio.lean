module

public import B0156.Reduction.UnitSparsification

@[expose] public section

namespace B0156

open Matrix Finset

variable {n : ℕ}

lemma exists_dyadic_class {x : ℝ} {m : ℕ} (hx : 1 ≤ x) (hxm : x ≤ 2 ^ m) :
    ∃ c : ℕ, c ≤ m ∧ 2 ^ c ≤ x ∧ x ≤ 2 ^ (c + 1) := by
  classical
  have hex : ∃ c : ℕ, x ≤ 2 ^ (c + 1) :=
    ⟨m, hxm.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ m))⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (hxm.trans (pow_le_pow_right₀ (by norm_num)
    (Nat.le_succ m))), ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_eq_succ_pred (Nat.find hex) with h | h
  · rw [h, pow_zero]
    exact hx
  · have hmin := Nat.find_min hex (Nat.pred_lt (by omega : Nat.find hex ≠ 0))
    rw [not_le] at hmin
    rw [h]
    convert hmin.le using 2

lemma exchangeForm_eq_sum_classes (s : Fin n → ℝ) (H : Finset (Fin n × Fin n))
    (cl : Fin n × Fin n → ℕ) {m : ℕ} (hcl : ∀ T ∈ H, cl T ≤ m) (w : Fin n × Fin n → ℝ)
    (ψ : Config n → ℂ) :
    exchangeForm s H w ψ =
      ∑ c ∈ range (m + 1), exchangeForm s (H.filter fun T => cl T = c) w ψ := by
  unfold exchangeForm
  exact (sum_fiberwise_of_maps_to (f := fun T => w T * exchangeEnergy s ψ T.1 T.2)
    fun T hT => mem_range.mpr (Nat.lt_succ_of_le (hcl T hT))).symm

theorem boundedRatioSparsification : ∀ K : ℝ, 1 ≤ K → ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ (L : Finset (Fin n)) (α β : Fin k → ℝ),
    (∀ ν, 1 ≤ α ν ∧ α ν ≤ K ∧ 1 ≤ β ν ∧ β ν ≤ K) → ∀ H : Finset (Fin n × Fin n),
    (∀ T ∈ H, T.1 ∈ L ∧ T.2 ∉ L) → ∀ (b : ℝ) (m : ℕ), 0 < b → ∀ w₀ : Fin n × Fin n → ℝ,
    (∀ T ∈ H, b ≤ w₀ T ∧ w₀ T ≤ 2 ^ m * b) →
    ∃ w, IsSimultaneousSparsifier (fun ν => twoValued L (α ν) (β ν)) H w₀ w ε ∧
      (supportCard H w : ℝ) ≤
        C * (m + 1) * (vertexSet H).card * Real.log (2 * n) ^ 6 / ε ^ 2 := by
  intro K hK k
  obtain ⟨C, hC⟩ := weightedBlockSparsification K hK k
  refine ⟨max C 0, le_max_right _ _, fun n hn ε hε hε1 L α β hαβ H hH b m hb w₀ hw₀ => ?_⟩
  classical
  have hcls : ∀ T ∈ H, ∃ c : ℕ, c ≤ m ∧ 2 ^ c * b ≤ w₀ T ∧ w₀ T ≤ 2 ^ (c + 1) * b :=
    fun T hT => by
      obtain ⟨c, h1, h2, h3⟩ := exists_dyadic_class (x := w₀ T / b) (m := m)
        (by rw [le_div_iff₀ hb]; linarith [(hw₀ T hT).1])
        (by rw [div_le_iff₀ hb]; exact (hw₀ T hT).2)
      exact ⟨c, h1, by rwa [le_div_iff₀ hb] at h2, by rwa [div_le_iff₀ hb] at h3⟩
  choose! cl hcl1 hcl2 hcl3 using hcls
  have hsub : ∀ c, (H.filter fun T => cl T = c) ⊆ H := fun c => filter_subset _ _
  have hblock : ∀ c, ∃ wc, IsSimultaneousSparsifier (fun ν => twoValued L (α ν) (β ν))
      (H.filter fun T => cl T = c) (fun T => w₀ T / (2 ^ c * b)) wc ε ∧
      (supportCard (H.filter fun T => cl T = c) wc : ℝ) ≤
        C * (vertexSet (H.filter fun T => cl T = c)).card * Real.log (2 * n) ^ 6 / ε ^ 2 :=
    fun c => hC n hn ε hε hε1 L α β hαβ _ (fun T hT => hH T (hsub c hT)) _ fun T hT => by
      obtain ⟨hTH, hTc⟩ := mem_filter.mp hT
      have hp : (0 : ℝ) < 2 ^ c * b := by positivity
      rw [le_div_iff₀ hp, div_le_iff₀ hp, one_mul]
      have e : (2 : ℝ) ^ (c + 1) * b = 2 * (2 ^ c * b) := by ring
      rw [← hTc]
      rw [← hTc] at e
      exact ⟨hcl2 T hTH, (hcl3 T hTH).trans (le_of_eq e)⟩
  choose wc hwc hwcc using hblock
  obtain ⟨w, hwdef⟩ : ∃ w : Fin n × Fin n → ℝ,
      w = fun T => if T ∈ H then 2 ^ cl T * b * wc (cl T) T else 0 := ⟨_, rfl⟩
  have hwH : ∀ c, ∀ T ∈ H.filter (fun T => cl T = c), w T = 2 ^ c * b * wc c T := by
    intro c T hT
    obtain ⟨hTH, hTc⟩ := mem_filter.mp hT
    rw [hwdef]
    simp only [hTH, ↓reduceIte, hTc]
  have hw₀H : ∀ c, ∀ T ∈ H.filter (fun T => cl T = c),
      w₀ T = 2 ^ c * b * (w₀ T / (2 ^ c * b)) := fun c T _ => by
    have hp : (0 : ℝ) < 2 ^ c * b := by positivity
    field_simp
  have hform : ∀ (s : Fin n → ℝ) (u : ℕ → Fin n × Fin n → ℝ) (v : Fin n × Fin n → ℝ),
      (∀ c, ∀ T ∈ H.filter (fun T => cl T = c), v T = 2 ^ c * b * u c T) → ∀ ψ,
      exchangeForm s H v ψ = ∑ c ∈ range (m + 1),
        2 ^ c * b * exchangeForm s (H.filter fun T => cl T = c) (u c) ψ := by
    intro s u v huv ψ
    rw [exchangeForm_eq_sum_classes s H cl hcl1]
    refine sum_congr rfl fun c _ => ?_
    unfold exchangeForm
    rw [mul_sum]
    exact sum_congr rfl fun T hT => by rw [huv c T hT]; ring
  refine ⟨w, ⟨fun T => ?_, fun T hT => ?_, fun ν ψ => ?_⟩, ?_⟩
  · rw [hwdef]
    simp only
    split_ifs
    · exact mul_nonneg (by positivity) ((hwc (cl T)).1 T)
    · exact le_refl 0
  · rw [hwdef]
    simp only [hT, ↓reduceIte]
  · rw [hform _ wc w hwH ψ, hform _ (fun c T => w₀ T / (2 ^ c * b)) w₀ hw₀H ψ, mul_sum, mul_sum]
    constructor
    · refine sum_le_sum fun c _ => ?_
      have h := ((hwc c).2.2 ν ψ).1
      have hp : (0 : ℝ) ≤ 2 ^ c * b := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h hp]
    · refine sum_le_sum fun c _ => ?_
      have h := ((hwc c).2.2 ν ψ).2
      have hp : (0 : ℝ) ≤ 2 ^ c * b := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h hp]
  · have hcard : supportCard H w ≤ ∑ c ∈ range (m + 1),
        supportCard (H.filter fun T => cl T = c) (wc c) := by
      unfold supportCard
      rw [card_eq_sum_card_fiberwise (f := cl) (t := range (m + 1)) fun T hT =>
        mem_coe.mpr (mem_range.mpr (Nat.lt_succ_of_le (hcl1 T (mem_filter.mp hT).1)))]
      refine sum_le_sum fun c _ => card_le_card fun T hT => ?_
      rw [mem_filter, mem_filter] at hT
      obtain ⟨⟨hTH, hT0⟩, hTc⟩ := hT
      have hTc' : T ∈ H.filter fun T => cl T = c := mem_filter.mpr ⟨hTH, hTc⟩
      refine mem_filter.mpr ⟨hTc', fun h0 => hT0 ?_⟩
      rw [hwH c T hTc', h0, mul_zero]
    have hlog : 0 ≤ Real.log (2 * n) ^ 6 / ε ^ 2 := by
      have : (1 : ℝ) ≤ 2 * n := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have := Real.log_nonneg this
      positivity
    have hcc : ∀ c, (supportCard (H.filter fun T => cl T = c) (wc c) : ℝ) ≤
        max C 0 * (vertexSet H).card * (Real.log (2 * n) ^ 6 / ε ^ 2) := fun c => by
      refine (hwcc c).trans ?_
      have hv : ((vertexSet (H.filter fun T => cl T = c)).card : ℝ) ≤ (vertexSet H).card := by
        exact_mod_cast card_le_card (vertexSet_mono (hsub c))
      have h1 : C * (vertexSet (H.filter fun T => cl T = c)).card ≤
          max C 0 * (vertexSet H).card :=
        (mul_le_mul_of_nonneg_right (le_max_left C 0) (Nat.cast_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hv (le_max_right C 0))
      calc C * (vertexSet (H.filter fun T => cl T = c)).card * Real.log (2 * n) ^ 6 / ε ^ 2 =
            C * (vertexSet (H.filter fun T => cl T = c)).card *
              (Real.log (2 * n) ^ 6 / ε ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h1 hlog
    calc (supportCard H w : ℝ) ≤ ∑ c ∈ range (m + 1),
          (supportCard (H.filter fun T => cl T = c) (wc c) : ℝ) := by exact_mod_cast hcard
      _ ≤ ∑ c ∈ range (m + 1), max C 0 * (vertexSet H).card * (Real.log (2 * n) ^ 6 / ε ^ 2) :=
          sum_le_sum fun c _ => hcc c
      _ = max C 0 * (m + 1) * (vertexSet H).card * Real.log (2 * n) ^ 6 / ε ^ 2 := by
          rw [sum_const, card_range, nsmul_eq_mul]
          push_cast
          ring

end B0156
