module

public import B0156.Reduction.BandSparsification

@[expose] public section

namespace B0156

open Matrix Finset

variable {n : ℕ}

lemma exists_geometric_band {x W κ : ℝ} (hx : 0 < x) (hxW : x ≤ W) (hκ0 : 0 < κ)
    (hκ1 : κ < 1) : ∃ j : ℕ, κ ^ (j + 1) * W < x ∧ x ≤ κ ^ j * W := by
  classical
  have hW : 0 < W := hx.trans_le hxW
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hx hW) hκ1
  have hex : ∃ j : ℕ, κ ^ (j + 1) * W < x := by
    refine ⟨N, ?_⟩
    have h1 : κ ^ (N + 1) ≤ κ ^ N := pow_le_pow_of_le_one hκ0.le hκ1.le (Nat.le_succ N)
    rw [lt_div_iff₀ hW] at hN
    calc κ ^ (N + 1) * W ≤ κ ^ N * W := mul_le_mul_of_nonneg_right h1 hW.le
      _ < x := hN
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_eq_succ_pred (Nat.find hex) with h | h
  · rw [h, pow_zero, one_mul]
    exact hxW
  · have hmin := Nat.find_min hex (Nat.pred_lt (by omega : Nat.find hex ≠ 0))
    rw [not_lt] at hmin
    rw [h]
    exact hmin

lemma sum_range_add_le_of_step (r c : ℕ → ℕ) (h : ∀ i, r i + 2 * c (i + 2) ≤ 2 * c i)
    (N : ℕ) : ∑ i ∈ range N, r i + 2 * c N + 2 * c (N + 1) ≤ 2 * c 0 + 2 * c 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    have h2 := h N
    rw [show N + 2 = N + 1 + 1 from rfl] at h2
    omega

lemma sum_bounds_of_band_bounds (I : Finset ℕ) (a b g c : ℕ → ℝ) {Q D ε N : ℝ}
    (hQ : Q = ∑ i ∈ I, b i) (hQ0 : 0 ≤ Q) (hD : 0 ≤ D) (hc : ∀ i ∈ I, 0 ≤ c i)
    (hg : ∀ i ∈ I, g i ≤ Q) (hcN : ∑ i ∈ I, c i ≤ N) (hDN : D * N ≤ ε / 2)
    (hup : ∀ i ∈ I, a i ≤ (1 + ε / 2) * b i + D * c i * g i)
    (hlo : ∀ i ∈ I, (1 - ε / 2) * b i ≤ a i + D * c i * g i) :
    (1 - ε) * Q ≤ ∑ i ∈ I, a i ∧ ∑ i ∈ I, a i ≤ (1 + ε) * Q := by
  have hE : ∑ i ∈ I, D * c i * g i ≤ ε / 2 * Q := by
    calc ∑ i ∈ I, D * c i * g i ≤ ∑ i ∈ I, D * c i * Q :=
          sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hg i hi) (mul_nonneg hD (hc i hi))
      _ = D * (∑ i ∈ I, c i) * Q := by rw [mul_sum, sum_mul]
      _ ≤ D * N * Q := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcN hD) hQ0
      _ ≤ ε / 2 * Q := mul_le_mul_of_nonneg_right hDN hQ0
  have h1 := sum_le_sum hup
  have h2 := sum_le_sum hlo
  rw [sum_add_distrib, ← mul_sum, ← hQ] at h1 h2
  constructor <;> linarith

def bandPairs (P : Finset (Fin n × Fin n)) (band : Fin n × Fin n → ℕ) (i : ℕ) :
    Finset (Fin n × Fin n) :=
  P.filter fun T => band T = i

def heavyPairs (P : Finset (Fin n × Fin n)) (band : Fin n × Fin n → ℕ) (i : ℕ) :
    Finset (Fin n × Fin n) :=
  P.filter fun T => band T < i ∧ band T % 2 = i % 2

lemma mem_bandPairs {P : Finset (Fin n × Fin n)} {band : Fin n × Fin n → ℕ} {i : ℕ}
    {T : Fin n × Fin n} : T ∈ bandPairs P band i ↔ T ∈ P ∧ band T = i := by
  unfold bandPairs
  exact mem_filter

lemma mem_heavyPairs {P : Finset (Fin n × Fin n)} {band : Fin n × Fin n → ℕ} {i : ℕ}
    {T : Fin n × Fin n} :
    T ∈ heavyPairs P band i ↔ T ∈ P ∧ band T < i ∧ band T % 2 = i % 2 := by
  unfold heavyPairs
  exact mem_filter

lemma heavyPairs_subset_add_two {P : Finset (Fin n × Fin n)} {band : Fin n × Fin n → ℕ}
    {i : ℕ} : heavyPairs P band i ⊆ heavyPairs P band (i + 2) := fun T hT => by
  rw [mem_heavyPairs] at hT ⊢
  obtain ⟨h1, h2, h3⟩ := hT
  exact ⟨h1, by omega, by omega⟩

lemma bandPairs_subset_heavyPairs {P : Finset (Fin n × Fin n)} {band : Fin n × Fin n → ℕ}
    {i : ℕ} : bandPairs P band i ⊆ heavyPairs P band (i + 2) := fun T hT => by
  rw [mem_bandPairs] at hT
  rw [mem_heavyPairs]
  obtain ⟨h1, h2⟩ := hT
  exact ⟨h1, by omega, by omega⟩

lemma exchangeForm_eq_sum_bandPairs (s : Fin n → ℝ) {H P : Finset (Fin n × Fin n)}
    (hP : P ⊆ H) {band : Fin n × Fin n → ℕ} {J : ℕ} (hJ : ∀ T ∈ P, band T ≤ J)
    {w : Fin n × Fin n → ℝ} (hw : ∀ T ∈ H, T ∉ P → w T = 0) (v : ℕ → Fin n × Fin n → ℝ)
    (hv : ∀ T ∈ P, w T = v (band T) T) (ψ : Config n → ℂ) :
    exchangeForm s H w ψ =
      ∑ i ∈ range (J + 1), exchangeForm s (bandPairs P band i) (v i) ψ := by
  have h1 : exchangeForm s H w ψ = exchangeForm s P w ψ := by
    unfold exchangeForm
    exact (sum_subset hP fun T hT hTP => by simp [hw T hT hTP]).symm
  rw [h1]
  unfold exchangeForm bandPairs
  rw [← sum_fiberwise_of_maps_to (g := band) (t := range (J + 1))
    fun T hT => mem_range.mpr (Nat.lt_succ_of_le (hJ T hT))]
  refine sum_congr rfl fun i _ => sum_congr rfl fun T hT => ?_
  rw [hv T (mem_filter.mp hT).1, (mem_filter.mp hT).2]

lemma supportCard_le_sum_bandPairs {H P : Finset (Fin n × Fin n)}
    {band : Fin n × Fin n → ℕ} {J : ℕ} (hJ : ∀ T ∈ P, band T ≤ J) {w : Fin n × Fin n → ℝ}
    (hw : ∀ T ∈ H, T ∉ P → w T = 0) (v : ℕ → Fin n × Fin n → ℝ)
    (hv : ∀ T ∈ P, w T = v (band T) T) :
    supportCard H w ≤ ∑ i ∈ range (J + 1), supportCard (bandPairs P band i) (v i) := by
  classical
  unfold supportCard bandPairs
  have hsub : H.filter (fun T => w T ≠ 0) ⊆ P.filter fun T => w T ≠ 0 := by
    intro T hT
    obtain ⟨hTH, hT0⟩ := mem_filter.mp hT
    by_cases hTP : T ∈ P
    · exact mem_filter.mpr ⟨hTP, hT0⟩
    · exact absurd (hw T hTH hTP) hT0
  refine (card_le_card hsub).trans ?_
  rw [card_eq_sum_card_fiberwise (f := band) (t := range (J + 1)) fun T hT =>
    mem_coe.mpr (mem_range.mpr (Nat.lt_succ_of_le (hJ T (mem_filter.mp hT).1)))]
  refine sum_le_sum fun i _ => card_le_card fun T hT => ?_
  rw [mem_filter, mem_filter] at hT
  obtain ⟨⟨hTP, hT0⟩, hTi⟩ := hT
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hTP, hTi⟩, ?_⟩
  rw [← hTi, ← hv T hTP]
  exact hT0

noncomputable def representativeCount (L : Finset (Fin n)) (P : Finset (Fin n × Fin n))
    (band : Fin n × Fin n → ℕ) (i : ℕ) : ℕ :=
  ((vertexSet (crossingPairs (heavyPairs P band i) (bandPairs P band i))).image
    (componentRepresentative (underlyingGraph (heavyPairs P band i)) L)).card

lemma card_image_components_add_le (P : Finset (Fin n × Fin n)) (band : Fin n × Fin n → ℕ)
    (i : ℕ) [DecidableEq (underlyingGraph (heavyPairs P band i)).ConnectedComponent] :
    ((vertexSet (crossingPairs (heavyPairs P band i) (bandPairs P band i))).image
        (underlyingGraph (heavyPairs P band i)).connectedComponentMk).card +
      2 * Nat.card (underlyingGraph (heavyPairs P band (i + 2))).ConnectedComponent ≤
      2 * Nat.card (underlyingGraph (heavyPairs P band i)).ConnectedComponent := by
  refine card_image_add_two_mul_le (underlyingGraph_mono heavyPairs_subset_add_two) _
    fun x hx => ?_
  obtain ⟨T, hT, hTx⟩ := mem_vertexSet.mp hx
  obtain ⟨hTF, hTr⟩ := mem_crossingPairs.mp hT
  have h1 : (underlyingGraph (heavyPairs P band (i + 2))).Reachable T.1 T.2 :=
    reachable_of_mem (bandPairs_subset_heavyPairs hTF)
  rcases hTx with rfl | rfl
  · exact ⟨T.2, h1, hTr⟩
  · exact ⟨T.1, h1.symm, fun h => hTr h.symm⟩

lemma sum_representativeCount_le (L : Finset (Fin n)) (P : Finset (Fin n × Fin n))
    (band : Fin n × Fin n → ℕ) (N : ℕ) :
    ∑ i ∈ range N, representativeCount L P band i ≤ 8 * n := by
  classical
  have hstep : ∀ i, ((vertexSet (crossingPairs (heavyPairs P band i) (bandPairs P band i))).image
      (underlyingGraph (heavyPairs P band i)).connectedComponentMk).card +
      2 * Nat.card (underlyingGraph (heavyPairs P band (i + 2))).ConnectedComponent ≤
      2 * Nat.card (underlyingGraph (heavyPairs P band i)).ConnectedComponent :=
    fun i => card_image_components_add_le P band i
  have htel := sum_range_add_le_of_step
    (fun i => ((vertexSet (crossingPairs (heavyPairs P band i) (bandPairs P band i))).image
      (underlyingGraph (heavyPairs P band i)).connectedComponentMk).card)
    (fun i => Nat.card (underlyingGraph (heavyPairs P band i)).ConnectedComponent) hstep N
  have hc : ∀ i, Nat.card (underlyingGraph (heavyPairs P band i)).ConnectedComponent ≤ n :=
    fun i => by
      have h := Nat.card_le_card_of_surjective
        (underlyingGraph (heavyPairs P band i)).connectedComponentMk fun C => by
          induction C using SimpleGraph.ConnectedComponent.ind with
          | h v => exact ⟨v, rfl⟩
      rwa [Nat.card_fin] at h
  have hr : ∀ i, representativeCount L P band i ≤
      2 * ((vertexSet (crossingPairs (heavyPairs P band i) (bandPairs P band i))).image
        (underlyingGraph (heavyPairs P band i)).connectedComponentMk).card :=
    fun i => by
      unfold representativeCount
      exact card_image_componentRepresentative_le _
  have h1 := sum_le_sum fun i (_ : i ∈ range N) => hr i
  rw [← mul_sum] at h1
  have h0 := hc 0
  have h1' := hc 1
  omega

theorem bipartiteWeightedSparsification : BipartiteWeightedSparsification := by
  intro K hK k
  obtain ⟨Cb, hCb0, hCb⟩ := bandSparsification K hK k
  have hτ : (1 : ℝ) < Real.sqrt (8 / 7) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  obtain ⟨m₀, hm₀⟩ := pow_unbounded_of_one_lt K hτ
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, C₀ = 146 * (2 * (64 / 49)) ^ m₀ := ⟨_, rfl⟩
  have hC₀0 : 0 ≤ C₀ := by
    rw [hC₀]
    positivity
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 16384 * K ^ 2 * C₀ + 1 := ⟨_, rfl⟩
  have hAX : 0 ≤ 16384 * K ^ 2 * C₀ := mul_nonneg (by positivity) hC₀0
  have hA1 : 1 ≤ A := by
    rw [hA]
    linarith
  have hA0 : 0 < A := by linarith
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt A (by norm_num : (1 : ℝ) < 2)
  refine ⟨8 * Cb * ((a : ℝ) + 22) + 1, fun n hn ε hε hε1 L α β hαβ H hH w₀ hw₀ => ?_⟩
  classical
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog1 : 1 ≤ Real.log (2 * n) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  have hlog0 : 0 ≤ Real.log (2 * n) := by linarith
  have hC1 : 1 ≤ 8 * Cb * ((a : ℝ) + 22) + 1 := by
    have : 0 ≤ 8 * Cb * ((a : ℝ) + 22) := mul_nonneg (by linarith) (by positivity)
    linarith
  have hcardH : (H.card : ℝ) ≤ n ^ 2 := by
    have h := card_le_univ H
    rw [Fintype.card_prod, Fintype.card_fin] at h
    have h' : ((H.card : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    rw [sq]
    exact h'
  by_cases hεn : ε * n < 1
  · obtain ⟨w, hw⟩ : ∃ w : Fin n × Fin n → ℝ, w = fun T => if T ∈ H then w₀ T else 0 :=
      ⟨_, rfl⟩
    refine ⟨w, ⟨fun T => ?_, fun T hT => ?_, fun ν ψ => ?_⟩, ?_⟩
    · by_cases hT : T ∈ H
      · have e : w T = w₀ T := by
          rw [hw]
          exact ite_eq_left hT
        rw [e]
        exact hw₀ T
      · have e : w T = 0 := by
          rw [hw]
          exact ite_eq_right hT
        exact le_of_eq e.symm
    · rw [hw]
      exact ite_eq_right hT
    · have e : exchangeForm (twoValued L (α ν) (β ν)) H w ψ =
          exchangeForm (twoValued L (α ν) (β ν)) H w₀ ψ := by
        unfold exchangeForm
        refine sum_congr rfl fun T hT => ?_
        have e1 : w T = w₀ T := by
          rw [hw]
          exact ite_eq_left hT
        rw [e1]
      have hq := exchangeForm_nonneg (E := H) (twoValued L (α ν) (β ν)) (fun T _ => hw₀ T) ψ
      rw [e]
      have hεq := mul_nonneg hε.le hq
      constructor <;> linarith
    · have h1 : (supportCard H w : ℝ) ≤ H.card := by
        have h0 : supportCard H w ≤ H.card := card_filter_le H _
        exact_mod_cast h0
      rw [le_div_iff₀ (pow_pos hε 2)]
      have h2 : (ε * n) ^ 2 ≤ 1 := by
        have h0 : 0 ≤ ε * n := mul_nonneg hε.le hn0.le
        nlinarith
      have hl7 : 1 ≤ Real.log (2 * n) ^ 7 := one_le_pow₀ hlog1
      have h3 : (n : ℝ) ≤ (8 * Cb * ((a : ℝ) + 22) + 1) * n * Real.log (2 * n) ^ 7 := by
        have h4 : (n : ℝ) ≤ (8 * Cb * ((a : ℝ) + 22) + 1) * n :=
          le_mul_of_one_le_left hn0.le hC1
        have h5 := mul_le_mul_of_nonneg_left hl7
          (mul_nonneg (by linarith : (0 : ℝ) ≤ 8 * Cb * ((a : ℝ) + 22) + 1) hn0.le)
        linarith
      have h6 : (supportCard H w : ℝ) * ε ^ 2 ≤ n ^ 2 * ε ^ 2 :=
        mul_le_mul_of_nonneg_right (h1.trans hcardH) (sq_nonneg ε)
      have e : (n : ℝ) ^ 2 * ε ^ 2 = (ε * n) ^ 2 := by ring
      linarith
  have hεn' : 1 ≤ ε * n := not_lt.mp hεn
  obtain ⟨P, hPdef⟩ : ∃ P : Finset (Fin n × Fin n), P = H.filter fun T => 0 < w₀ T :=
    ⟨_, rfl⟩
  have hPH : P ⊆ H := by
    rw [hPdef]
    exact filter_subset _ _
  have hmemP : ∀ T, T ∈ P ↔ T ∈ H ∧ 0 < w₀ T := fun T => by rw [hPdef, mem_filter]
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = 1 + ∑ T ∈ H, w₀ T := ⟨_, rfl⟩
  have hsum0 : 0 ≤ ∑ T ∈ H, w₀ T := sum_nonneg fun T _ => hw₀ T
  have hW0 : 0 < W := by
    rw [hWdef]
    linarith
  have hW : ∀ T ∈ H, w₀ T ≤ W := fun T hT => by
    rw [hWdef]
    have := single_le_sum (f := w₀) (fun T _ => hw₀ T) hT
    linarith
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 1 / (A * n ^ 5) := ⟨_, rfl⟩
  have hAn5 : 0 < A * (n : ℝ) ^ 5 := mul_pos hA0 (pow_pos hn0 5)
  have hκ0 : 0 < κ := by
    rw [hκ]
    exact one_div_pos.mpr hAn5
  have hκA : κ * (A * n ^ 5) = 1 := by
    rw [hκ]
    exact one_div_mul_cancel hAn5.ne'
  have hκ1 : κ < 1 := by
    have h32 : (2 : ℝ) ^ 5 ≤ (n : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hn2 5
    have h1 : (n : ℝ) ^ 5 ≤ A * n ^ 5 := le_mul_of_one_le_left (by positivity) hA1
    have h2 : 1 < A * (n : ℝ) ^ 5 := by
      have : (2 : ℝ) ^ 5 = 32 := by norm_num
      linarith
    have := mul_lt_mul_of_pos_left h2 hκ0
    linarith
  have hb : ∀ T ∈ P, ∃ j : ℕ, κ ^ (j + 1) * W < w₀ T ∧ w₀ T ≤ κ ^ j * W := fun T hT =>
    exists_geometric_band ((hmemP T).mp hT).2 (hW T ((hmemP T).mp hT).1) hκ0 hκ1
  choose! band hband1 hband2 using hb
  obtain ⟨J, hJdef⟩ : ∃ J : ℕ, J = P.sup band := ⟨_, rfl⟩
  have hJ : ∀ T ∈ P, band T ≤ J := fun T hT => by
    rw [hJdef]
    exact le_sup hT
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ, m = a + 7 * (Nat.log 2 n + 1) := ⟨_, rfl⟩
  have hm : (n : ℝ) ^ 2 ≤ 2 ^ m * κ := by
    have h0 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hN : (n : ℝ) ≤ 2 ^ (Nat.log 2 n + 1) := by exact_mod_cast h0.le
    have h7 : (n : ℝ) ^ 7 ≤ ((2 : ℝ) ^ (Nat.log 2 n + 1)) ^ 7 := pow_le_pow_left₀ hn0.le hN 7
    have hAn : A * (n : ℝ) ^ 7 ≤ 2 ^ a * ((2 : ℝ) ^ (Nat.log 2 n + 1)) ^ 7 :=
      mul_le_mul ha.le h7 (by positivity) (by positivity)
    have e : (2 : ℝ) ^ m = 2 ^ a * ((2 : ℝ) ^ (Nat.log 2 n + 1)) ^ 7 := by
      rw [hmdef]
      ring
    have e2 : (n : ℝ) ^ 2 = A * n ^ 7 * κ := by
      have : A * (n : ℝ) ^ 7 * κ = n ^ 2 * (κ * (A * n ^ 5)) := by ring
      rw [this, hκA, mul_one]
    rw [e, e2]
    exact mul_le_mul_of_nonneg_right hAn hκ0.le
  have hm1 : (m : ℝ) + 1 ≤ (a + 22) * Real.log (2 * n) := by
    have hk : ((Nat.log 2 n : ℕ) : ℝ) * Real.log 2 ≤ Real.log n := by
      have h := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
      have h' : (2 : ℝ) ^ (Nat.log 2 n) ≤ n := by exact_mod_cast h
      have := Real.log_le_log (by positivity) h'
      rwa [Real.log_pow] at this
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hlogn : Real.log n ≤ Real.log (2 * n) := Real.log_le_log hn0 (by linarith)
    have hk2 : ((Nat.log 2 n : ℕ) : ℝ) ≤ 2 * Real.log n := by
      have := mul_le_mul_of_nonneg_left hlog2.le (Nat.cast_nonneg (Nat.log 2 n))
      linarith
    have e : (m : ℝ) + 1 = a + 8 + 7 * ((Nat.log 2 n : ℕ) : ℝ) := by
      rw [hmdef]
      push_cast
      ring
    rw [e]
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have := mul_le_mul_of_nonneg_left hlog1 ha0
    linarith
  have hCB : ComparisonBound n K C₀ := by
    rw [hC₀]
    exact comparisonBound_mono (comparisonBound_pow m₀) hm₀.le
  have hGL : ∀ i, ∀ T ∈ heavyPairs P band i, T.1 ∈ L ∧ T.2 ∉ L := fun i T hT =>
    hH T (hPH (mem_heavyPairs.mp hT).1)
  have hFL : ∀ i, ∀ T ∈ bandPairs P band i, T.1 ∈ L ∧ T.2 ∉ L := fun i T hT =>
    hH T (hPH (mem_bandPairs.mp hT).1)
  have hGw : ∀ i, ∀ T ∈ heavyPairs P band i, κ ^ i * W ≤ κ * w₀ T := fun i T hT => by
    obtain ⟨hTP, hlt, hpar⟩ := mem_heavyPairs.mp hT
    have h2 : band T + 2 ≤ i := by omega
    have h3 : κ ^ i ≤ κ ^ (band T + 2) := pow_le_pow_of_le_one hκ0.le hκ1.le h2
    have h4 := hband1 T hTP
    calc κ ^ i * W ≤ κ ^ (band T + 2) * W := mul_le_mul_of_nonneg_right h3 hW0.le
      _ = κ * (κ ^ (band T + 1) * W) := by ring
      _ ≤ κ * w₀ T := mul_le_mul_of_nonneg_left h4.le hκ0.le
  have hFw : ∀ i, ∀ T ∈ bandPairs P band i, κ * (κ ^ i * W) < w₀ T ∧ w₀ T ≤ κ ^ i * W :=
    fun i T hT => by
      obtain ⟨hTP, hTi⟩ := mem_bandPairs.mp hT
      have h1 := hband1 T hTP
      have h2 := hband2 T hTP
      rw [hTi] at h1 h2
      refine ⟨?_, h2⟩
      calc κ * (κ ^ i * W) = κ ^ (i + 1) * W := by ring
        _ < w₀ T := h1
  choose v hv0 _ hvq hvc using fun i => hCb C₀ hC₀0 n hn hCB ε hε hε1 L α β hαβ
    (heavyPairs P band i) (bandPairs P band i) (hGL i) (hFL i) (κ ^ i * W) κ m
    (mul_pos (pow_pos hκ0 i) hW0) hκ0 hm w₀ (hGw i) (hFw i)
  obtain ⟨w, hw⟩ : ∃ w : Fin n × Fin n → ℝ, w = fun T => if T ∈ P then v (band T) T else 0 :=
    ⟨_, rfl⟩
  have hwP : ∀ T ∈ P, w T = v (band T) T := fun T hT => by
    rw [hw]
    exact ite_eq_left hT
  have hwoff : ∀ T, T ∉ P → w T = 0 := fun T hT => by
    rw [hw]
    exact ite_eq_right hT
  have hw₀off : ∀ T ∈ H, T ∉ P → w₀ T = 0 := fun T hTH hTP =>
    le_antisymm (not_lt.mp fun h => hTP ((hmemP T).mpr ⟨hTH, h⟩)) (hw₀ T)
  have hcard : ∑ i ∈ range (J + 1), ((bandPairs P band i).card : ℝ) ≤ n ^ 2 := by
    have h1 : P.card = ∑ i ∈ range (J + 1), (bandPairs P band i).card := by
      unfold bandPairs
      exact card_eq_sum_card_fiberwise fun T hT =>
        mem_coe.mpr (mem_range.mpr (Nat.lt_succ_of_le (hJ T hT)))
    have h2 : (P.card : ℝ) ≤ H.card := by exact_mod_cast card_le_card hPH
    have h3 : ((∑ i ∈ range (J + 1), (bandPairs P band i).card : ℕ) : ℝ) ≤ n ^ 2 := by
      rw [← h1]
      exact h2.trans hcardH
    push_cast at h3
    exact h3
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 8192 * K ^ 2 * C₀ * n * κ / ε := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [hD]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hC₀0) hn0.le)
      hκ0.le) hε.le
  have hDn : D * n ^ 2 ≤ ε / 2 := by
    have hX : 8192 * K ^ 2 * C₀ * n ^ 3 * κ ≤ ε ^ 2 / 2 := by
      have hAn : 0 < A * (n : ℝ) ^ 2 := mul_pos hA0 (pow_pos hn0 2)
      refine le_of_mul_le_mul_right ?_ hAn
      have e1 : 8192 * K ^ 2 * C₀ * n ^ 3 * κ * (A * n ^ 2) =
          8192 * K ^ 2 * C₀ * (κ * (A * n ^ 5)) := by ring
      rw [e1, hκA, mul_one]
      have h1 : 1 ≤ (ε * n) ^ 2 := one_le_pow₀ hεn'
      have h2 : 8192 * K ^ 2 * C₀ ≤ A / 2 := by
        rw [hA]
        linarith
      have e2 : ε ^ 2 / 2 * (A * n ^ 2) = A / 2 * (ε * n) ^ 2 := by ring
      rw [e2]
      have hA2 : 0 ≤ A / 2 := by linarith
      have := mul_le_mul_of_nonneg_left h1 hA2
      linarith
    have e : D * n ^ 2 = 8192 * K ^ 2 * C₀ * n ^ 3 * κ / ε := by
      rw [hD]
      ring
    rw [e, div_le_iff₀ hε]
    calc 8192 * K ^ 2 * C₀ * n ^ 3 * κ ≤ ε ^ 2 / 2 := hX
      _ = ε / 2 * ε := by ring
  have he : ∀ i, 8192 * K ^ 2 * C₀ * n * κ * ((bandPairs P band i).card : ℝ) / ε =
      D * (bandPairs P band i).card := fun i => by
    rw [hD]
    ring
  refine ⟨w, ⟨fun T => ?_, fun T hT => hwoff T fun h => hT (hPH h), fun ν ψ => ?_⟩, ?_⟩
  · by_cases hT : T ∈ P
    · rw [hwP T hT]
      exact hv0 _ T
    · exact le_of_eq (hwoff T hT).symm
  · have hq := exchangeForm_eq_sum_bandPairs (twoValued L (α ν) (β ν)) hPH hJ
      (fun T _ hT => hwoff T hT) v hwP ψ
    have hq₀ := exchangeForm_eq_sum_bandPairs (twoValued L (α ν) (β ν)) hPH hJ
      hw₀off (fun _ => w₀) (fun T _ => rfl) ψ
    have hQ0 := exchangeForm_nonneg (E := H) (twoValued L (α ν) (β ν)) (fun T _ => hw₀ T) ψ
    have hGQ : ∀ i ∈ range (J + 1),
        exchangeForm (twoValued L (α ν) (β ν)) (heavyPairs P band i) w₀ ψ ≤
          exchangeForm (twoValued L (α ν) (β ν)) H w₀ ψ := fun i _ => by
      unfold exchangeForm
      exact sum_le_sum_of_subset_of_nonneg (fun T hT => hPH (mem_heavyPairs.mp hT).1)
        fun T _ _ => mul_nonneg (hw₀ T) (exchangeEnergy_nonneg _ _ _ _)
    have hup : ∀ i ∈ range (J + 1),
        exchangeForm (twoValued L (α ν) (β ν)) (bandPairs P band i) (v i) ψ ≤
          (1 + ε / 2) * exchangeForm (twoValued L (α ν) (β ν)) (bandPairs P band i) w₀ ψ +
            D * (bandPairs P band i).card *
              exchangeForm (twoValued L (α ν) (β ν)) (heavyPairs P band i) w₀ ψ :=
      fun i _ => by
        have h := (hvq i ν ψ).1
        rw [he i] at h
        exact h
    have hlo : ∀ i ∈ range (J + 1),
        (1 - ε / 2) * exchangeForm (twoValued L (α ν) (β ν)) (bandPairs P band i) w₀ ψ ≤
          exchangeForm (twoValued L (α ν) (β ν)) (bandPairs P band i) (v i) ψ +
            D * (bandPairs P band i).card *
              exchangeForm (twoValued L (α ν) (β ν)) (heavyPairs P band i) w₀ ψ :=
      fun i _ => by
        have h := (hvq i ν ψ).2
        rw [he i] at h
        exact h
    have key := sum_bounds_of_band_bounds (range (J + 1))
      (fun i => exchangeForm (twoValued L (α ν) (β ν)) (bandPairs P band i) (v i) ψ)
      (fun i => exchangeForm (twoValued L (α ν) (β ν)) (bandPairs P band i) w₀ ψ)
      (fun i => exchangeForm (twoValued L (α ν) (β ν)) (heavyPairs P band i) w₀ ψ)
      (fun i => ((bandPairs P band i).card : ℝ)) hq₀ hQ0 hD0 (fun i _ => Nat.cast_nonneg _)
      hGQ hcard hDn hup hlo
    rw [hq]
    exact key
  · have h1 : (supportCard H w : ℝ) ≤
        ∑ i ∈ range (J + 1), (supportCard (bandPairs P band i) (v i) : ℝ) := by
      exact_mod_cast supportCard_le_sum_bandPairs hJ (fun T _ hT => hwoff T hT) v hwP
    have hR : ∑ i ∈ range (J + 1), (representativeCount L P band i : ℝ) ≤ 8 * n := by
      exact_mod_cast sum_representativeCount_le L P band (J + 1)
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Cb * (m + 1) * Real.log (2 * n) ^ 6 / ε ^ 2 := ⟨_, rfl⟩
    have hl6 : 0 ≤ Real.log (2 * n) ^ 6 := pow_nonneg hlog0 6
    have hX0 : 0 ≤ X := by
      rw [hX]
      exact div_nonneg (mul_nonneg (mul_nonneg hCb0 (by positivity)) hl6) (sq_nonneg ε)
    have h2 : ∑ i ∈ range (J + 1), (supportCard (bandPairs P band i) (v i) : ℝ) ≤
        X * ∑ i ∈ range (J + 1), (representativeCount L P band i : ℝ) := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => (hvc i).trans (le_of_eq ?_)
      rw [hX, representativeCount]
      ring
    have h3 := mul_le_mul_of_nonneg_left hR hX0
    have h4 : X * (8 * n) ≤
        (8 * Cb * ((a : ℝ) + 22) + 1) * n * Real.log (2 * n) ^ 7 / ε ^ 2 := by
      have hCb8 : 0 ≤ 8 * Cb := by linarith
      have s1 : 8 * Cb * ((m : ℝ) + 1) ≤ 8 * Cb * ((a + 22) * Real.log (2 * n)) :=
        mul_le_mul_of_nonneg_left hm1 hCb8
      have s2 := mul_le_mul_of_nonneg_right s1 (mul_nonneg hn0.le hl6)
      have s3 : 0 ≤ (n : ℝ) * Real.log (2 * n) ^ 7 := mul_nonneg hn0.le (pow_nonneg hlog0 7)
      have hfin : 8 * Cb * ((m : ℝ) + 1) * n * Real.log (2 * n) ^ 6 ≤
          (8 * Cb * ((a : ℝ) + 22) + 1) * n * Real.log (2 * n) ^ 7 := by
        linarith
      have e : X * (8 * n) = 8 * Cb * ((m : ℝ) + 1) * n * Real.log (2 * n) ^ 6 / ε ^ 2 := by
        rw [hX]
        ring
      rw [e]
      exact div_le_div_of_nonneg_right hfin (sq_nonneg ε)
    linarith

theorem entangledRangeSparsification : EntangledRangeSparsification :=
  entangledRangeSparsification_of bipartiteUnitSparsification bipartiteWeightedSparsification

end B0156
