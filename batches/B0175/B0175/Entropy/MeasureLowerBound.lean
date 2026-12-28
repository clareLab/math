module

public import B0175.Entropy.SecondMoment
public import B0175.Entropy.Haar
public import B0175.Entropy.Variational
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Instances.EReal.Lemmas

@[expose] public section

namespace B0175

open MeasureTheory Filter Topology

theorem card_image_le_two_mul {E P : Type*} [AddCommGroup E] [Fintype E] [DecidableEq E]
    [AddCommGroup P] [DecidableEq P] (f : E →+ P) (S : Finset E)
    (hS : Fintype.card E ≤ 2 * S.card) :
    (Finset.univ.image f).card ≤ 2 * (S.image f).card := by
  set k := (Finset.univ.filter fun e => f e = 0).card with hk
  have hk0 : 0 < k := Finset.card_pos.mpr ⟨0, by simp⟩
  have h1 : S.card ≤ k * (S.image f).card := by
    refine Finset.card_le_mul_card_image S k fun y hy => ?_
    obtain ⟨e₀, _, he₀⟩ := Finset.mem_image.mp hy
    rw [hk, ← card_fibre_eq_card_ker f he₀]
    exact Finset.card_le_card fun e he => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact he.2
  have h2 := card_ker_mul_card_range f
  rw [← hk] at h2
  have h3 : k * (Finset.univ.image f).card ≤ k * (2 * (S.image f).card) := by
    rw [h2]
    calc Fintype.card E ≤ 2 * S.card := hS
      _ ≤ 2 * (k * (S.image f).card) := Nat.mul_le_mul_left 2 h1
      _ = k * (2 * (S.image f).card) := by ring
  exact Nat.le_of_mul_le_mul_left h3 hk0

section Deviation

variable {E Q V : Type*} [AddCommGroup E] [Fintype E] [DecidableEq E] [AddCommGroup Q]
  [Fintype Q] [DecidableEq Q] [Fintype V] [DecidableEq V]

theorem card_deviation_le (ψ : V → E →+ Q) (R : Finset Q)
    (hR : ∀ v, Finset.univ.image (ψ v) = R) (D : Finset (V × V))
    (hD : ∀ v v', (v, v') ∉ D → Finset.univ.image (fun e => (ψ v e, ψ v' e)) = R ×ˢ R)
    {δ : ℝ} (hδ : 0 < δ) [Nonempty V] :
    ((Finset.univ.filter fun e => δ < ∑ q : Q,
        |((Finset.univ.filter fun v => ψ v e = q).card : ℝ) / Fintype.card V -
          (if q ∈ R then (R.card : ℝ)⁻¹ else 0)|).card : ℝ) * (Fintype.card V * δ) ^ 2 ≤
      (Fintype.card Q : ℝ) ^ 3 * (Fintype.card E * D.card) := by
  have hsq0 := sum_sq_count_sub_le ψ R hR D hD
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hM : (0 : ℝ) < Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨S, hS⟩ : ∃ S : Q → E → ℝ,
      ∀ q e, ((Finset.univ.filter fun v => ψ v e = q).card : ℝ) = S q e :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : Q → ℝ, ∀ q, (if q ∈ R then (R.card : ℝ)⁻¹ else 0) = m q :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨n, hn_def⟩ : ∃ n : ℝ, (Fintype.card V : ℝ) = n := ⟨_, rfl⟩
  obtain ⟨M, hM_def⟩ : ∃ M : ℝ, (Fintype.card Q : ℝ) = M := ⟨_, rfl⟩
  have hsq : ∀ q, ∑ e : E, (S q e - n * m q) ^ 2 ≤ Fintype.card E * D.card := by
    intro q
    have h := hsq0 q
    simp only [hS, hm, hn_def] at h
    exact h
  simp only [hS, hm, hn_def, hM_def]
  rw [hn_def] at hn
  rw [hM_def] at hM
  obtain ⟨t, ht_def⟩ : ∃ t : ℝ, n * δ / M = t := ⟨_, rfl⟩
  have ht : 0 < t := by
    rw [← ht_def]
    positivity
  have hbad : ∀ q, ((Finset.univ.filter fun e => t < |S q e - n * m q|).card : ℝ) * t ^ 2 ≤
      Fintype.card E * D.card := fun q =>
    (card_large_deviation_le (S q) (c := n * m q) ht).trans (hsq q)
  have hsub : (Finset.univ.filter fun e => δ < ∑ q : Q, |S q e / n - m q|) ⊆
      Finset.univ.biUnion fun q => Finset.univ.filter fun e => t < |S q e - n * m q| := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    rw [Finset.mem_biUnion]
    by_contra hne
    have hle : ∀ q, |S q e / n - m q| ≤ δ / M := by
      intro q
      have hq : ¬ t < |S q e - n * m q| := fun h =>
        hne ⟨q, Finset.mem_univ q, Finset.mem_filter.mpr ⟨Finset.mem_univ e, h⟩⟩
      rw [not_lt] at hq
      have heq : (S q e - n * m q) / n = S q e / n - m q := by
        rw [sub_div, mul_div_cancel_left₀ _ hn.ne']
      rw [← heq, abs_div, abs_of_pos hn, div_le_iff₀ hn]
      calc |S q e - n * m q| ≤ t := hq
        _ = δ / M * n := by
          rw [← ht_def]
          ring
    have hsum := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => hle q
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hM_def] at hsum
    have hMδ : M * (δ / M) = δ := by
      rw [mul_div_assoc', mul_div_cancel_left₀ _ hM.ne']
    linarith
  have hcard : ((Finset.univ.filter fun e => δ < ∑ q : Q, |S q e / n - m q|).card : ℝ) ≤
      ∑ q : Q, ((Finset.univ.filter fun e => t < |S q e - n * m q|).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have htsq : t ^ 2 * M ^ 2 = (n * δ) ^ 2 := by
    rw [← ht_def, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hM.ne')]
  have hsumbad : (∑ q : Q, ((Finset.univ.filter fun e => t < |S q e - n * m q|).card : ℝ)) *
      t ^ 2 ≤ M * (Fintype.card E * D.card) := by
    rw [Finset.sum_mul]
    calc ∑ q : Q, ((Finset.univ.filter fun e => t < |S q e - n * m q|).card : ℝ) * t ^ 2
        ≤ ∑ _q : Q, ((Fintype.card E : ℝ) * D.card) := Finset.sum_le_sum fun q _ => hbad q
      _ = M * (Fintype.card E * D.card) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hM_def]
  have hfin : ((Finset.univ.filter fun e => δ < ∑ q : Q, |S q e / n - m q|).card : ℝ) *
      t ^ 2 ≤ M * (Fintype.card E * D.card) :=
    (mul_le_mul_of_nonneg_right hcard (sq_nonneg t)).trans hsumbad
  calc ((Finset.univ.filter fun e => δ < ∑ q : Q, |S q e / n - m q|).card : ℝ) * (n * δ) ^ 2
      = ((Finset.univ.filter fun e => δ < ∑ q : Q, |S q e / n - m q|).card : ℝ) * t ^ 2 *
          M ^ 2 := by rw [mul_assoc, htsq]
    _ ≤ M * (Fintype.card E * D.card) * M ^ 2 :=
        mul_le_mul_of_nonneg_right hfin (sq_nonneg M)
    _ = M ^ 3 * (Fintype.card E * D.card) := by ring

end Deviation

variable {G A : Type*} [Group G] [AddCommGroup A]

def patternMap (W : Finset G) (K : ℕ) : (G → ℕ → A) →+ (W → Fin K → A) where
  toFun x w i := x w i
  map_zero' := rfl
  map_add' _ _ := rfl

def namePatternMap {N : Subgroup G} (W : Finset G) (K : ℕ) (v : G ⧸ N) :
    (G ⧸ N → ℕ → A) →+ (W → Fin K → A) where
  toFun φ w i := φ ((w : G)⁻¹ • v) i
  map_zero' := rfl
  map_add' _ _ := rfl

def truncation (V : Type*) (K : ℕ) : (V → ℕ → A) →+ (V → Fin K → A) where
  toFun φ v i := φ v i
  map_zero' := rfl
  map_add' _ _ := rfl

omit [Group G] in
theorem measurableSet_patternMap_preimage [MeasurableSpace A] [MeasurableSingletonClass A]
    (W : Finset G) (K : ℕ) (π : W → Fin K → A) :
    MeasurableSet ((patternMap (A := A) W K) ⁻¹' {π}) := by
  have h : (patternMap (A := A) W K) ⁻¹' {π} =
      ⋂ w : W, ⋂ i : Fin K, (fun x : G → ℕ → A => x w i) ⁻¹' {π w i} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter]
    exact ⟨fun h w i => congr_fun (congr_fun h w) i,
      fun h => funext fun w => funext fun i => h w i⟩
  rw [h]
  exact MeasurableSet.iInter fun w => MeasurableSet.iInter fun i =>
    ((measurable_pi_apply (i : ℕ)).comp (measurable_pi_apply (w : G)))
      (measurableSet_singleton _)

theorem le_log_natCast_div {m n : ℕ} {B : ℝ} (hB : 0 < B) (hm : B ≤ m) :
    ((Real.log B / n : ℝ) : EReal) ≤ ENNReal.log (m : ENNReal) / (n : EReal) := by
  have h1 : (Real.log B : EReal) ≤ ENNReal.log (m : ENNReal) := by
    rw [← ENNReal.log_ofReal_of_pos hB]
    refine ENNReal.log_monotone ?_
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hm
  rw [EReal.coe_div, ← EReal.coe_natCast]
  exact EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr (Nat.cast_nonneg n)) h1

variable [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [MeasurableAdd A]

open Classical in
omit [Group G] [DecidableEq A] in
theorem measure_cylinder_map_firstCoordinates {X : AddSubgroup (G → ℕ → A)}
    {μ : Measure (G → ℕ → A)} [IsProbabilityMeasure μ] (hμX : μ X = 1)
    (hinv : ∀ y ∈ X, μ.map (· + y) = μ) (W : Finset G) (K : ℕ) (π : W → Fin K → A) :
    ((μ.map (firstCoordinates K)) {x | ∀ w : W, x w = π w}).toReal =
      if π ∈ patternMap W K '' (X : Set (G → ℕ → A)) then
        ((Nat.card (patternMap W K '' (X : Set (G → ℕ → A))) : ℝ))⁻¹ else 0 := by
  have hpre : firstCoordinates K ⁻¹' {x : G → Fin K → A | ∀ w : W, x w = π w} =
      (patternMap (A := A) W K) ⁻¹' {π} := by
    ext x
    exact ⟨fun h => funext fun w => h w, fun h w => congr_fun h w⟩
  rw [Measure.map_apply (measurable_firstCoordinates K) (measurableSet_cylinder W π), hpre]
  split_ifs with hπ
  · rw [measure_fibre_eq_inv_card hμX hinv (patternMap W K)
      (measurableSet_patternMap_preimage W K) hπ, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  · have hsub : (X : Set (G → ℕ → A)) ⊆ ((patternMap (A := A) W K) ⁻¹' {π})ᶜ := by
      intro x hx hxπ
      exact hπ ⟨x, hx, hxπ⟩
    have h1 : μ ((patternMap (A := A) W K) ⁻¹' {π})ᶜ = 1 := by
      refine le_antisymm prob_le_one ?_
      rw [← hμX]
      exact measure_mono hsub
    rw [(prob_compl_eq_one_iff (measurableSet_patternMap_preimage W K π)).mp h1,
      ENNReal.toReal_zero]

open Classical in
theorem truncation_mem_measureMicrostates {X : AddSubgroup (G → ℕ → A)}
    {μ : Measure (G → ℕ → A)} [IsProbabilityMeasure μ] (hμX : μ X = 1)
    (hinv : ∀ y ∈ X, μ.map (· + y) = μ) {N : Subgroup G} [N.FiniteIndex]
    [Fintype (G ⧸ N)] (W : Finset G) (K : ℕ) {δ : ℝ} (R : Finset (W → Fin K → A))
    (hR : (R : Set (W → Fin K → A)) = patternMap W K '' (X : Set (G → ℕ → A)))
    (φ : G ⧸ N → ℕ → A)
    (hφ : ¬ δ < ∑ q : W → Fin K → A,
      |((Finset.univ.filter fun v => namePatternMap W K v φ = q).card : ℝ) /
          Fintype.card (G ⧸ N) - (if q ∈ R then (R.card : ℝ)⁻¹ else 0)|) :
    truncation (G ⧸ N) K φ ∈ measureMicrostates (μ.map (firstCoordinates K)) N W δ := by
  classical
  simp only [measureMicrostates, Set.mem_ofPred_eq]
  rw [finsum_eq_sum_of_fintype]
  refine le_of_eq_of_le (Finset.sum_congr rfl fun q _ => ?_) (not_lt.mp hφ)
  have hcard : Nat.card {v : G ⧸ N // ∀ w : W, truncation (G ⧸ N) K φ ((w : G)⁻¹ • v) = q w} =
      (Finset.univ.filter fun v => namePatternMap W K v φ = q).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
  have hidx : (N.index : ℝ) = Fintype.card (G ⧸ N) := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  have hRc : Nat.card (R : Set (W → Fin K → A)) = R.card := by simp
  rw [hcard, hidx, measure_cylinder_map_firstCoordinates hμX hinv W K q, ← hR, hRc]
  simp

theorem le_iInf_coordinateSoficMeasureEntropy {X : AddSubgroup (G → ℕ → A)}
    {μ : Measure (G → ℕ → A)} [IsProbabilityMeasure μ] (hμX : μ X = 1)
    (hinv : ∀ y ∈ X, μ.map (· + y) = μ) {c : ℕ → Subgroup G} [∀ j, (c j).FiniteIndex]
    (hn : Tendsto (fun j => (c j).index) atTop atTop)
    (E : ∀ j, AddSubgroup (G ⧸ c j → ℕ → A))
    (hE : ∀ j, (E j : Set (G ⧸ c j → ℕ → A)).Finite)
    (hR : ∀ (K' : ℕ) (W : Finset G), ∀ᶠ j in atTop, ∀ v : G ⧸ c j,
      namePatternMap W K' v '' (E j : Set (G ⧸ c j → ℕ → A)) =
        patternMap W K' '' (X : Set (G → ℕ → A)))
    (hD : ∀ (K' : ℕ) (W : Finset G), ∃ D : ∀ j, Finset ((G ⧸ c j) × (G ⧸ c j)),
      Tendsto (fun j => ((D j).card : ℝ) / ((c j).index : ℝ) ^ 2) atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, ∀ v v' : G ⧸ c j, (v, v') ∉ D j →
        (fun φ => (namePatternMap W K' v φ, namePatternMap W K' v' φ)) ''
            (E j : Set (G ⧸ c j → ℕ → A)) =
          (patternMap W K' '' (X : Set (G → ℕ → A))) ×ˢ
            (patternMap W K' '' (X : Set (G → ℕ → A))))
    (K : ℕ) {γ : ℝ} (γs : ℕ → ℝ) (hγs : Tendsto γs atTop (𝓝 γ))
    (hγ : ∀ᶠ j in atTop, γs j ≤ Real.log (Nat.card (truncation (G ⧸ c j) K ''
      (E j : Set (G ⧸ c j → ℕ → A)))) / (c j).index) :
    (γ : EReal) ≤ ⨅ (K' : ℕ) (h : K ≤ K') (W : Finset G) (δ : ℝ) (_ : 0 < δ), limsup (fun j =>
      ENNReal.log (Nat.card (restrictCoordinates h ''
        measureMicrostates (μ.map (firstCoordinates K')) (c j) W δ)) /
          ((c j).index : EReal)) atTop := by
  classical
  refine le_iInf fun K' => le_iInf fun hKK' => le_iInf fun W =>
    le_iInf fun δ => le_iInf fun hδ => ?_
  obtain ⟨D, hD0, hDj⟩ := hD K' W
  have hMpos : (0 : ℝ) < Fintype.card (W → Fin K' → A) := Nat.cast_pos.mpr Fintype.card_pos
  have hev : ∀ᶠ j in atTop, ((D j).card : ℝ) / ((c j).index : ℝ) ^ 2 <
      δ ^ 2 / (2 * (Fintype.card (W → Fin K' → A) : ℝ) ^ 3) :=
    hD0.eventually (gt_mem_nhds (by positivity))
  let r : ℕ → ℝ := fun j => γs j - Real.log 2 / (c j).index
  have h2 : Tendsto (fun j => Real.log 2 / ((c j).index : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  have hr : Tendsto r atTop (𝓝 γ) := by
    simpa [r] using hγs.sub h2
  have hrE : Tendsto (fun j => (r j : EReal)) atTop (𝓝 (γ : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp hr
  rw [← hrE.limsup_eq]
  refine limsup_le_limsup (((hR K' W).and ((hev.and hDj).and hγ)).mono fun j hj => ?_)
  obtain ⟨hRj, ⟨hevj, hDjj⟩, hγj⟩ := hj
  let : Fintype (G ⧸ c j) := Fintype.ofFinite _
  have : Finite (E j) := (hE j).to_subtype
  let : Fintype (E j) := Fintype.ofFinite _
  have hidx : ((c j).index : ℝ) = Fintype.card (G ⧸ c j) := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  let ψ : G ⧸ c j → E j →+ (W → Fin K' → A) := fun v =>
    (namePatternMap W K' v).comp (E j).subtype
  let R : Finset (W → Fin K' → A) :=
    (Set.toFinite (patternMap W K' '' (X : Set (G → ℕ → A)))).toFinset
  have hRcoe : (R : Set (W → Fin K' → A)) = patternMap W K' '' (X : Set (G → ℕ → A)) :=
    Set.Finite.coe_toFinset _
  have hR' : ∀ v, Finset.univ.image (ψ v) = R := by
    intro v
    ext q
    simp only [Finset.mem_image, Finset.mem_univ, true_and, R, Set.Finite.mem_toFinset]
    rw [← hRj v]
    constructor
    · rintro ⟨e, rfl⟩
      exact ⟨e.1, e.2, rfl⟩
    · rintro ⟨φ, hφ, rfl⟩
      exact ⟨⟨φ, hφ⟩, rfl⟩
  have hD' : ∀ v v', (v, v') ∉ D j →
      Finset.univ.image (fun e => (ψ v e, ψ v' e)) = R ×ˢ R := by
    intro v v' hvv'
    ext q
    simp only [Finset.mem_image, Finset.mem_univ, true_and, R, Finset.mem_product,
      Set.Finite.mem_toFinset]
    rw [← Set.mem_prod, ← hDjj v v' hvv']
    constructor
    · rintro ⟨e, rfl⟩
      exact ⟨e.1, e.2, rfl⟩
    · rintro ⟨φ, hφ, rfl⟩
      exact ⟨⟨φ, hφ⟩, rfl⟩
  have hdev := card_deviation_le ψ R hR' (D j) hD' hδ
  set bad := Finset.univ.filter fun e : E j => δ < ∑ q : W → Fin K' → A,
    |((Finset.univ.filter fun v => ψ v e = q).card : ℝ) / Fintype.card (G ⧸ c j) -
      (if q ∈ R then (R.card : ℝ)⁻¹ else 0)| with hbad_def
  let good := badᶜ
  have hEpos : (0 : ℝ) < Fintype.card (E j) := Nat.cast_pos.mpr Fintype.card_pos
  have hbad_lt : (bad.card : ℝ) * 2 < Fintype.card (E j) := by
    rw [hidx] at hevj
    have hD2 : ((D j).card : ℝ) * (2 * (Fintype.card (W → Fin K' → A) : ℝ) ^ 3) <
        δ ^ 2 * (Fintype.card (G ⧸ c j) : ℝ) ^ 2 := by
      have hnpos : (0 : ℝ) < Fintype.card (G ⧸ c j) := Nat.cast_pos.mpr Fintype.card_pos
      rwa [div_lt_div_iff₀ (by positivity) (by positivity)] at hevj
    have hpos : (0 : ℝ) < (Fintype.card (G ⧸ c j) * δ) ^ 2 := by
      have hnpos : (0 : ℝ) < Fintype.card (G ⧸ c j) := Nat.cast_pos.mpr Fintype.card_pos
      positivity
    refine lt_of_mul_lt_mul_right ?_ hpos.le
    have h3 := mul_lt_mul_of_pos_left hD2 hEpos
    nlinarith [hdev, h3]
  have hgood : Fintype.card (E j) ≤ 2 * good.card := by
    have hc : good.card + bad.card = Fintype.card (E j) := by
      rw [Finset.card_compl, Nat.sub_add_cancel (Finset.card_le_univ bad)]
    have h := congrArg (fun k : ℕ => (k : ℝ)) hc
    simp only [Nat.cast_add] at h
    have : (Fintype.card (E j) : ℝ) ≤ 2 * good.card := by linarith
    exact_mod_cast this
  let f : E j →+ (G ⧸ c j → Fin K → A) := (truncation (G ⧸ c j) K).comp (E j).subtype
  have hhalf := card_image_le_two_mul f good hgood
  have hfE : Nat.card (truncation (G ⧸ c j) K '' (E j : Set (G ⧸ c j → ℕ → A))) =
      (Finset.univ.image f).card := by
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun φ => ?_)
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact ⟨⟨e, he⟩, rfl⟩
    · rintro ⟨e, rfl⟩
      exact ⟨e.1, e.2, rfl⟩
  have hsubset : ((good.image f : Finset _) : Set (G ⧸ c j → Fin K → A)) ⊆
      restrictCoordinates hKK' '' measureMicrostates (μ.map (firstCoordinates K')) (c j) W δ := by
    intro φ hφ
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hφ
    obtain ⟨e, he, rfl⟩ := hφ
    refine ⟨truncation (G ⧸ c j) K' e.1, ?_, rfl⟩
    refine truncation_mem_measureMicrostates hμX hinv W K' R hRcoe e.1 ?_
    exact fun h => (Finset.mem_compl.mp he) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hcardle : ((good.image f).card : ℝ) ≤ Nat.card (restrictCoordinates hKK' ''
      measureMicrostates (μ.map (firstCoordinates K')) (c j) W δ) := by
    have h1 : (good.image f).card =
        Nat.card ((good.image f : Finset _) : Set (G ⧸ c j → Fin K → A)) := by simp
    rw [h1]
    exact_mod_cast Nat.card_mono (Set.toFinite _) hsubset
  have hT1 : (1 : ℝ) ≤ Nat.card (truncation (G ⧸ c j) K '' (E j : Set (G ⧸ c j → ℕ → A))) := by
    have : Finite (truncation (G ⧸ c j) K '' (E j : Set (G ⧸ c j → ℕ → A))) :=
      ((hE j).image _).to_subtype
    have : Nonempty (truncation (G ⧸ c j) K '' (E j : Set (G ⧸ c j → ℕ → A))) :=
      ⟨⟨0, 0, (E j).zero_mem, map_zero _⟩⟩
    exact Nat.one_le_cast.mpr Nat.card_pos
  have hT0 : (0 : ℝ) < Nat.card (truncation (G ⧸ c j) K '' (E j : Set (G ⧸ c j → ℕ → A))) :=
    lt_of_lt_of_le one_pos hT1
  have hB : (0 : ℝ) <
      (Nat.card (truncation (G ⧸ c j) K '' (E j : Set (G ⧸ c j → ℕ → A))) : ℝ) / 2 :=
    div_pos hT0 two_pos
  have hBle : (Nat.card (truncation (G ⧸ c j) K '' (E j : Set (G ⧸ c j → ℕ → A))) : ℝ) / 2 ≤
      Nat.card (restrictCoordinates hKK' ''
        measureMicrostates (μ.map (firstCoordinates K')) (c j) W δ) := by
    rw [hfE, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have : ((Finset.univ.image f).card : ℝ) ≤ 2 * (good.image f).card := by
      exact_mod_cast hhalf
    linarith
  have hrj : r j ≤ Real.log ((Nat.card (truncation (G ⧸ c j) K ''
      (E j : Set (G ⧸ c j → ℕ → A))) : ℝ) / 2) / (c j).index := by
    rw [Real.log_div hT0.ne' (by norm_num), sub_div]
    simp only [r]
    linarith
  exact (EReal.coe_le_coe_iff.mpr hrj).trans (le_log_natCast_div hB hBle)

theorem le_coordinateSoficMeasureEntropy {X : AddSubgroup (G → ℕ → A)}
    {μ : Measure (G → ℕ → A)} [IsProbabilityMeasure μ] (hμX : μ X = 1)
    (hinv : ∀ y ∈ X, μ.map (· + y) = μ) {c : ℕ → Subgroup G} [∀ j, (c j).FiniteIndex]
    (hn : Tendsto (fun j => (c j).index) atTop atTop)
    (E : ∀ j, AddSubgroup (G ⧸ c j → ℕ → A))
    (hE : ∀ j, (E j : Set (G ⧸ c j → ℕ → A)).Finite)
    (hR : ∀ (K' : ℕ) (W : Finset G), ∀ᶠ j in atTop, ∀ v : G ⧸ c j,
      namePatternMap W K' v '' (E j : Set (G ⧸ c j → ℕ → A)) =
        patternMap W K' '' (X : Set (G → ℕ → A)))
    (hD : ∀ (K' : ℕ) (W : Finset G), ∃ D : ∀ j, Finset ((G ⧸ c j) × (G ⧸ c j)),
      Tendsto (fun j => ((D j).card : ℝ) / ((c j).index : ℝ) ^ 2) atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, ∀ v v' : G ⧸ c j, (v, v') ∉ D j →
        (fun φ => (namePatternMap W K' v φ, namePatternMap W K' v' φ)) ''
            (E j : Set (G ⧸ c j → ℕ → A)) =
          (patternMap W K' '' (X : Set (G → ℕ → A))) ×ˢ
            (patternMap W K' '' (X : Set (G → ℕ → A))))
    (K : ℕ) {γ : ℝ} (γs : ℕ → ℝ) (hγs : Tendsto γs atTop (𝓝 γ))
    (hγ : ∀ᶠ j in atTop, γs j ≤ Real.log (Nat.card (truncation (G ⧸ c j) K ''
      (E j : Set (G ⧸ c j → ℕ → A)))) / (c j).index) :
    (γ : EReal) ≤ coordinateSoficMeasureEntropy μ c := by
  unfold coordinateSoficMeasureEntropy
  exact le_iSup_of_le K (le_iInf_coordinateSoficMeasureEntropy hμX hinv hn E hE hR hD K γs hγs hγ)

theorem restrictCoordinates_refl {V A : Type*} {K : ℕ} :
    (restrictCoordinates (le_refl K) : (V → Fin K → A) → V → Fin K → A) = id :=
  rfl

theorem le_soficMeasureEntropy_map_firstCoordinates {X : AddSubgroup (G → ℕ → A)}
    {μ : Measure (G → ℕ → A)} [IsProbabilityMeasure μ] (hμX : μ X = 1)
    (hinv : ∀ y ∈ X, μ.map (· + y) = μ) {c : ℕ → Subgroup G} [∀ j, (c j).FiniteIndex]
    (hn : Tendsto (fun j => (c j).index) atTop atTop)
    (E : ∀ j, AddSubgroup (G ⧸ c j → ℕ → A))
    (hE : ∀ j, (E j : Set (G ⧸ c j → ℕ → A)).Finite)
    (hR : ∀ (K' : ℕ) (W : Finset G), ∀ᶠ j in atTop, ∀ v : G ⧸ c j,
      namePatternMap W K' v '' (E j : Set (G ⧸ c j → ℕ → A)) =
        patternMap W K' '' (X : Set (G → ℕ → A)))
    (hD : ∀ (K' : ℕ) (W : Finset G), ∃ D : ∀ j, Finset ((G ⧸ c j) × (G ⧸ c j)),
      Tendsto (fun j => ((D j).card : ℝ) / ((c j).index : ℝ) ^ 2) atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, ∀ v v' : G ⧸ c j, (v, v') ∉ D j →
        (fun φ => (namePatternMap W K' v φ, namePatternMap W K' v' φ)) ''
            (E j : Set (G ⧸ c j → ℕ → A)) =
          (patternMap W K' '' (X : Set (G → ℕ → A))) ×ˢ
            (patternMap W K' '' (X : Set (G → ℕ → A))))
    (K : ℕ) {γ : ℝ} (γs : ℕ → ℝ) (hγs : Tendsto γs atTop (𝓝 γ))
    (hγ : ∀ᶠ j in atTop, γs j ≤ Real.log (Nat.card (truncation (G ⧸ c j) K ''
      (E j : Set (G ⧸ c j → ℕ → A)))) / (c j).index) :
    (γ : EReal) ≤ soficMeasureEntropy (μ.map (firstCoordinates K)) c := by
  refine (le_iInf_coordinateSoficMeasureEntropy hμX hinv hn E hE hR hD K γs hγs hγ).trans ?_
  refine (iInf_le _ K).trans ((iInf_le _ (le_refl K)).trans (le_of_eq ?_))
  unfold soficMeasureEntropy
  simp only [restrictCoordinates_refl, Set.image_id]

end B0175
