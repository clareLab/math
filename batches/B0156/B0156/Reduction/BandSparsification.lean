module

public import B0156.Reduction.QuotientSparsification

@[expose] public section

namespace B0156

open Matrix Finset

variable {n : ℕ}

noncomputable def quotientWeight (E : Finset (Fin n × Fin n))
    (π : Fin n × Fin n → Fin n × Fin n) (w : Fin n × Fin n → ℝ) (e : Fin n × Fin n) : ℝ :=
  ∑ T ∈ E.filter fun T => π T = e, w T

lemma sum_quotientWeight_mul (E : Finset (Fin n × Fin n)) (π : Fin n × Fin n → Fin n × Fin n)
    (w f : Fin n × Fin n → ℝ) :
    ∑ e ∈ E.image π, quotientWeight E π w e * f e = ∑ T ∈ E, w T * f (π T) := by
  unfold quotientWeight
  rw [← sum_fiberwise_of_maps_to (g := π) (t := E.image π) fun T hT => mem_image_of_mem π hT]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun T hT => ?_
  rw [(mem_filter.mp hT).2]

lemma sum_quotientWeight (E : Finset (Fin n × Fin n)) (π : Fin n × Fin n → Fin n × Fin n)
    (w : Fin n × Fin n → ℝ) : ∑ e ∈ E.image π, quotientWeight E π w e = ∑ T ∈ E, w T := by
  have h := sum_quotientWeight_mul E π w 1
  simpa using h

noncomputable def liftedWeight (E : Finset (Fin n × Fin n))
    (σ : Fin n × Fin n → Fin n × Fin n) (u : Fin n × Fin n → ℝ) (T : Fin n × Fin n) : ℝ :=
  ∑ e ∈ E, if σ e = T then u e else 0

lemma exchangeForm_liftedWeight (s : Fin n → ℝ) {E F : Finset (Fin n × Fin n)}
    {σ : Fin n × Fin n → Fin n × Fin n} (hσ : ∀ e ∈ E, σ e ∈ F) (u : Fin n × Fin n → ℝ)
    (ψ : Config n → ℂ) :
    exchangeForm s F (liftedWeight E σ u) ψ =
      ∑ e ∈ E, u e * exchangeEnergy s ψ (σ e).1 (σ e).2 := by
  unfold exchangeForm liftedWeight
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  rw [sum_ite_eq, ite_eq_left (hσ e he)]

lemma liftedWeight_nonneg {E : Finset (Fin n × Fin n)} {σ : Fin n × Fin n → Fin n × Fin n}
    {u : Fin n × Fin n → ℝ} (hu : ∀ e, 0 ≤ u e) (T : Fin n × Fin n) :
    0 ≤ liftedWeight E σ u T :=
  sum_nonneg fun e _ => by
    split_ifs
    · exact hu e
    · exact le_refl 0

lemma liftedWeight_eq_zero {E F : Finset (Fin n × Fin n)} {σ : Fin n × Fin n → Fin n × Fin n}
    (hσ : ∀ e ∈ E, σ e ∈ F) (u : Fin n × Fin n → ℝ) {T : Fin n × Fin n} (hT : T ∉ F) :
    liftedWeight E σ u T = 0 :=
  sum_eq_zero fun e he => ite_eq_right fun h : σ e = T => hT (h ▸ hσ e he)

lemma supportCard_liftedWeight_le {E F : Finset (Fin n × Fin n)}
    {σ : Fin n × Fin n → Fin n × Fin n} (u : Fin n × Fin n → ℝ) :
    supportCard F (liftedWeight E σ u) ≤ supportCard E u := by
  classical
  unfold supportCard
  have hsub : F.filter (fun T => liftedWeight E σ u T ≠ 0) ⊆
      (E.filter fun e => u e ≠ 0).image σ := by
    intro T hT
    obtain ⟨-, hT0⟩ := mem_filter.mp hT
    obtain ⟨e, he, he0⟩ := exists_ne_zero_of_sum_ne_zero hT0
    have h1 : σ e = T := by
      by_contra h
      exact he0 (ite_eq_right h)
    have h2 : u e ≠ 0 := by
      rw [ite_eq_left h1] at he0
      exact he0
    exact mem_image.mpr ⟨e, mem_filter.mpr ⟨he, h2⟩, h1⟩
  exact (card_le_card hsub).trans card_image_le

set_option maxHeartbeats 1000000 in
theorem bandSparsification : ∀ K : ℝ, 1 ≤ K → ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ C₀ : ℝ, 0 ≤ C₀ →
    ∀ n : ℕ, 2 ≤ n → ComparisonBound n K C₀ → ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∀ (L : Finset (Fin n)) (α β : Fin k → ℝ), (∀ ν, 1 ≤ α ν ∧ α ν ≤ K ∧ 1 ≤ β ν ∧ β ν ≤ K) →
    ∀ G F : Finset (Fin n × Fin n), (∀ T ∈ G, T.1 ∈ L ∧ T.2 ∉ L) →
    (∀ T ∈ F, T.1 ∈ L ∧ T.2 ∉ L) → ∀ (t κ : ℝ) (m : ℕ), 0 < t → 0 < κ →
    (n : ℝ) ^ 2 ≤ 2 ^ m * κ → ∀ w₀ : Fin n × Fin n → ℝ, (∀ T ∈ G, t ≤ κ * w₀ T) →
    (∀ T ∈ F, κ * t < w₀ T ∧ w₀ T ≤ t) →
    ∃ w : Fin n × Fin n → ℝ, (∀ T, 0 ≤ w T) ∧ (∀ T, T ∉ F → w T = 0) ∧
      (∀ ν ψ, exchangeForm (twoValued L (α ν) (β ν)) F w ψ ≤
          (1 + ε / 2) * exchangeForm (twoValued L (α ν) (β ν)) F w₀ ψ +
            8192 * K ^ 2 * C₀ * n * κ * F.card / ε *
              exchangeForm (twoValued L (α ν) (β ν)) G w₀ ψ ∧
        (1 - ε / 2) * exchangeForm (twoValued L (α ν) (β ν)) F w₀ ψ ≤
          exchangeForm (twoValued L (α ν) (β ν)) F w ψ +
            8192 * K ^ 2 * C₀ * n * κ * F.card / ε *
              exchangeForm (twoValued L (α ν) (β ν)) G w₀ ψ) ∧
      (supportCard F w : ℝ) ≤ C * (m + 1) *
        ((vertexSet (crossingPairs G F)).image
          (componentRepresentative (underlyingGraph G) L)).card *
            Real.log (2 * n) ^ 6 / ε ^ 2 := by
  intro K hK k
  obtain ⟨Cb, hCb0, hCb⟩ := boundedRatioSparsification K hK k
  refine ⟨64 * Cb, by positivity, fun C₀ hC₀ n hn hCB ε hε hε1 L α β hαβ G F hG hF t κ m ht
    hκ hm w₀ hGw hFw => ?_⟩
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set ρ := componentRepresentative (underlyingGraph G) L with hρdef
  set π : Fin n × Fin n → Fin n × Fin n := fun T => (ρ T.1, ρ T.2) with hπdef
  set Fc := crossingPairs G F with hFcdef
  set Hb := Fc.image π with hHbdef
  have hρ : ∀ x, (underlyingGraph G).Reachable (ρ x) x ∧ (ρ x ∈ L ↔ x ∈ L) := fun x =>
    componentRepresentative_spec x
  have hFcF : Fc ⊆ F := crossingPairs_subset G F
  have hFc : ∀ T ∈ Fc, T.1 ∈ L ∧ T.2 ∉ L := fun T hT => hF T (hFcF hT)
  have hHbL : ∀ e ∈ Hb, e.1 ∈ L ∧ e.2 ∉ L := fun e he => by
    obtain ⟨T, hT, rfl⟩ := mem_image.mp he
    exact ⟨(hρ T.1).2.mpr (hFc T hT).1, fun h => (hFc T hT).2 ((hρ T.2).2.mp h)⟩
  have hw₀F : ∀ T ∈ F, 0 ≤ w₀ T := fun T hT =>
    (by positivity : (0 : ℝ) ≤ κ * t).trans (hFw T hT).1.le
  have hw₀G : ∀ T ∈ G, 0 ≤ w₀ T := fun T hT => by
    have h := hGw T hT
    nlinarith
  have hcardF : (F.card : ℝ) ≤ n ^ 2 := by
    have h := card_le_univ F
    rw [Fintype.card_prod, Fintype.card_fin] at h
    have h' : ((F.card : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    rw [sq]
    exact h'
  have hS₀ : ∑ T ∈ Fc, w₀ T ≤ F.card * t := by
    calc ∑ T ∈ Fc, w₀ T ≤ ∑ T ∈ F, w₀ T :=
          sum_le_sum_of_subset_of_nonneg hFcF fun T hT _ => hw₀F T hT
      _ ≤ ∑ T ∈ F, t := sum_le_sum fun T hT => (hFw T hT).2
      _ = F.card * t := by rw [sum_const, nsmul_eq_mul]
  have hWb : ∀ e ∈ Hb, κ * t ≤ quotientWeight Fc π w₀ e ∧
      quotientWeight Fc π w₀ e ≤ 2 ^ m * (κ * t) := by
    intro e he
    obtain ⟨T₀, hT₀, rfl⟩ := mem_image.mp he
    constructor
    · refine (hFw T₀ (hFcF hT₀)).1.le.trans ?_
      exact single_le_sum (f := w₀) (fun T hT => hw₀F T (hFcF (mem_filter.mp hT).1))
        (mem_filter.mpr ⟨hT₀, rfl⟩)
    · calc quotientWeight Fc π w₀ (π T₀) ≤ ∑ T ∈ Fc, w₀ T :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun T hT _ => hw₀F T (hFcF hT)
        _ ≤ F.card * t := hS₀
        _ ≤ n ^ 2 * t := mul_le_mul_of_nonneg_right hcardF ht.le
        _ ≤ 2 ^ m * κ * t := mul_le_mul_of_nonneg_right hm ht.le
        _ = 2 ^ m * (κ * t) := by ring
  obtain ⟨wb, hwb, hcount⟩ := hCb n hn (ε / 8) (by positivity) (by linarith) L α β hαβ Hb hHbL
    (κ * t) m (by positivity) (quotientWeight Fc π w₀) hWb
  have hsec : ∀ e ∈ Hb, ∃ T ∈ Fc, π T = e := fun e he => mem_image.mp he
  choose! σ hσ1 hσ2 using hsec
  have hσF : ∀ e ∈ Hb, σ e ∈ F := fun e he => hFcF (hσ1 e he)
  refine ⟨liftedWeight Hb σ wb, liftedWeight_nonneg hwb.1,
    fun T hT => liftedWeight_eq_zero hσF wb hT, fun ν ψ => ?_, ?_⟩
  · set s := twoValued L (α ν) (β ν) with hs
    obtain ⟨hα1, hαK, hβ1, hβK⟩ := hαβ ν
    have hsb : ∀ i, 1 ≤ s i ∧ s i ≤ K := fun i => by
      rw [hs]
      unfold twoValued
      split_ifs
      · exact ⟨hα1, hαK⟩
      · exact ⟨hβ1, hβK⟩
    have hs1 : ∀ i, 1 ≤ s i := fun i => (hsb i).1
    have hsK : ∀ i, s i ^ 2 ≤ K ^ 2 := fun i =>
      pow_le_pow_left₀ (by linarith [(hsb i).1]) (hsb i).2 2
    have hsL : ∀ x, s (ρ x) = s x := fun x => by
      rw [hs]
      simp only [twoValued, (hρ x).2]
    have hGd : DistinctPairs G := fun T hT h => (hG T hT).2 (h ▸ (hG T hT).1)
    set Q := exchangeForm s G w₀ ψ with hQ
    have hQ0 : 0 ≤ Q := exchangeForm_nonneg s hw₀G ψ
    obtain ⟨P, hP⟩ : ∃ P : ℝ, P = C₀ * n / (t / κ) * Q := ⟨_, rfl⟩
    have hP0 : 0 ≤ P := by
      rw [hP]
      positivity
    have hpath : ∀ x y, (underlyingGraph G).Reachable x y → exchangeEnergy s ψ x y ≤ P :=
      fun x y hxy => by
        rw [hP]
        exact exchangeEnergy_le_of_reachable hC₀ hCB hsb hGd (by positivity)
          (fun T hT => by
            rw [div_le_iff₀ hκ]
            linarith [hGw T hT]) hxy ψ
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 32 * K ^ 2 / (ε / 16) * (2 * P) := ⟨_, rfl⟩
    have hR0 : 0 ≤ R := by
      rw [hR]
      positivity
    have hend : ∀ T ∈ Fc,
        exchangeEnergy s ψ (π T).1 (π T).2 ≤
            (1 + ε / 16) ^ 2 * exchangeEnergy s ψ T.1 T.2 + R ∧
          exchangeEnergy s ψ T.1 T.2 ≤
            (1 + ε / 16) ^ 2 * exchangeEnergy s ψ (π T).1 (π T).2 + R := by
      intro T hT
      obtain ⟨h1L, h2L⟩ := hFc T hT
      have hρ1 : ρ T.1 ∈ L := (hρ T.1).2.mpr h1L
      have hρ2 : ρ T.2 ∉ L := fun h => h2L ((hρ T.2).2.mp h)
      have hne1 : T.2 ≠ T.1 := fun h => h2L (h ▸ h1L)
      have hne2 : T.2 ≠ ρ T.1 := fun h => h2L (h ▸ hρ1)
      have hne3 : ρ T.2 ≠ ρ T.1 := fun h => hρ2 (h ▸ hρ1)
      have hne4 : ρ T.2 ≠ T.1 := fun h => hρ2 (h ▸ h1L)
      have hx : exchangeEnergy s ψ T.1 (ρ T.1) ≤ P := by
        rw [exchangeEnergy_comm]
        exact hpath _ _ (hρ T.1).1
      have hy : exchangeEnergy s ψ T.2 (ρ T.2) ≤ P := by
        rw [exchangeEnergy_comm]
        exact hpath _ _ (hρ T.2).1
      have hx' : exchangeEnergy s ψ (ρ T.1) T.1 ≤ P := hpath _ _ (hρ T.1).1
      have hy' : exchangeEnergy s ψ (ρ T.2) T.2 ≤ P := hpath _ _ (hρ T.2).1
      have hζ0 : 0 < ε / 16 := by positivity
      have hζ1 : ε / 16 ≤ 1 := by linarith
      have hc : 0 ≤ 32 * K ^ 2 / (ε / 16) := by positivity
      have a := exchangeEnergy_endpoints_le s hs1 hsK hζ0 hζ1 ψ (x := T.1) (x' := ρ T.1)
        (y := T.2) (y' := ρ T.2) (hsL T.1).symm (hsL T.2).symm hne1 hne2 hne3
      have b := exchangeEnergy_endpoints_le s hs1 hsK hζ0 hζ1 ψ (x := ρ T.1) (x' := T.1)
        (y := ρ T.2) (y' := T.2) (hsL T.1) (hsL T.2) hne3 hne4 hne1
      constructor
      · have h := mul_le_mul_of_nonneg_left (add_le_add hx hy) hc
        show exchangeEnergy s ψ (ρ T.1) (ρ T.2) ≤ _
        rw [hR]
        linarith
      · have h := mul_le_mul_of_nonneg_left (add_le_add hx' hy') hc
        show exchangeEnergy s ψ T.1 T.2 ≤
          (1 + ε / 16) ^ 2 * exchangeEnergy s ψ (ρ T.1) (ρ T.2) + R
        rw [hR]
        linarith
    have hA : exchangeForm s F w₀ ψ =
        ∑ T ∈ connectedPairs G F, w₀ T * exchangeEnergy s ψ T.1 T.2 +
          ∑ T ∈ Fc, w₀ T * exchangeEnergy s ψ T.1 T.2 :=
      (sum_connectedPairs_add_sum_crossingPairs G F _).symm
    have hAin : ∑ T ∈ connectedPairs G F, w₀ T * exchangeEnergy s ψ T.1 T.2 ≤
        F.card * t * P := by
      calc ∑ T ∈ connectedPairs G F, w₀ T * exchangeEnergy s ψ T.1 T.2 ≤
            ∑ T ∈ connectedPairs G F, t * P := sum_le_sum fun T hT => by
              obtain ⟨hTF, hTr⟩ := mem_connectedPairs.mp hT
              exact mul_le_mul (hFw T hTF).2 (hpath _ _ hTr) (exchangeEnergy_nonneg _ _ _ _)
                ht.le
        _ = (connectedPairs G F).card * (t * P) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ F.card * (t * P) := mul_le_mul_of_nonneg_right
            (by exact_mod_cast card_le_card (connectedPairs_subset G F)) (by positivity)
        _ = F.card * t * P := by ring
    have hAin0 : 0 ≤ ∑ T ∈ connectedPairs G F, w₀ T * exchangeEnergy s ψ T.1 T.2 :=
      sum_nonneg fun T hT => mul_nonneg (hw₀F T (connectedPairs_subset G F hT))
        (exchangeEnergy_nonneg _ _ _ _)
    have hAc0 : 0 ≤ ∑ T ∈ Fc, w₀ T * exchangeEnergy s ψ T.1 T.2 :=
      sum_nonneg fun T hT => mul_nonneg (hw₀F T (hFcF hT)) (exchangeEnergy_nonneg _ _ _ _)
    have hB : exchangeForm s Hb (quotientWeight Fc π w₀) ψ =
        ∑ T ∈ Fc, w₀ T * exchangeEnergy s ψ (π T).1 (π T).2 :=
      sum_quotientWeight_mul Fc π w₀ fun e => exchangeEnergy s ψ e.1 e.2
    have hX : 0 ≤ (F.card : ℝ) * t := by positivity
    have hAcB : ∑ T ∈ Fc, w₀ T * exchangeEnergy s ψ T.1 T.2 ≤
        (1 + ε / 16) ^ 2 * exchangeForm s Hb (quotientWeight Fc π w₀) ψ + R * (F.card * t) := by
      have h1 : ∀ T ∈ Fc, w₀ T * exchangeEnergy s ψ T.1 T.2 ≤
          (1 + ε / 16) ^ 2 * (w₀ T * exchangeEnergy s ψ (π T).1 (π T).2) + R * w₀ T :=
        fun T hT => by
          have h := mul_le_mul_of_nonneg_left (hend T hT).2 (hw₀F T (hFcF hT))
          linarith
      have h2 := sum_le_sum h1
      rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h2
      have h3 := mul_le_mul_of_nonneg_left hS₀ hR0
      rw [hB]
      linarith
    have hBAc : exchangeForm s Hb (quotientWeight Fc π w₀) ψ ≤
        (1 + ε / 16) ^ 2 * ∑ T ∈ Fc, w₀ T * exchangeEnergy s ψ T.1 T.2 + R * (F.card * t) := by
      have h1 : ∀ T ∈ Fc, w₀ T * exchangeEnergy s ψ (π T).1 (π T).2 ≤
          (1 + ε / 16) ^ 2 * (w₀ T * exchangeEnergy s ψ T.1 T.2) + R * w₀ T :=
        fun T hT => by
          have h := mul_le_mul_of_nonneg_left (hend T hT).1 (hw₀F T (hFcF hT))
          linarith
      have h2 := sum_le_sum h1
      rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h2
      have h3 := mul_le_mul_of_nonneg_left hS₀ hR0
      rw [hB]
      linarith
    have hS' : ∑ e ∈ Hb, wb e ≤ 2 * (F.card * t) := by
      have h := sum_le_of_simultaneousSparsifier hHbL hwb ν (by linarith)
      rw [sum_quotientWeight] at h
      have hε8 : 1 + ε / 8 ≤ 2 := by linarith
      have hS0 : 0 ≤ ∑ T ∈ Fc, w₀ T := sum_nonneg fun T hT => hw₀F T (hFcF hT)
      nlinarith [mul_le_mul_of_nonneg_right hε8 hS0]
    have hB'1 : (1 - ε / 8) * exchangeForm s Hb (quotientWeight Fc π w₀) ψ ≤
        exchangeForm s Hb wb ψ := (hwb.2.2 ν ψ).1
    have hB'2 : exchangeForm s Hb wb ψ ≤
        (1 + ε / 8) * exchangeForm s Hb (quotientWeight Fc π w₀) ψ := (hwb.2.2 ν ψ).2
    have hA' : exchangeForm s F (liftedWeight Hb σ wb) ψ =
        ∑ e ∈ Hb, wb e * exchangeEnergy s ψ (σ e).1 (σ e).2 :=
      exchangeForm_liftedWeight s hσF wb ψ
    have e2 : exchangeForm s Hb wb ψ = ∑ e ∈ Hb, wb e * exchangeEnergy s ψ e.1 e.2 := rfl
    have hA'1 : exchangeForm s F (liftedWeight Hb σ wb) ψ ≤
        (1 + ε / 16) ^ 2 * exchangeForm s Hb wb ψ + R * (2 * (F.card * t)) := by
      have h1 : ∀ e ∈ Hb, wb e * exchangeEnergy s ψ (σ e).1 (σ e).2 ≤
          (1 + ε / 16) ^ 2 * (wb e * exchangeEnergy s ψ e.1 e.2) + R * wb e := fun e he => by
        have h := (hend (σ e) (hσ1 e he)).2
        rw [hσ2 e he] at h
        have h' := mul_le_mul_of_nonneg_left h (hwb.1 e)
        linarith
      have h2 := sum_le_sum h1
      rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h2
      have h3 := mul_le_mul_of_nonneg_left hS' hR0
      rw [hA', e2]
      linarith
    have hA'2 : exchangeForm s Hb wb ψ ≤
        (1 + ε / 16) ^ 2 * exchangeForm s F (liftedWeight Hb σ wb) ψ +
          R * (2 * (F.card * t)) := by
      have h1 : ∀ e ∈ Hb, wb e * exchangeEnergy s ψ e.1 e.2 ≤
          (1 + ε / 16) ^ 2 * (wb e * exchangeEnergy s ψ (σ e).1 (σ e).2) + R * wb e :=
        fun e he => by
          have h := (hend (σ e) (hσ1 e he)).1
          rw [hσ2 e he] at h
          have h' := mul_le_mul_of_nonneg_left h (hwb.1 e)
          linarith
      have h2 := sum_le_sum h1
      rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h2
      have h3 := mul_le_mul_of_nonneg_left hS' hR0
      rw [hA', e2]
      linarith
    have hupper := band_upper_bound hε hε1 hA hAin0 hAc0 hR0 hX hA'1 hB'2 hBAc
    have hlower := band_lower_bound hε hε1 hA hAin hAc0 hR0 hX hA'2 hB'1 hAcB hAin0
    have ht0 : t ≠ 0 := ht.ne'
    have hκ0 : κ ≠ 0 := hκ.ne'
    have hε0 : ε ≠ 0 := hε.ne'
    have hRX : R * (F.card * t) = 1024 * (K ^ 2 / ε) * (C₀ * n * κ * F.card * Q) := by
      rw [hR, hP]
      field_simp
      ring
    have hY : F.card * t * P = C₀ * n * κ * F.card * Q := by
      rw [hP]
      field_simp
    have hT : 8192 * K ^ 2 * C₀ * n * κ * F.card / ε * Q =
        8192 * (K ^ 2 / ε) * (C₀ * n * κ * F.card * Q) := by ring
    have hM : 1 ≤ K ^ 2 / ε := by
      rw [le_div_iff₀ hε]
      have : 1 ≤ K ^ 2 := one_le_pow₀ hK
      linarith
    have hY0 : 0 ≤ C₀ * n * κ * F.card * Q := by positivity
    have hMY : C₀ * n * κ * F.card * Q ≤ K ^ 2 / ε * (C₀ * n * κ * F.card * Q) :=
      le_mul_of_one_le_left hY0 hM
    have hMY0 : 0 ≤ K ^ 2 / ε * (C₀ * n * κ * F.card * Q) := by positivity
    rw [hT]
    constructor
    · rw [hRX] at hupper
      linarith
    · rw [hRX, hY] at hlower
      linarith
  · have h1 : (supportCard F (liftedWeight Hb σ wb) : ℝ) ≤ supportCard Hb wb := by
      exact_mod_cast supportCard_liftedWeight_le wb
    have hV : vertexSet Hb ⊆ (vertexSet Fc).image ρ := by
      intro x hx
      obtain ⟨e, he, hex⟩ := mem_vertexSet.mp hx
      obtain ⟨T, hT, rfl⟩ := mem_image.mp he
      rcases hex with h | h
      · exact mem_image.mpr ⟨T.1, fst_mem_vertexSet hT, h⟩
      · exact mem_image.mpr ⟨T.2, snd_mem_vertexSet hT, h⟩
    have hV' : ((vertexSet Hb).card : ℝ) ≤ ((vertexSet Fc).image ρ).card := by
      exact_mod_cast card_le_card hV
    have hlog : 0 ≤ Real.log (2 * n) ^ 6 := by
      have h2 : (1 : ℝ) ≤ 2 * n := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have := Real.log_nonneg h2
      positivity
    have e : Cb * (m + 1) * (vertexSet Hb).card * Real.log (2 * n) ^ 6 / (ε / 8) ^ 2 =
        64 * Cb * (m + 1) * (vertexSet Hb).card * Real.log (2 * n) ^ 6 / ε ^ 2 := by
      rw [div_pow, div_div_eq_mul_div]
      ring
    refine h1.trans (hcount.trans ((le_of_eq e).trans ?_))
    have hc : 0 ≤ 64 * Cb * ((m : ℝ) + 1) := by positivity
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV' hc) hlog
    exact div_le_div_of_nonneg_right h2 (sq_nonneg ε)

end B0156
