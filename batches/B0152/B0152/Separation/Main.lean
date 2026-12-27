module

public import B0152.Separation.Bounds
public import B0152.Gluing.Bound
public import B0152.Gluing.Code
public import B0152.Statements.Main

@[expose] public section

universe u

namespace B0152

open B0073 B0073.Construction Finset Filter Topology

namespace Separation

noncomputable section

theorem log_le_of_le {a b x : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) {k : ℕ} (hk : 2 ≤ k) (hx0 : 0 < x)
    (hx : x ≤ a * (k : ℝ) ^ 2 * (b * (k : ℝ) ^ 6) ^ (2 * k + 5)) :
    Real.log x ≤ (Real.log a / Real.log 2 + 1 + 5 * Real.log b / Real.log 2 + 30) *
      (k * Real.log k) := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlk : Real.log 2 ≤ Real.log k := Real.log_le_log (by norm_num) hkr
  have hla : 0 ≤ Real.log a := Real.log_nonneg ha
  have hlb : 0 ≤ Real.log b := Real.log_nonneg hb
  have h1 : Real.log x ≤
      Real.log a + 2 * Real.log k + (2 * k + 5) * (Real.log b + 6 * Real.log k) := by
    have := Real.log_le_log hx0 hx
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      at this
    push_cast at this
    linarith
  have e1 : Real.log a ≤ Real.log a / Real.log 2 * (k * Real.log k) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    nlinarith [mul_le_mul_of_nonneg_left hlk hla, mul_nonneg hla hl2.le]
  have e2 : 2 * Real.log k ≤ k * Real.log k := by nlinarith
  have e3 : (2 * k + 5) * Real.log b ≤ 5 * Real.log b / Real.log 2 * (k * Real.log k) := by
    have : (2 * (k : ℝ) + 5) * Real.log b ≤ 5 * k * Real.log b := by nlinarith
    refine this.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    nlinarith [mul_le_mul_of_nonneg_left hlk (mul_nonneg (by positivity : (0 : ℝ) ≤ 5 * k) hlb)]
  have e4 : (2 * (k : ℝ) + 5) * (6 * Real.log k) ≤ 30 * (k * Real.log k) := by nlinarith
  nlinarith

variable {P : Finset ℕ} (hprime : ∀ p ∈ P, p.Prime)

variable (P) in
def sizeBase : ℝ := 6 * (2 * P.card + 3) * P.card * ((P.sup id : ℕ) : ℝ) ^ 2

variable (P) in
def sizeConstant : ℝ :=
  Real.log (99 * P.card) / Real.log 2 + 1 + 5 * Real.log (sizeBase P) / Real.log 2 + 30

include hprime in
theorem fieldSum_le {k : ℕ} (hk : 2 ≤ k) :
    fieldSum P k ≤ P.card * ((P.sup id) ^ 2 * k ^ 6) := by
  unfold fieldSum
  calc ∑ p ∈ P, fieldOrder p k ≤ ∑ _p ∈ P, (P.sup id) ^ 2 * k ^ 6 := sum_le_sum fun p hp => by
        have : Fact p.Prime := ⟨hprime p hp⟩
        exact (fieldOrder_le hk).trans (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_left (le_sup (f := id) hp) 2))
    _ = _ := by rw [sum_const, smul_eq_mul]

include hprime in
theorem two_le_sup (hP : P.Nonempty) : 2 ≤ P.sup id := by
  obtain ⟨p, hp⟩ := hP
  exact (hprime p hp).two_le.trans (le_sup (f := id) hp)

theorem log_card_vertex_le (hP : P.Nonempty) {k : ℕ} (hk : 2 ≤ k) :
    Real.log (Fintype.card (data hprime hP hk).Vertex) ≤ sizeConstant P * (k * Real.log k) := by
  have hσ : 1 ≤ P.card := Finset.card_pos.2 hP
  have hs := two_le_sup hprime hP
  have hT : 6 * (2 * P.card + 3) * fieldSum P k ≤
      6 * (2 * P.card + 3) * P.card * (P.sup id) ^ 2 * k ^ 6 := by
    calc 6 * (2 * P.card + 3) * fieldSum P k
        ≤ 6 * (2 * P.card + 3) * (P.card * ((P.sup id) ^ 2 * k ^ 6)) :=
          Nat.mul_le_mul_left _ (fieldSum_le hprime hk)
      _ = _ := by ring
  have hV : Fintype.card (data hprime hP hk).Vertex ≤ 99 * P.card * k ^ 2 *
      (6 * (2 * P.card + 3) * P.card * (P.sup id) ^ 2 * k ^ 6) ^ (2 * k + 5) :=
    (card_vertex_le hprime hP hk).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT _))
  have hV' : (Fintype.card (data hprime hP hk).Vertex : ℝ) ≤
      (99 * P.card) * (k : ℝ) ^ 2 * (sizeBase P * (k : ℝ) ^ 6) ^ (2 * k + 5) := by
    unfold sizeBase
    exact_mod_cast hV
  have ha : (1 : ℝ) ≤ 99 * P.card := by
    have : (1 : ℝ) ≤ P.card := by exact_mod_cast hσ
    linarith
  have hb : (1 : ℝ) ≤ sizeBase P := by
    unfold sizeBase
    have h1 : (1 : ℝ) ≤ P.card := by exact_mod_cast hσ
    have h2 : (2 : ℝ) ≤ ((P.sup id : ℕ) : ℝ) := by exact_mod_cast hs
    have h3 : (1 : ℝ) ≤ ((P.sup id : ℕ) : ℝ) ^ 2 := by nlinarith
    have h4 : (1 : ℝ) ≤ 6 * (2 * P.card + 3) := by nlinarith
    calc (1 : ℝ) ≤ 6 * (2 * P.card + 3) * P.card * 1 := by nlinarith
      _ ≤ _ := by gcongr
  have hx0 : (0 : ℝ) < Fintype.card (data hprime hP hk).Vertex := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨(Sum.inl () : (data hprime hP hk).Vertex)⟩
  exact log_le_of_le ha hb hk hx0 hV'

theorem log_card_vertex_ge (hP : P.Nonempty) {k : ℕ} (hk : 2 ≤ k) :
    6 * (k * Real.log k) ≤ Real.log (Fintype.card (data hprime hP hk).Vertex) := by
  set i := (data hprime hP hk).base
  have : Fact i.1.Prime := ⟨hprime _ i.2⟩
  have hp := (Fact.out : i.1.Prime).one_lt
  have h1 : Fintype.card {v : ((data hprime hP hk).layer i).V // v ≠ (data hprime hP hk).hub i} ≤
      Fintype.card (data hprime hP hk).Vertex :=
    GluingData.card_le_card_vertex i (Nat.succ_pos _)
  have h2 : fieldOrder i.1 k ^ k ≤
      Fintype.card {v : ((data hprime hP hk).layer i).V // v ≠ (data hprime hP hk).hub i} :=
    Layer.pow_le_card_ne_hub hk
  have h3 : ((k : ℝ) ^ 6) ^ k ≤ (Fintype.card (data hprime hP hk).Vertex : ℝ) := by
    have := (Nat.pow_le_pow_left (le_fieldOrder (k := k) hp) k).trans (h2.trans h1)
    exact_mod_cast this
  have hk0 : (0 : ℝ) < k := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have := Real.log_le_log (by positivity) h3
  rw [Real.log_pow, Real.log_pow] at this
  push_cast at this
  linarith

include hprime in
theorem card_le_sup : P.card ≤ P.sup id :=
  calc P.card ≤ (Finset.Icc 1 (P.sup id)).card := Finset.card_le_card fun p hp =>
        Finset.mem_Icc.2 ⟨(hprime p hp).one_lt.le, le_sup (f := id) hp⟩
    _ = P.sup id := by simp

include hprime in
theorem sizeConstant_le (hP : P.Nonempty) :
    sizeConstant P ≤ 61 + 21 * Real.logb 2 ((P.sup id : ℕ) : ℝ) := by
  have hs : (2 : ℝ) ≤ ((P.sup id : ℕ) : ℝ) := by exact_mod_cast two_le_sup hprime hP
  have hc : (P.card : ℝ) ≤ ((P.sup id : ℕ) : ℝ) := by exact_mod_cast card_le_sup hprime
  have hc1 : (1 : ℝ) ≤ P.card := by exact_mod_cast Finset.card_pos.2 hP
  unfold sizeConstant sizeBase
  set m : ℝ := ((P.sup id : ℕ) : ℝ)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm0 : 0 < m := by linarith
  have h1 : Real.log (99 * P.card) ≤ 7 * Real.log 2 + Real.log m := by
    have h : (99 : ℝ) * P.card ≤ 2 ^ 7 * m := by nlinarith
    calc Real.log (99 * P.card) ≤ Real.log (2 ^ 7 * m) := Real.log_le_log (by positivity) h
      _ = 7 * Real.log 2 + Real.log m := by
        rw [Real.log_mul (by positivity) hm0.ne', Real.log_pow]
        push_cast
        ring
  have h2 : 6 * (2 * (P.card : ℝ) + 3) * P.card * m ^ 2 ≤ 24 * m ^ 4 := by
    have ha : 2 * (P.card : ℝ) + 3 ≤ 4 * m := by linarith
    calc 6 * (2 * (P.card : ℝ) + 3) * P.card * m ^ 2 ≤ 6 * (4 * m) * m * m ^ 2 := by gcongr
      _ = 24 * m ^ 4 := by ring
  have h3 : 5 * Real.log (6 * (2 * (P.card : ℝ) + 3) * P.card * m ^ 2) ≤
      23 * Real.log 2 + 20 * Real.log m := by
    have h := Real.log_le_log (by positivity) h2
    have e : Real.log (24 * m ^ 4) = Real.log 24 + 4 * Real.log m := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast
      ring
    have h24 : Real.log ((24 : ℝ) ^ 5) ≤ Real.log ((2 : ℝ) ^ 23) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h24
    push_cast at h24
    linarith
  have e1 : Real.log (99 * P.card) / Real.log 2 ≤ 7 + Real.log m / Real.log 2 := by
    rw [div_le_iff₀ hl2, add_mul, div_mul_cancel₀ _ hl2.ne']
    linarith
  have e2 : 5 * Real.log (6 * (2 * (P.card : ℝ) + 3) * P.card * m ^ 2) / Real.log 2 ≤
      23 + 20 * (Real.log m / Real.log 2) := by
    rw [div_le_iff₀ hl2, add_mul, mul_assoc (20 : ℝ), div_mul_cancel₀ _ hl2.ne']
    linarith
  unfold Real.logb
  linarith

theorem sizeConstant_eq : sizeConstant P = 31 + Real.logb 2 (99 * P.card) +
    5 * Real.logb 2 (6 * (2 * P.card + 3) * P.card * ((P.sup id : ℕ) : ℝ) ^ 2) := by
  unfold sizeConstant sizeBase Real.logb
  ring

theorem exponent_eq_clog {p k : ℕ} (hp : 1 < p) (hk : 2 ≤ k) :
    exponent p k = Nat.clog p (k ^ 3) := by
  have h8 : 2 ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left hk 3
  exact max_eq_right (Nat.clog_pos hp (by omega))

theorem sessionCount_pos {k : ℕ} (hk : 2 ≤ k) : 0 < sessionCount P k := by
  unfold sessionCount
  have := slack_pos (P := P) (k := k)
  exact Nat.mul_pos (by omega) this

theorem ratio_le (hP : P.Nonempty) {k : ℕ} (hk : 2 ≤ k) (σ : (data hprime hP hk).Assignment) :
    (Fintype.card (data hprime hP hk).CoreEdge : ℝ) / ((((k + 4 : ℕ) : ℝ) - 1) *
      (data hprime hP hk).sessions) ≤
        (5 * (P.card : ℝ) - 2 + (1158 / k + 2304 / k ^ 2) * P.card) / (k + 3) := by
  have h := card_coreEdge_le hprime hP hk σ
  have hM : (0 : ℝ) < (data hprime hP hk).sessions := by
    exact_mod_cast sessionCount_pos (P := P) hk
  have hk3 : (0 : ℝ) < k + 3 := by positivity
  have e : (((k + 4 : ℕ) : ℝ) - 1) = k + 3 := by
    push_cast
    ring
  have hs : ((data hprime hP hk).sessions : ℝ) = sessionCount P k := rfl
  rw [e, div_le_div_iff₀ (by positivity) hk3]
  rw [hs] at hM ⊢
  calc (Fintype.card (data hprime hP hk).CoreEdge : ℝ) * (k + 3)
      ≤ sessionCount P k * (5 * (P.card : ℝ) - 2 + (1158 / k + 2304 / k ^ 2) * P.card) * (k + 3) :=
        mul_le_mul_of_nonneg_right h hk3.le
    _ = _ := by ring

include hprime in
theorem exists_network (hP : P.Nonempty) (k : ℕ) (hk : 2 ≤ k) :
    ∃ N : Network, N.IsSimple ∧ N.underlyingGraph.Connected ∧ (∀ e, N.cap e = 1) ∧
      N.HasLeafTerminals ∧
      6 * (k * Real.log k) ≤ Real.log (Fintype.card N.V) ∧
      Real.log (Fintype.card N.V) ≤ sizeConstant P * (k * Real.log k) ∧
      (∀ p ∈ P, ∀ (K : Type u) [Field K] [CharP K p],
        N.linearCodingCapacity K = 1 ∧ N.AchievesRate K (2 * exponent p k) (2 * exponent p k)) ∧
      (∀ (K : Type u) [Field K] [CharZero K],
        N.linearCodingCapacity K ≤
          ENNReal.ofReal ((5 * (P.card : ℝ) - 2 + (1158 / k + 2304 / k ^ 2) * P.card) /
            (k + 3))) ∧
      N.fractionalFlowRate ≤
        ENNReal.ofReal ((5 * (P.card : ℝ) - 2 + (1158 / k + 2304 / k ^ 2) * P.card) / (k + 3)) := by
  obtain ⟨σ, hcyc, hinj⟩ := exists_assignment hprime hP hk
  have hsp := baseDemandOf_injective hprime hP hk
  have hM : 0 < (data hprime hP hk).sessions := sessionCount_pos (P := P) hk
  refine ⟨GluingData.network (data hprime hP hk) σ,
    GluingData.network_isSimple hcyc hsp (by omega),
    GluingData.network_connected σ (fun i v => ?_), fun _ => rfl,
    GluingData.network_hasLeafTerminals σ, log_card_vertex_ge hprime hP hk,
    log_card_vertex_le hprime hP hk, fun p hp K _ _ => ?_, fun K _ _ => ?_, ?_⟩
  · have : Fact i.1.Prime := ⟨hprime _ i.2⟩
    exact Layer.reachable_hub hk v
  · have : Fact p.Prime := ⟨hprime p hp⟩
    have hm : 0 < 2 * exponent p k := by
      have := exponent_pos (p := p) (k := k)
      omega
    have hlayer : ((data hprime hP hk).layer ⟨p, hp⟩).AchievesRate K (2 * exponent p k)
        (2 * exponent p k) := Layer.achievesRate_charP hk K
    have h : (GluingData.network (data hprime hP hk) σ).AchievesRate K (2 * exponent p k)
        (2 * exponent p k) := by
      by_cases hi : (⟨p, hp⟩ : (data hprime hP hk).I) = (data hprime hP hk).base
      · rw [hi] at hlayer
        exact GluingData.achievesRate_base hsp (fun _ => rfl) hlayer
      · exact GluingData.achievesRate_attached hinj ⟨⟨p, hp⟩, hi⟩ (fun _ => rfl) hlayer
    exact ⟨Network.linearCodingCapacity_eq_one _ (GluingData.network_hasLeafTerminals σ)
      (fun _ => rfl) ⟨0, hM⟩ hm h, h⟩
  · exact (GluingData.linearCodingCapacity_le hcyc hsp (by omega) hM K).trans
      (ENNReal.ofReal_le_ofReal (ratio_le hprime hP hk σ))
  · exact (GluingData.fractionalFlowRate_le hcyc hsp (by omega) hM).trans
      (ENNReal.ofReal_le_ofReal (ratio_le hprime hP hk σ))

end

end Separation

open Separation in
theorem prime_characteristics_separation : Statements.PrimeCharacteristicsSeparation.{u} := by
  intro P hP hprime
  have h : ∀ k : ℕ, ∃ N : Network, 2 ≤ k →
      N.IsSimple ∧ N.underlyingGraph.Connected ∧ (∀ e, N.cap e = 1) ∧
      N.HasLeafTerminals ∧
      6 * (k * Real.log k) ≤ Real.log (Fintype.card N.V) ∧
      Real.log (Fintype.card N.V) ≤
        (31 + Real.logb 2 (99 * P.card) +
          5 * Real.logb 2 (6 * (2 * P.card + 3) * P.card * ((P.sup id : ℕ) : ℝ) ^ 2)) *
          (k * Real.log k) ∧
      (∀ p ∈ P, ∀ (K : Type u) [Field K] [CharP K p],
        N.linearCodingCapacity K = 1 ∧
          N.AchievesRate K (2 * Nat.clog p (k ^ 3)) (2 * Nat.clog p (k ^ 3))) ∧
      (∀ (K : Type u) [Field K] [CharZero K],
        N.linearCodingCapacity K ≤
          ENNReal.ofReal ((5 * (P.card : ℝ) - 2 + (1158 / k + 2304 / k ^ 2) * P.card) /
            (k + 3))) ∧
      N.fractionalFlowRate ≤
        ENNReal.ofReal ((5 * (P.card : ℝ) - 2 + (1158 / k + 2304 / k ^ 2) * P.card) / (k + 3)) := by
    intro k
    by_cases hk : 2 ≤ k
    · obtain ⟨N, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := exists_network.{u} hprime hP k hk
      refine ⟨N, fun _ => ⟨h1, h2, h3, h4, h5, h6.trans_eq (by rw [sizeConstant_eq]),
        fun p hp K _ _ => ?_, h8, h9⟩⟩
      rw [← exponent_eq_clog (hprime p hp).one_lt hk]
      exact h7 p hp K
    · exact ⟨BravermanHe.network, fun h => absurd h hk⟩
  choose N hN using h
  exact ⟨N, hN⟩

end B0152
