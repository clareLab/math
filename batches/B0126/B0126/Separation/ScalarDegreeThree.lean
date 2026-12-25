module

public import B0126.Split.Main
public import B0073.Separation.Characteristic
public import B0083.Separation.DegreeThree

@[expose] public section

universe u

namespace B0126

open B0073 B0073.Network B0073.Construction
open scoped ENNReal

namespace Network

open Classical

noncomputable section

variable {p k : ℕ} [Fact p.Prime]

abbrev scalarNetwork (p k : ℕ) [Fact p.Prime] : B0073.Network :=
  B0083.Network.degreeReduction
    (splitNetwork (network p k) (2 * exponent p k) (2 * exponent p k))

omit [Fact (Nat.Prime p)] in
theorem two_mul_exponent_pos : 0 < 2 * exponent p k := by
  have := exponent_pos (p := p) (k := k)
  omega

theorem network_loopless (hk : 2 ≤ k) : ∀ e, ((network p k).ends e).1 ≠ ((network p k).ends e).2 :=
  (network_isSimple hk).1

theorem scalarNetwork_isSimple (hk : 2 ≤ k) : (scalarNetwork p k).IsSimple :=
  B0083.Network.degreeReduction_isSimple (splitNetwork_isSimple (network_loopless (p := p) hk))

theorem scalarNetwork_hasLeafTerminals : (scalarNetwork p k).HasLeafTerminals :=
  B0083.Network.degreeReduction_hasLeafTerminals splitNetwork_hasLeafTerminals

theorem two_mul_exponent_lt_card (hk : 2 ≤ k) :
    2 * exponent p k < Fintype.card (network p k).V := by
  have hp := (Fact.out : p.Prime).two_le
  have h1 : 2 * exponent p k < 2 ^ (2 * exponent p k) := Nat.lt_two_pow_self
  have h2 : 2 ^ (2 * exponent p k) ≤ p ^ (2 * exponent p k) := Nat.pow_le_pow_left hp _
  have h3 : fieldOrder p k = p ^ (2 * exponent p k) := by
    rw [fieldOrder, baseOrder, ← pow_mul, mul_comm]
  have h4 : fieldOrder p k ≤ fieldOrder p k ^ k :=
    Nat.le_self_pow (by omega) _
  have h5 := pow_le_card_vertex (p := p) hk
  omega

theorem card_scalarNetwork_le (hk : 2 ≤ k) :
    Fintype.card (scalarNetwork p k).V ≤ 2816 * Fintype.card (network p k).V ^ 12 := by
  set V := Fintype.card (network p k).V
  have hm := two_mul_exponent_lt_card (p := p) hk
  have hE := B0083.Network.card_edge_le (network_isSimple (p := p) hk)
  have hS : Fintype.card (network p k).S ≤ V :=
    Fintype.card_le_of_injective _ (network_hasLeafTerminals (p := p) (k := k)).1
  have hV : 1 ≤ V := by omega
  have h1 := B0083.Network.card_degreeReduction_le
    (splitNetwork_isSimple (k := 2 * exponent p k) (n := 2 * exponent p k)
      (network_loopless (p := p) hk))
  rw [card_splitNetwork_vertex] at h1
  have h2 : V + 2 * exponent p k * Fintype.card (network p k).E +
      2 * (2 * exponent p k) * Fintype.card (network p k).S ≤ 4 * V ^ 3 := by
    have e1 : 2 * exponent p k * Fintype.card (network p k).E ≤ V * V ^ 2 :=
      Nat.mul_le_mul hm.le hE
    have e2 : 2 * (2 * exponent p k) * Fintype.card (network p k).S ≤ 2 * V * V :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm.le) hS
    have e3 : V ≤ V ^ 3 := Nat.le_self_pow (by norm_num) _
    have e4 : 2 * V * V ≤ 2 * V ^ 3 := by
      have : V * V ≤ V ^ 3 := by
        calc V * V = V ^ 2 := (sq V).symm
          _ ≤ V ^ 3 := Nat.pow_le_pow_right hV (by norm_num)
      calc 2 * V * V = 2 * (V * V) := by ring
        _ ≤ 2 * V ^ 3 := Nat.mul_le_mul_left 2 this
    have e5 : V * V ^ 2 = V ^ 3 := by ring
    omega
  calc Fintype.card (scalarNetwork p k).V
      ≤ 11 * (V + 2 * exponent p k * Fintype.card (network p k).E +
          2 * (2 * exponent p k) * Fintype.card (network p k).S) ^ 4 := h1
    _ ≤ 11 * (4 * V ^ 3) ^ 4 := Nat.mul_le_mul_left 11 (Nat.pow_le_pow_left h2 4)
    _ = 2816 * V ^ 12 := by ring

theorem card_le_card_scalarNetwork (hk : 2 ≤ k) :
    Fintype.card (network p k).V ≤ Fintype.card (scalarNetwork p k).V := by
  obtain ⟨d⟩ : Nonempty (Demand p k) := Fintype.card_pos_iff.mp (card_demand_pos hk)
  have hedge := fun v => B0083.Network.exists_edge_of_connected (network_connected hk)
    (network_hasLeafTerminals.2.2.1 d d) v
  exact card_le_card_splitNetwork.trans (B0083.Network.card_le_card_degreeReduction
    (splitNetwork_exists_edge two_mul_exponent_pos hedge))

theorem log_card_scalarNetwork_ge (hk : 2 ≤ k) :
    6 * (k * Real.log k) ≤ Real.log (Fintype.card (scalarNetwork p k).V) := by
  have hV : (0 : ℝ) < Fintype.card (network p k).V := by
    exact_mod_cast B0083.Construction.card_vertex_pos hk
  have h1 := card_le_card_scalarNetwork (p := p) hk
  have h1' : (Fintype.card (network p k).V : ℝ) ≤ Fintype.card (scalarNetwork p k).V := by
    exact_mod_cast h1
  exact (log_card_vertex_ge hk).trans (Real.log_le_log hV h1')

theorem log_card_scalarNetwork_le (hk : 2 ≤ k) :
    Real.log (Fintype.card (scalarNetwork p k).V) ≤
      (186 + 48 * (Real.log p / Real.log 2)) * (k * Real.log k) := by
  have hV0 : 0 < Fintype.card (network p k).V := B0083.Construction.card_vertex_pos hk
  have hV : (0 : ℝ) < Fintype.card (network p k).V := by exact_mod_cast hV0
  have hX : (0 : ℝ) < Fintype.card (scalarNetwork p k).V := by
    have := card_le_card_scalarNetwork (p := p) hk
    exact_mod_cast (by omega : 0 < Fintype.card (scalarNetwork p k).V)
  have h1 : (Fintype.card (scalarNetwork p k).V : ℝ) ≤
      2816 * (Fintype.card (network p k).V : ℝ) ^ 12 := by
    exact_mod_cast card_scalarNetwork_le hk
  have h2 := Real.log_le_log hX h1
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
  push_cast at h2
  have h3 := log_card_vertex_le (p := p) hk
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlk : Real.log 2 ≤ Real.log k := Real.log_le_log (by norm_num) (by exact_mod_cast hk)
  have hκ : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h2816 : Real.log 2816 ≤ 6 * (k * Real.log k) := by
    have h' : Real.log 2816 ≤ Real.log 4096 := Real.log_le_log (by norm_num) (by norm_num)
    have h4096 : Real.log 4096 = 12 * Real.log 2 := by
      rw [show (4096 : ℝ) = 2 ^ 12 by norm_num, Real.log_pow]
      norm_num
    nlinarith
  calc Real.log (Fintype.card (scalarNetwork p k).V)
      ≤ Real.log 2816 + 12 * Real.log (Fintype.card (network p k).V) := h2
    _ ≤ 6 * (k * Real.log k) + 12 * ((15 + 4 * Real.log p / Real.log 2) * (k * Real.log k)) := by
        linarith
    _ = (186 + 48 * (Real.log p / Real.log 2)) * (k * Real.log k) := by ring

theorem scalarNetwork_achievesRate_zmod (hk : 2 ≤ k) :
    (scalarNetwork p k).AchievesRate (ZMod p) 1 1 :=
  achievesRate_degreeReduction_splitNetwork_of_achievesRate (fun _ => rfl)
    (network_achievesRate_charP hk (ZMod p))

theorem scalarNetwork_achievesRate_charP (hk : 2 ≤ k) (K : Type*) [Field K] [CharP K p] :
    (scalarNetwork p k).AchievesRate K 1 1 :=
  (scalarNetwork p k).achievesRate_map (ZMod.castHom (dvd_refl p) K)
    (scalarNetwork_achievesRate_zmod hk)

theorem scalarNetwork_capacity_charP (hk : 2 ≤ k) (K : Type*) [Field K] [CharP K p] :
    (scalarNetwork p k).linearCodingCapacity K = 1 := by
  obtain ⟨d⟩ : Nonempty (Demand p k) := Fintype.card_pos_iff.mp (card_demand_pos hk)
  exact (scalarNetwork p k).linearCodingCapacity_eq_one scalarNetwork_hasLeafTerminals
    (fun _ => rfl) (d, ⟨0, two_mul_exponent_pos⟩) one_pos (scalarNetwork_achievesRate_charP hk K)

theorem le_of_natCast_mul_le {m : ℕ} (hm : 0 < m) {x y : ℝ≥0∞} (h : (m : ℝ≥0∞) * x ≤ m * y) :
    x ≤ y :=
  (ENNReal.mul_le_mul_iff_right (Nat.cast_ne_zero.mpr hm.ne') (ENNReal.natCast_ne_top m)).mp h

theorem scalarNetwork_capacity_charZero (hk : 2 ≤ k) (K : Type u) [Field K] [CharZero K] :
    (scalarNetwork p k).linearCodingCapacity K ≤ ENNReal.ofReal ((3 + 1152 / k) / (k + 3)) :=
  (le_of_natCast_mul_le two_mul_exponent_pos
    (linearCodingCapacity_degreeReduction_splitNetwork_le (fun _ => rfl) two_mul_exponent_pos
      K)).trans (network_capacity_charZero hk K)

theorem scalarNetwork_fractionalFlowRate_le (hk : 2 ≤ k) :
    (scalarNetwork p k).fractionalFlowRate ≤ ENNReal.ofReal ((3 + 1152 / k) / (k + 3)) :=
  (le_of_natCast_mul_le two_mul_exponent_pos
    (fractionalFlowRate_degreeReduction_splitNetwork_le (fun _ => rfl)
      two_mul_exponent_pos)).trans (fractionalFlowRate_le hk)

theorem scalarNetwork_connected (hk : 2 ≤ k) : (scalarNetwork p k).underlyingGraph.Connected := by
  obtain ⟨d⟩ : Nonempty (Demand p k) := Fintype.card_pos_iff.mp (card_demand_pos hk)
  exact B0083.Network.degreeReduction_connected
    (splitNetwork_isSimple (network_loopless (p := p) hk)) splitNetwork_hasLeafTerminals
    (splitNetwork_connected two_mul_exponent_pos (network_connected hk))
    (d, ⟨0, two_mul_exponent_pos⟩)

end

end Network

open Network in
theorem scalar_separation_degree_three : Statements.ScalarSeparationDegreeThree.{u} := by
  intro p hp
  refine ⟨fun k => scalarNetwork p k, fun k hk => ?_⟩
  exact ⟨scalarNetwork_isSimple hk, scalarNetwork_connected hk, fun _ => rfl,
    scalarNetwork_hasLeafTerminals,
    fun v => by
      convert B0083.Network.degreeReduction_degree_le_three splitNetwork_hasLeafTerminals v,
    log_card_scalarNetwork_ge hk, log_card_scalarNetwork_le hk, scalarNetwork_achievesRate_zmod hk,
    fun K _ _ => ⟨scalarNetwork_capacity_charP hk K, scalarNetwork_achievesRate_charP hk K⟩,
    fun K _ _ => scalarNetwork_capacity_charZero hk K, scalarNetwork_fractionalFlowRate_le hk⟩

end B0126
