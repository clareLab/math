module

public import B0116.Statements.Main
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace B0116

open MeasureTheory

noncomputable section

theorem maxCondEntropy_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {θ : α → β} (hθ : Measurable θ) {P Q : β → ℕ} (hP : Measurable P)
    (hQ : Measurable Q) :
    maxCondEntropy (μ.map θ) P Q = maxCondEntropy μ (fun x => P (θ x)) fun x => Q (θ x) := by
  have hS : ∀ S, MeasurableSet S → (μ.map θ).real S = μ.real (θ ⁻¹' S) := fun S hS => by
    rw [measureReal_def, measureReal_def, Measure.map_apply hθ hS]
  have e1 : ∀ R : β → ℕ, Measurable R →
      entropy (μ.map θ) R = entropy μ fun x => R (θ x) := by
    intro R hR
    unfold entropy
    exact tsum_congr fun k => by
      show _ = Real.negMulLog (μ.real (θ ⁻¹' (R ⁻¹' {k}))) / Real.log 2
      rw [hS _ (hR (measurableSet_singleton k))]
  have e2 : jointEntropy (μ.map θ) P Q =
      jointEntropy μ (fun x => P (θ x)) fun x => Q (θ x) := by
    unfold jointEntropy
    exact tsum_congr fun k => by
      show _ = Real.negMulLog (μ.real (θ ⁻¹' {ω | P ω = k.1 ∧ Q ω = k.2})) / Real.log 2
      rw [hS {ω | P ω = k.1 ∧ Q ω = k.2}
        ((hP (measurableSet_singleton k.1)).inter (hQ (measurableSet_singleton k.2)))]
  unfold maxCondEntropy
  rw [e1 P hP, e1 Q hQ, e2]

theorem min_floor_eq_iff {N k : ℕ} (hk : k ≤ N - 1) {y : ℝ} (hy : 0 ≤ y) :
    min ⌊y⌋₊ (N - 1) = k ↔ (k : ℝ) ≤ y ∧ (y < k + 1 ∨ k = N - 1) := by
  have h1 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy
  have h2 : y < ⌊y⌋₊ + 1 := Nat.lt_floor_add_one y
  constructor
  · intro h
    rcases le_total ⌊y⌋₊ (N - 1) with hm | hm
    · rw [min_eq_left hm] at h
      subst h
      exact ⟨h1, Or.inl h2⟩
    · rw [min_eq_right hm] at h
      subst h
      exact ⟨le_trans (by exact_mod_cast hm) h1, Or.inr rfl⟩
  · rintro ⟨hky, hor⟩
    have hk' : k ≤ ⌊y⌋₊ := Nat.le_floor hky
    rcases hor with hlt | heq
    · have hlt' : ⌊y⌋₊ < k + 1 := by
        have h3 : (⌊y⌋₊ : ℝ) < k + 1 := lt_of_le_of_lt h1 hlt
        exact_mod_cast h3
      omega
    · omega

theorem exists_measurable_map_volume_eq_uniformOn (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    ∃ θ : unitInterval → α, Measurable θ ∧
      (volume : Measure unitInterval).map θ = ProbabilityTheory.uniformOn Set.univ := by
  classical
  obtain ⟨N, hNdef⟩ : ∃ N, Fintype.card α = N := ⟨_, rfl⟩
  have hN : 1 ≤ N := by
    rw [← hNdef]
    exact Fintype.card_pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨e, -⟩ : ∃ e : α ≃ Fin N, e = (Fintype.equivFin α).trans (finCongr hNdef) := ⟨_, rfl⟩
  obtain ⟨G, hGdef⟩ : ∃ G : ℕ → α, G = fun m => e.symm ⟨min m (N - 1), by omega⟩ := ⟨_, rfl⟩
  obtain ⟨θ', hθ'def⟩ : ∃ θ' : ℝ → α, θ' = fun y => G ⌊(N : ℝ) * y⌋₊ := ⟨_, rfl⟩
  have hfl : Measurable fun y : ℝ => ⌊(N : ℝ) * y⌋₊ := (measurable_id.const_mul (N : ℝ)).nat_floor
  have hθ' : Measurable θ' := by
    rw [hθ'def]
    exact (measurable_from_nat (f := G)).comp hfl
  have hθ : Measurable fun x : unitInterval => θ' x := hθ'.comp measurable_subtype_coe
  refine ⟨fun x => θ' x, hθ, Measure.ext_of_singleton fun ω => ?_⟩
  rw [Measure.map_apply hθ (measurableSet_singleton ω)]
  have hpre : (fun x : unitInterval => θ' x) ⁻¹' {ω} = Subtype.val ⁻¹' (θ' ⁻¹' {ω}) := rfl
  have hmS : MeasurableSet (θ' ⁻¹' {ω}) := hθ' (measurableSet_singleton ω)
  rw [hpre, unitInterval.measurePreserving_coe.measure_preimage hmS.nullMeasurableSet,
    Measure.restrict_apply hmS, ProbabilityTheory.uniformOn_univ, Measure.count_singleton]
  obtain ⟨k, hkdef⟩ : ∃ k, (e ω : ℕ) = k := ⟨_, rfl⟩
  have hk : k ≤ N - 1 := by
    have := (e ω).isLt
    rw [hkdef] at this
    omega
  have hiff : ∀ y : ℝ, θ' y = ω ↔ min ⌊(N : ℝ) * y⌋₊ (N - 1) = k := by
    intro y
    rw [hθ'def, hGdef]
    simp only [Equiv.symm_apply_eq, Fin.ext_iff, hkdef]
  have hval : volume (θ' ⁻¹' {ω} ∩ unitInterval) = ENNReal.ofReal (1 / N) := by
    rcases Nat.lt_or_ge k (N - 1) with hlt | hge
    · have hset : θ' ⁻¹' {ω} ∩ unitInterval = Set.Ico ((k : ℝ) / N) ((k + 1) / N) := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, unitInterval,
          Set.mem_Icc, Set.mem_Ico, hiff]
        rw [div_le_iff₀ hNr, lt_div_iff₀ hNr]
        have hk1 : (k : ℝ) + 1 ≤ N := by exact_mod_cast (by omega : k + 1 ≤ N)
        constructor
        · rintro ⟨h, hy0, hy1⟩
          rw [min_floor_eq_iff hk (mul_nonneg hNr.le hy0)] at h
          rcases h with ⟨ha, hb | hb⟩
          · exact ⟨by linarith, by linarith⟩
          · omega
        · rintro ⟨ha, hb⟩
          have hy0 : 0 ≤ y := by
            have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
            nlinarith
          refine ⟨?_, hy0, by nlinarith⟩
          rw [min_floor_eq_iff hk (mul_nonneg hNr.le hy0)]
          exact ⟨by linarith, Or.inl (by linarith)⟩
      rw [hset, Real.volume_Ico]
      congr 1
      ring
    · have hkN : k = N - 1 := by omega
      have hcast : (k : ℝ) = N - 1 := by
        rw [hkN, Nat.cast_sub hN, Nat.cast_one]
      have hset : θ' ⁻¹' {ω} ∩ unitInterval = Set.Icc ((k : ℝ) / N) 1 := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, unitInterval,
          Set.mem_Icc, hiff]
        rw [div_le_iff₀ hNr]
        constructor
        · rintro ⟨h, hy0, hy1⟩
          rw [min_floor_eq_iff hk (mul_nonneg hNr.le hy0)] at h
          exact ⟨by linarith [h.1], hy1⟩
        · rintro ⟨ha, hb⟩
          have hy0 : 0 ≤ y := by
            have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
            nlinarith
          refine ⟨?_, hy0, hb⟩
          rw [min_floor_eq_iff hk (mul_nonneg hNr.le hy0)]
          exact ⟨by linarith, Or.inr hkN⟩
      rw [hset, Real.volume_Icc, hcast]
      congr 1
      rw [eq_div_iff hNr.ne', sub_mul, div_mul_cancel₀ _ hNr.ne']
      ring
  rw [hval, ENNReal.ofReal_div_of_pos hNr, ENNReal.ofReal_one, ENNReal.ofReal_natCast, hNdef]

end

end B0116
