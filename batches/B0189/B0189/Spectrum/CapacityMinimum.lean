module

public import B0189.Spectrum.GraphOrder
public import B0189.Spectrum.RelativeMinimum

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

open GraphClass

variable {R : Graph → Graph → Prop} (hr : R = ClassicalCohomomorphism ∨ R = QuantumCohomomorphism)
include hr

theorem haemers_mem_spectrum :
    fractionalHaemersBound ℂ ∈ asymptoticSpectrum R := by
  rcases hr with rfl | rfl
  · exact quantumSpectrum_subset_classicalSpectrum fractionalHaemersBound_mem_quantumSpectrum
  · exact fractionalHaemersBound_mem_quantumSpectrum

theorem capacityValues_bdd (G : Graph) : BddAbove (capacityValues R G) := by
  have hf := haemers_mem_spectrum hr
  have hs := classicalSpectrum_of_order hr hf
  refine ⟨fractionalHaemersBound ℂ G, ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  have h := independenceNumber_le_spectralPoint hf hs (strongPower G n)
  rw [spectralPoint_strongPower hf] at h
  exact (Real.rpow_le_rpow (by positivity) h (by positivity : 0 ≤ (n : ℝ)⁻¹)).trans_eq
    (Real.pow_rpow_inv_natCast (fractionalHaemersBound_nonneg _ _) hn.ne')

theorem le_independenceNumber_of_code {G : Graph} {m : ℕ} (hm : R (edgeless m) G) :
    m ≤ independenceNumber R G := by
  have hb : BddAbove {n | R (edgeless n) G} := by
    refine ⟨⌈fractionalHaemersBound ℂ G⌉₊, fun n hn => ?_⟩
    have h := fractionalHaemersMonotone _ _ ((monotoneOrder hr).upper _ _ hn)
    rw [fractionalHaemersBound_edgeless] at h
    exact_mod_cast h.trans (Nat.le_ceil _)
  exact le_csSup hb hm

theorem code_le_capacity_pow (G : Graph) (n m : ℕ) (hn : 0 < n)
    (hm : induced R m (graphClass G ^ n)) : (m : ℝ) ≤ shannonCapacity R G ^ n := by
  rw [← class_power] at hm
  have h := (induced_iff (monotoneOrder hr) (edgeless m) (strongPower G n)).mp hm
  let a := independenceNumber R (strongPower G n)
  have he : (a : ℝ) ^ (n : ℝ)⁻¹ ≤ shannonCapacity R G :=
    le_csSup (capacityValues_bdd hr G) ⟨n, hn, rfl⟩
  have hu := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg a) _) he n
  rw [Real.rpow_inv_natCast_pow (Nat.cast_nonneg a) hn.ne'] at hu
  exact le_trans (by exact_mod_cast le_independenceNumber_of_code hr h) hu

theorem capacity_minimum (G : Graph) :
    ∃ ψ ∈ asymptoticSpectrum R, ψ G ≤ shannonCapacity R G := by
  have ho := monotoneOrder hr
  have hs := classicalSpectrum_of_order hr
  have hne : (asymptoticSpectrum R).Nonempty := ⟨_, haemers_mem_spectrum hr⟩
  obtain ⟨ψ, hp, hmin⟩ := (isCompact_asymptoticSpectrum hs).exists_isMinOn hne
    (continuous_apply G).continuousOn
  refine ⟨ψ, hp, ?_⟩
  by_cases hz : 0 < G.n
  · have hu : 1 ≤ shannonCapacity R G := by
      have h : induced R (↑(1 : ℕ)) (graphClass G ^ 1) := by
        rw [pow_one]
        exact induced_of_rel (ho.lower (edgeless 1) G ⟨fun _ => ⟨0, hz⟩,
          fun i j hij => (hij (Subsingleton.elim (α := Fin 1) i j)).elim⟩)
      simpa using code_le_capacity_pow hr G 1 1 one_pos h
    by_cases hc : ∀ i j, G.rel i j
    · have h : ClassicalCohomomorphism G (edgeless 1) :=
        ⟨fun _ => (0 : Fin 1), fun i j hij => (hij (hc i j)).elim⟩
      exact ((hs hp).2.2.2 _ _ h).trans (hp.1.le.trans hu)
    push Not at hc
    obtain ⟨i, j, hij⟩ := hc
    have h₂ : ClassicalCohomomorphism (edgeless 2) G := by
      refine ⟨fun a => if a.val = 0 then i else j, fun a b hab => ?_⟩
      have ha : a.val < 2 := a.isLt
      have hb : b.val < 2 := b.isLt
      have hne : a.val ≠ b.val := fun he => hab (Fin.ext he)
      dsimp only
      split_ifs
      · omega
      · exact hij
      · exact fun h => hij (G.symm _ _ h)
      · omega
    refine SemiringOrder.capacity_comparison (compatible ho) (reflect_naturals ho)
      (induced_of_rel (ho.lower _ _ h₂)) hu (code_le_capacity_pow hr G) ?_
    exact fun f hf => hmin (spectralPoint_of_character f hf)
  · have hc : 0 ≤ shannonCapacity R G := by
      obtain ⟨x, hx⟩ := capacityValues_nonempty R G
      refine le_trans ?_ (le_csSup (capacityValues_bdd hr G) hx)
      obtain ⟨n, _, rfl⟩ := hx
      positivity
    have h := spectralPoint_le_order (hs hp) G
    rw [show G.n = 0 by omega, Nat.cast_zero] at h
    exact h.trans hc

omit hr in
theorem relativeSpectrum : RelativeSpectrum := (relativeSpectrum_of_capacity
  (fun _ hr => capacity_minimum hr)).1

omit hr in
theorem relativeHaemers : RelativeHaemers := (relativeSpectrum_of_capacity
  (fun _ hr => capacity_minimum hr)).2

end B0189

end
