module

public import B0189.Haemers.Packing
public import B0189.Haemers.Measurement
public import B0189.Spectrum.Order

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix Filter Topology
open scoped ComplexOrder

theorem entanglementAssisted_of_maximallyEntangled {G H : Graph} (h : MaximallyEntangled G H) :
    EntanglementAssisted G H := by
  obtain ⟨d, hd, P, hp⟩ := h
  exact ⟨d, hd, 1, PosDef.one, P, hp⟩

theorem quantumCohomomorphism_of_fourOutcome {G : Graph} {n : ℕ}
    (h : HasFourOutcomeMeasurement (edgeless (n + 1)) G) :
    QuantumCohomomorphism (edgeless n) G := by
  obtain ⟨P, x, ⟨hp, hs, ho⟩, hx, _⟩ := h
  let f := (show Fin (n + 1) from x).succAbove
  have hf : Function.Injective f := Fin.succAbove_right_injective
  refine ⟨6, by decide, fun i => P (f i), ⟨fun i => hs _, fun i => ?_,
    fun i j v w hij hvw => ho _ _ v w (mt (@hf i j) hij) hvw⟩,
    fun i y => (hp (f i) y).1⟩
  exact projection_measurement_mul (P (f i)) (hs _) (hp _) (hx _ (Fin.succAbove_ne _ _))

theorem independenceNumber_eq_of_code {G : Graph} {R : Graph → Graph → Prop} {n : ℕ}
    (h : R (edgeless n) G) (hub : ∀ m, R (edgeless m) G → m ≤ n) :
    independenceNumber R G = n := by
  let S := {m | R (edgeless m) G}
  have hb : BddAbove S := ⟨n, fun m hm => hub m hm⟩
  exact le_antisymm (csSup_le (show S.Nonempty from ⟨n, h⟩) hub) (le_csSup hb h)

theorem independenceNumbers_of_packing {G : Graph} {n : ℕ}
    (h : HasFourOutcomeMeasurement (edgeless (n + 1)) G)
    (hc : ClassicalCohomomorphism G (edgeless (n + 1)))
    (ht : tracialPackingNumber G < ((n + 1 : ℕ) : ℝ)) :
    independenceNumber MaximallyEntangled G = n + 1 ∧
    independenceNumber EntanglementAssisted G = n + 1 ∧
    independenceNumber QuantumCohomomorphism G = n ∧
    independenceNumber CommutingQuantumCohomomorphism G = n := by
  have hq := quantumCohomomorphism_of_fourOutcome h
  obtain ⟨P, _, hP, _⟩ := h
  have hm : MaximallyEntangled (edgeless (n + 1)) G := ⟨6, by decide, P, hP⟩
  have h₁ : ∀ m, EntanglementAssisted (edgeless m) G → m ≤ n + 1 := by
    intro m hstar
    have hs := complementProjectiveRankSpectrum.1
    have hd := quantumSpectrum_subset_classicalSpectrum
      (entanglementAssistedSpectrum_subset_quantumSpectrum hs)
    have hle := (hs.2.2.2 _ _ hstar).trans (hd.2.2.2 _ _ hc)
    rw [spectralPoint_edgeless hd, spectralPoint_edgeless hd] at hle
    exact_mod_cast hle
  have h₂ : ∀ m, CommutingQuantumCohomomorphism (edgeless m) G → m ≤ n := by
    intro m hqc
    have hle : (m : ℝ) ≤ tracialPackingNumber G :=
      le_csSup (tracialPackingValues_bddAbove _) (mem_tracialPackingValues_of_commutingQuantum hqc)
    have hlt : m < n + 1 := by exact_mod_cast hle.trans_lt ht
    exact Nat.le_of_lt_succ hlt
  exact ⟨independenceNumber_eq_of_code hm
      (fun m h' => h₁ m (entanglementAssisted_of_maximallyEntangled h')),
    independenceNumber_eq_of_code (entanglementAssisted_of_maximallyEntangled hm) h₁,
    independenceNumber_eq_of_code hq
      (fun m h' => h₂ m (commutingQuantumCohomomorphism_of_quantum h')),
    independenceNumber_eq_of_code (commutingQuantumCohomomorphism_of_quantum hq) h₂⟩

end B0189

end
