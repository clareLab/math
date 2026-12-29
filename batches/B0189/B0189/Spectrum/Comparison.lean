module

public import B0189.Spectrum.Domination
public import B0189.Haemers.RelativeEquality

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

variable {R : Graph → Graph → Prop} {g : Graph → ℝ} {G : Graph}

theorem exists_graph_of_lt_minimum
    (hs : asymptoticSpectrum R ⊆ asymptoticSpectrum ClassicalCohomomorphism)
    (hg : g ∈ asymptoticSpectrum R) (hG : 0 < G.n)
    {r t : ℝ} (hr : 0 ≤ r) (hrt : r < t)
    (hu : ∀ ψ ∈ asymptoticSpectrum R, ψ ≤ g → t < ψ G) :
    ∃ C : Graph, 0 < C.n ∧ ∀ ψ ∈ asymptoticSpectrum R, r * g C < ψ (strongProduct G C) := by
  let K := asymptoticSpectrum R ∩ {ψ : Graph → ℝ | ψ G ≤ t}
  have hc : IsCompact K := (isCompact_asymptoticSpectrum hs).inter_right
    (isClosed_le (continuous_apply G) continuous_const)
  have he : ∀ ψ ∈ K, ¬ ψ ≤ g := fun ψ hψ hle => (hu ψ hψ.1 hle).not_ge hψ.2
  obtain ⟨l, hl⟩ := exists_nat_gt (r / (t - r))
  have hl' : 0 < (l : ℝ) := lt_of_le_of_lt (div_nonneg hr (sub_nonneg.mpr hrt.le)) hl
  have hpos : 0 < l := by exact_mod_cast hl'
  rw [div_lt_iff₀ (sub_pos.mpr hrt)] at hl
  obtain ⟨A, n, hn, hA, hw⟩ := exists_graph_of_compact (hs hg) hc
    (fun _ hψ => hs hψ.1) he (r * (l + 1)) (by positivity)
  let C := disjointUnion A (edgeless (l * n))
  have hC : 0 < C.n := by
    change 0 < Fintype.card (Fin A.n ⊕ Fin (l * n))
    exact Fintype.card_pos_iff.mpr ⟨Sum.inr ⟨0, Nat.mul_pos hpos hn⟩⟩
  have hv (ψ) (hψ : ψ ∈ asymptoticSpectrum R) : ψ C = ψ A + l * (n : ℝ) := by
    unfold C
    rw [hψ.2.1, spectralPoint_edgeless (hs hψ), Nat.cast_mul]
  have hb : r * g C ≤ r * (l + 1) * (n : ℝ) := by
    rw [hv g hg, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hr
  refine ⟨C, hC, fun ψ hψ => ?_⟩
  rw [hψ.2.2.1]
  refine hb.trans_lt ?_
  rcases le_or_gt (ψ G) t with hle | hgt
  · have hh := hw ψ ⟨hψ, hle⟩
    refine hh.trans_le ?_
    have hle' : ψ A ≤ ψ C := by
      rw [hv ψ hψ]
      exact le_add_of_nonneg_right (by positivity)
    exact hle'.trans (le_mul_of_one_le_left (spectralPoint_nonneg (hs hψ) C)
      (one_le_spectralPoint (hs hψ) hG))
  · have hh : r * (l + 1) < ψ G * l := by
      linarith [mul_lt_mul_of_pos_right hgt hl']
    refine (mul_lt_mul_of_pos_right hh (show 0 < (n : ℝ) by positivity)).trans_le ?_
    rw [mul_assoc, hv ψ hψ]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (spectralPoint_nonneg (hs hψ) _))
      (spectralPoint_nonneg (hs hψ) _)

theorem relativeSpectrum_of_minima
    (h : ∀ R, R = ClassicalCohomomorphism ∨ R = QuantumCohomomorphism →
      ∀ g ∈ asymptoticSpectrum R, ∀ G, IsLeast (dominatedValues R g G) (relativeCapacity R g G)) :
    RelativeSpectrum ∧ RelativeHaemers := by
  have hf := fractionalHaemersBound_mem_quantumSpectrum
  have hs := quantumSpectrum_subset_classicalSpectrum
  have hq (G : Graph) : IsLeast
      (dominatedValues QuantumCohomomorphism (fractionalHaemersBound ℂ) G)
      (relativeCapacity ClassicalCohomomorphism (fractionalHaemersBound ℂ) G) := by
    rw [← relativeCapacity_eq_classical G QuantumCohomomorphism (fractionalHaemersBound ℂ)
      (Or.inr rfl) (Or.inl rfl)]
    exact h _ (Or.inr rfl) _ hf G
  refine ⟨⟨h, fun φ hp hle => ?_⟩, fun G => ⟨h _ (Or.inl rfl) _ (hs hf) G,
    hq G, relativeCapacity_eq_classical G⟩⟩
  refine exists_dominated_of_compact hp (isCompact_asymptoticSpectrum hs) hs ?_
  intro G
  obtain ⟨ψ, hψ, _, he⟩ := (hq G).1
  exact ⟨ψ, hψ, he.ge.trans (relativeCapacity_le_spectralPoint hp hp hle G)⟩

end B0189

end
