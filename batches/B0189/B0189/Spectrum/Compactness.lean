module

public import B0189.Spectrum.RelativeCapacity

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix Filter Topology
open scoped ComplexOrder

variable {R : Graph → Graph → Prop}

theorem isClosed_asymptoticSpectrum (R : Graph → Graph → Prop) :
    IsClosed (asymptoticSpectrum R) := by
  let V := fun G : Graph => fun φ : Graph → ℝ => φ G
  have hc : ∀ G, Continuous (V G) := continuous_apply
  have he : asymptoticSpectrum R =
      {φ | V (edgeless 1) φ = 1} ∩
      ((⋂ G, ⋂ H, {φ | V (disjointUnion G H) φ = V G φ + V H φ}) ∩
      ((⋂ G, ⋂ H, {φ | V (strongProduct G H) φ = V G φ * V H φ}) ∩
      (⋂ G, ⋂ H, ⋂ (_ : R G H), {φ | V G φ ≤ V H φ}))) := by
    ext φ
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, asymptoticSpectrum, V]
  rw [he]
  exact (isClosed_eq (hc _) continuous_const).inter
    ((isClosed_iInter fun G => isClosed_iInter fun H =>
      isClosed_eq (hc _) ((hc G).add (hc H))).inter
    ((isClosed_iInter fun G => isClosed_iInter fun H =>
      isClosed_eq (hc _) ((hc G).mul (hc H))).inter
    (isClosed_iInter fun G => isClosed_iInter fun H => isClosed_iInter fun _ =>
      isClosed_le (hc G) (hc H))))

theorem isCompact_asymptoticSpectrum
    (hs : asymptoticSpectrum R ⊆ asymptoticSpectrum ClassicalCohomomorphism) :
    IsCompact (asymptoticSpectrum R) := by
  have h : IsCompact (Set.univ.pi (fun G : Graph => Set.Icc (0 : ℝ) G.n)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  exact h.of_isClosed_subset (isClosed_asymptoticSpectrum _) fun _ hφ G _ =>
    ⟨spectralPoint_nonneg (hs hφ) _, spectralPoint_le_order (hs hφ) _⟩

theorem isCompact_dominatedValues
    (hs : asymptoticSpectrum R ⊆ asymptoticSpectrum ClassicalCohomomorphism)
    (g : Graph → ℝ) (G : Graph) : IsCompact (dominatedValues R g G) := by
  have hclosed : IsClosed {φ : Graph → ℝ | φ ≤ g} := by
    have he : {φ : Graph → ℝ | φ ≤ g} = ⋂ H, {φ : Graph → ℝ | φ H ≤ g H} := by
      ext φ
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      rfl
    rw [he]
    exact isClosed_iInter fun H => isClosed_le (continuous_apply H) continuous_const
  have he : dominatedValues R g G =
      (fun φ => φ G) '' (asymptoticSpectrum R ∩ {φ : Graph → ℝ | φ ≤ g}) := by
    ext x
    constructor
    · rintro ⟨φ, hφ, hle, rfl⟩
      exact ⟨φ, ⟨hφ, hle⟩, rfl⟩
    · rintro ⟨φ, ⟨hφ, hle⟩, rfl⟩
      exact ⟨φ, hφ, hle, rfl⟩
  rw [he]
  exact ((isCompact_asymptoticSpectrum hs).inter_right hclosed).image (continuous_apply G)

theorem exists_least_dominatedValue
    (hs : asymptoticSpectrum R ⊆ asymptoticSpectrum ClassicalCohomomorphism)
    {g : Graph → ℝ} (hg : g ∈ asymptoticSpectrum R) (G : Graph) :
    ∃ c, IsLeast (dominatedValues R g G) c ∧ relativeCapacity R g G ≤ c := by
  have hne : (dominatedValues R g G).Nonempty := ⟨_, g, hg, le_rfl, rfl⟩
  obtain ⟨c, hc⟩ := (isCompact_dominatedValues hs g G).exists_isLeast hne
  refine ⟨c, hc, ?_⟩
  obtain ⟨φ, hφ, hle, he⟩ := hc.1
  rw [he]
  exact relativeCapacity_le_spectralPoint hφ (hs hφ) hle G

end B0189

end
