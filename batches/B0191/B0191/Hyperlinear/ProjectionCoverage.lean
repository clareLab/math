module

public import B0191.Hyperlinear.SpectralComparison

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder
open Filter Topology SoficGroups

variable {G : Type} {d : ℕ}

def upperSpectralProjection (x : ComplexMatrix d) : ComplexMatrix d :=
  cfc ((Set.Ici (63 / 64 : ℝ)).indicator 1) x

theorem IsProjectionSequence.projections {E : ComplexMatrix d → ℝ} {r A : ComplexMatrix d}
    {κ α : ℝ} {L : List (ComplexMatrix d)} (h : IsProjectionSequence E r A κ α L) :
    IsProjectionList L := by
  intro p hp
  obtain ⟨l, t, he⟩ := List.append_of_mem hp
  have hh := h.1 l p t he
  exact ⟨hh.1, hh.2.1⟩

theorem IsProjectionSequence.coverage {S : Finset G} {U : G → UnitaryMatrix d}
    {r : ComplexMatrix d} {κ α ε : ℝ} {L : List (ComplexMatrix d)}
    (h : IsProjectionSequence (commutatorEnergy S U) r 0 κ α L)
    (hk : 0 < κ) (hr : star r = r) (hr' : r * r = r)
    (hb : ‖matrixVector (1 - r)‖ ^ 2 ≤ ε)
    (he : (L.map (commutatorEnergy S U)).sum ≤ 34 * α) :
    ‖matrixVector (upperSpectralProjection (resolvent L.sum))‖ ^ 2 ≤
      1024 * Real.sqrt (68 * α + 8 * ε) / κ + 16384 * ε := by
  let R := resolvent L.sum
  have hh : star R = R := (resolvent_posDef h.projections.posSemidef).isHermitian
  have hc : Spectral.IsContraction R := resolvent_contraction h.projections.posSemidef
  have hy : (r * R * r).IsHermitian := by
    change star (r * R * r) = r * R * r
    rw [star_mul, star_mul, hr, hh, mul_assoc]
  obtain ⟨s, hs, hq, hq', hqr, hu, ht⟩ := exists_high_cut S U hr hr' hh
  let q := cfc ((Set.Ici s).indicator 1) (r * R * r)
  have hg := h.2.1 (‖matrixVector q‖ ^ 2 + 1)
  rw [zero_add] at hg
  have hl := hg q hq hq' hqr hu (lt_add_one _)
  have hm : commutatorEnergy S U (r * R * r) ≤ 68 * α + 8 * ε := by
    have hu : commutatorEnergy S U R ≤ 34 * α := (h.projections.energy_resolvent S U).trans he
    linarith only [compression_energy S U hr hr' hh hc, hu, hb]
  refine (spectral_comparison hh hy hs.2).trans (add_le_add ?_ ?_)
  · rw [le_div_iff₀ hk]
    linarith only [hl, ht, Real.sqrt_le_sqrt hm]
  · linarith only [compression_distance hr hr' hh hc, hb]

theorem UnitaryModel.eventually_projection_sequence [Group G] (U : UnitaryModel G)
    (S : Finset G) (hs : 1 ∈ S) (Q : KazhdanPair.{0,0} G) (hq : Q.generators ⊆ S)
    {α : ℝ} (hα : 0 < α) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      let E := commutatorEnergy S (U.unitary n)
      let κ := Q.kazhdanConstant ^ 2 / (4 * S.card)
      ∃ (r : ComplexMatrix (U.size n)) (L : List (ComplexMatrix (U.size n))),
        star r = r ∧ r * r = r ∧ ‖matrixVector (1 - r)‖ ^ 2 ≤ α ∧
        IsProjectionSequence E r 0 κ α L ∧
        (L.map fun p => ‖matrixVector p‖ ^ 2).sum ≤ 17 ∧
        (L.map E).sum ≤ 34 * α ∧
        ‖matrixVector (upperSpectralProjection (resolvent L.sum))‖ ^ 2 ≤
          1024 * Real.sqrt (76 * α) / κ + 16384 * α := by
  have hk := Q.positive
  have hc : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨1, hs⟩
  have hκ : 0 < Q.kazhdanConstant ^ 2 / (4 * S.card) := by positivity
  filter_upwards [U.eventually_improve S hs Q hq hα hα] with n hn
  obtain ⟨r, L, hr, hr', hb, ht, hm, he⟩ := hn.exists_sequence (U.positive n) hκ hα
  refine ⟨r, L, hr, hr', hb, ht, hm, he, ?_⟩
  simpa only [show 68 * α + 8 * α = 76 * α by ring] using ht.coverage hκ hr hr' hb he

end

end B0191
