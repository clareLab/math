module

public import B0189.Petz.RadiusLower

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder

theorem one_mem_powerTraceValues_edgeless (q : ℝ) :
    (1 : ℝ) ∈ powerTraceValues q (edgeless 1).rel := by
  refine ⟨zero_le_one, 1, 1, fun _ => 1, one_pos, PosDef.one,
    fun _ => ⟨PosSemidef.one, by rw [sub_self]; exact PosSemidef.zero⟩, fun v w h => ?_,
    fun _ => (one_mul _).ge⟩
  exact (h (Fin.ext (by
    have hv := v.isLt
    have hw := w.isLt
    change v.val < 1 at hv
    change w.val < 1 at hw
    omega))).elim

theorem powerTraceValues_disjointUnion (q : ℝ) (G H : Graph) :
    powerTraceValues q (disjointUnion G H).rel = powerTraceValues q (sumRel G H) :=
  powerTraceValues_ofRelation _ _ _

theorem powerTraceValues_strongProduct (q : ℝ) (G H : Graph) :
    powerTraceValues q (strongProduct G H).rel =
      powerTraceValues q (fun x y : Fin G.n × Fin H.n => G.rel x.1 y.1 ∧ H.rel x.2 y.2) :=
  powerTraceValues_ofRelation _ _ _

theorem petzRenyiRadius_mem_asymptoticSpectrum {a : ℝ} (ha : 2 ≤ a) :
    petzRenyiRadius a ∈ asymptoticSpectrum EntanglementAssisted := by
  have ha1 : 1 < a := by linarith
  have hq0 : 0 < (a - 1)⁻¹ := inv_pos.2 (by linarith)
  have hq1 : (a - 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  set q := (a - 1)⁻¹ with hqdef
  have hne : ∀ G : Graph, (powerTraceValues q G.rel).Nonempty := fun G =>
    powerTraceValues_nonempty hq0 G.refl
  rw [asymptoticSpectrum, Set.mem_ofPred_eq]
  refine ⟨?_, fun G H => ?_, fun G H => ?_, fun G H h => ?_⟩
  · rw [petzRenyiRadius_eq_sInf_powerTraceValues ha1]
    exact le_antisymm (csInf_le (powerTraceValues_bddBelow _ _)
      (one_mem_powerTraceValues_edgeless q)) (le_csInf ⟨1, one_mem_powerTraceValues_edgeless q⟩
        fun c hc => one_le_of_mem_powerTraceValues ha1 (G := edgeless 1) one_pos hc)
  · rw [petzRenyiRadius_eq_sInf_powerTraceValues ha1, petzRenyiRadius_eq_sInf_powerTraceValues ha1,
      petzRenyiRadius_eq_sInf_powerTraceValues ha1, powerTraceValues_disjointUnion]
    obtain ⟨a₁, ha₁⟩ := hne G
    obtain ⟨a₂, ha₂⟩ := hne H
    exact le_antisymm
      (csInf_le_add (hne G) (hne H) (powerTraceValues_bddBelow _ _)
        fun x hx y hy => add_mem_powerTraceValues_sumRel hq0 G H hx hy)
      (le_csInf ⟨_, add_mem_powerTraceValues_sumRel hq0 G H ha₁ ha₂⟩
        fun c hc => le_of_mem_powerTraceValues_sumRel hq0 G H hc)
  · rw [petzRenyiRadius_eq_sInf_powerTraceValues ha1, petzRenyiRadius_eq_sInf_powerTraceValues ha1,
      petzRenyiRadius_eq_sInf_powerTraceValues ha1, powerTraceValues_strongProduct]
    obtain ⟨a₁, ha₁⟩ := hne G
    obtain ⟨a₂, ha₂⟩ := hne H
    exact le_antisymm
      (csInf_le_mul (hne G) (hne H) (powerTraceValues_bddBelow _ _)
        (fun _ hx => hx.1) (fun _ hy => hy.1)
        fun x hx y hy => mul_mem_powerTraceValues_prod hx hy)
      (le_csInf ⟨_, mul_mem_powerTraceValues_prod ha₁ ha₂⟩
        fun c hc => le_of_mem_powerTraceValues_prod hq0 G H hc)
  · rw [petzRenyiRadius_eq_sInf_powerTraceValues ha1, petzRenyiRadius_eq_sInf_powerTraceValues ha1]
    exact csInf_le_csInf (powerTraceValues_bddBelow _ _) (hne H)
      (powerTraceValues_subset_of_entanglementAssisted hq0 hq1 h)

theorem petzRenyiRadiusSpectrum : PetzRenyiRadiusSpectrum :=
  fun _ ha => petzRenyiRadius_mem_asymptoticSpectrum ha

end B0189

end
