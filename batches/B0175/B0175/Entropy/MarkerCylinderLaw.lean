module

public import B0175.Entropy.MarkerCylinders
public import B0175.Entropy.Variational

@[expose] public section

namespace B0175

open MeasureTheory

instance borelSpace_zmod_discrete (n : ℕ) : BorelSpace (ZMod n) :=
  ⟨borel_eq_top_of_discrete.symm⟩

section Law

variable {p : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ] [Countable Γ] {M : Subgroup Γ}
  (ψ : M →* Multiplicative ℤ) (j : ℕ) {Λ : Type*} [Fintype Λ] {d : ℕ}
  {L : Λ → MarkerClass p → Subgroup Γ} {Y : ∀ i κ, AddSubgroup (L i κ → Fin d → ZMod p)}
  (J : ℕ) (hYc : ∀ i κ, IsClosed (Y i κ : Set (L i κ → Fin d → ZMod p)))
  (hY : ∀ i κ, ∀ l₀ : L i κ, ∀ y ∈ Y i κ, (fun l => y (l₀ * l)) ∈ Y i κ)

omit [Countable Γ] in
theorem finite_patternData {W : Finset Γ} : Finite (PatternData p M j Λ d J W) := by
  have : Finite (Λ → classesBelow (p := p) J → Fin d → ZMod p) := inferInstance
  have : Finite (W → Λ → classesBelow (p := p) J → Fin d → ZMod p) := inferInstance
  infer_instance

theorem measurableSet_haarData_add_mem {W : Finset Γ} (S : Finset (PatternData p M j Λ d J W)) :
    MeasurableSet {q : MarkerParameters p Γ Λ (Fin d → ZMod p) |
      haarData M j J (W := W) q + haarOffset ψ j J ∈ S} := by
  have e : {q : MarkerParameters p Γ Λ (Fin d → ZMod p) |
      haarData M j J (W := W) q + haarOffset ψ j J ∈ S} =
      ⋃ s ∈ S, (haarData M j J (W := W)) ⁻¹' {s - haarOffset ψ j J} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff,
      exists_prop, eq_sub_iff_add_eq]
    exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨s, hs, he⟩ => he ▸ hs⟩
  rw [e]
  exact Finset.measurableSet_biUnion _ fun s _ => measurableSet_haarData_preimage j J _

include hY in
theorem measure_haarData_add_mem {W : Finset Γ} (S : Finset (PatternData p M j Λ d J W))
    (hS : S ⊆ patternImage M j J L Y W) :
    markerParameterHaar M L Y hYc {q | haarData M j J (W := W) q + haarOffset ψ j J ∈ S} =
      (S.card : ENNReal) * ((patternImage M j J L Y W).card : ENNReal)⁻¹ := by
  classical
  have := finite_patternData (p := p) (M := M) j (Λ := Λ) (d := d) J (W := W)
  obtain ⟨hμ, hG, hinv⟩ := (exists_markerParameterHaar (M := M) L Y hYc).choose_spec
  have hb : haarOffset ψ j J ∈ haarData M j J (W := W) ''
      (markerParameterSubgroup M L Y : Set (MarkerParameters p Γ Λ (Fin d → ZMod p))) := by
    rw [image_haarData j J hY]
    exact haarOffset_mem_patternImage ψ j J hY
  have h := measure_preimage_add_mem hG hinv (haarData M j J (W := W))
    (measurableSet_haarData_preimage j J) hb S
  rw [image_haarData j J hY] at h
  set T : Set (PatternData p M j Λ d J W) := ↑(patternImage M j J L Y W) with hT
  have e1 : ∀ inst : DecidablePred fun s => s ∈ T, @Finset.filter _ (fun s => s ∈ T) inst S = S :=
    fun _ => Finset.filter_true_of_mem fun s hs => Finset.mem_coe.mpr (hS hs)
  rw [e1, hT, Nat.card_coe_set_eq, Set.ncard_coe_finset] at h
  exact h

open Classical in
include hY in
theorem sum_abs_cylinder_sub_le (_hL : ∀ i κ, L i κ ≤ M)
    (_hψ : ∀ i κ (m : M), (m : Γ) ∈ L i κ → ψ m = 1) (hJ : J ≤ j) {W : Finset Γ}
    [Fintype (W → Fin (p ^ 2) × (Λ → Fin d → ZMod p))] :
    ∑ π : W → Fin (p ^ 2) × (Λ → Fin d → ZMod p),
      |(((patternImage M j J L Y W).filter fun x => patternFunction ψ j J x = π).card : ℝ) /
          (patternImage M j J L Y W).card -
        ((markerMeasure ψ L Y hYc) {x | ∀ w : W, x w = π w}).toReal| ≤
      2 * ((((patternImage M j J L Y W).filter fun x => ¬ goodData ψ j J x).card : ℝ) /
        (patternImage M j J L Y W).card) := by
  classical
  have := finite_patternData (p := p) (M := M) j (Λ := Λ) (d := d) J (W := W)
  obtain ⟨hμ, hG, hinv⟩ := (exists_markerParameterHaar (M := M) L Y hYc).choose_spec
  set Hm := markerParameterHaar M L Y hYc with hHm
  have : IsProbabilityMeasure Hm := hμ
  set R := patternImage M j J L Y W with hR
  set G := patternFunction (p := p) (W := W) (Λ := Λ) (d := d) ψ j J with hGdef
  have hHmeas : MeasurableSet (markerParameterSubgroup M L Y :
      Set (MarkerParameters p Γ Λ (Fin d → ZMod p))) :=
    (isClosed_markerParameterSubgroup L Y hYc).measurableSet
  have hae := ae_mem_of_measure_eq_one hHmeas hG
  let A : (W → Fin (p ^ 2) × (Λ → Fin d → ZMod p)) →
      Set (MarkerParameters p Γ Λ (Fin d → ZMod p)) :=
    fun π => {q | ∀ w : W, markerMap ψ q w = π w}
  have hAm : ∀ π, MeasurableSet (A π) := fun π =>
    (measurable_markerMap ψ) (measurableSet_cylinder W π)
  have hμA : ∀ π, (markerMeasure ψ L Y hYc) {x | ∀ w : W, x w = π w} = Hm (A π) := fun π =>
    Measure.map_apply (measurable_markerMap ψ) (measurableSet_cylinder W π)
  let Gd : Set (MarkerParameters p Γ Λ (Fin d → ZMod p)) :=
    {q | haarData M j J (W := W) q + haarOffset ψ j J ∈ R.filter fun x => goodData ψ j J x}
  have hGdm : MeasurableSet Gd := measurableSet_haarData_add_mem ψ j J _
  have hmemR : ∀ q ∈ markerParameterSubgroup M L Y,
      haarData M j J (W := W) q + haarOffset ψ j J ∈ R := fun q hq =>
    haarData_add_haarOffset_mem ψ j J hY hq
  have hgood : ∀ π, Hm (A π ∩ Gd) = Hm {q | haarData M j J (W := W) q + haarOffset ψ j J ∈
      R.filter fun x => G x = π ∧ goodData ψ j J x} := by
    intro π
    refine measure_congr (hae.mono fun q hq => ?_)
    have hx := hmemR q hq
    show (q ∈ A π ∧ q ∈ Gd) ↔ _
    simp only [Gd, Set.mem_ofPred_eq, Finset.mem_filter]
    constructor
    · rintro ⟨hA, -, hg⟩
      refine ⟨hx, funext fun w => ?_, hg⟩
      have e := markerMap_eq_patternFunction ψ j J hJ hq w
        ((goodData_haarData_iff ψ j J hJ hq).mp hg w)
      rw [hGdef, ← e]
      exact hA w
    · rintro ⟨-, hπ, hg⟩
      refine ⟨fun w => ?_, hx, hg⟩
      have e := markerMap_eq_patternFunction ψ j J hJ hq w
        ((goodData_haarData_iff ψ j J hJ hq).mp hg w)
      rw [e, ← hπ, hGdef]
  have hbadset : Hm Gdᶜ = Hm {q | haarData M j J (W := W) q + haarOffset ψ j J ∈
      R.filter fun x => ¬ goodData ψ j J x} := by
    refine measure_congr (hae.mono fun q hq => ?_)
    have hx := hmemR q hq
    show q ∉ Gd ↔ _
    simp only [Gd, Set.mem_ofPred_eq, Finset.mem_filter, not_and]
    exact ⟨fun h => ⟨hx, h hx⟩, fun h _ => h.2⟩
  have hunion : ∑ π : W → Fin (p ^ 2) × (Λ → Fin d → ZMod p), Hm (A π \ Gd) = Hm Gdᶜ := by
    have hU : (⋃ π, A π \ Gd) = Gdᶜ := by
      ext q
      simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_compl_iff]
      exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨fun w => markerMap ψ q w, fun w => rfl, h⟩⟩
    rw [← hU, measure_iUnion (fun π π' hππ' => Set.disjoint_left.mpr fun q h1 h2 =>
      hππ' (funext fun w => (h1.1 w).symm.trans (h2.1 w))) fun π => (hAm π).diff hGdm,
      tsum_fintype]
  have hRpos : (0 : ℝ) < R.card := by
    have h0 := haarOffset_mem_patternImage ψ j J (W := W) hY
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, h0⟩)
  have hval : ∀ S ⊆ R, (Hm {q | haarData M j J (W := W) q + haarOffset ψ j J ∈ S}).toReal =
      (S.card : ℝ) / R.card := by
    intro S hS
    rw [measure_haarData_add_mem ψ j J hYc hY S hS, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_eq_mul_inv]
  have hfin : ∀ s, Hm s ≠ ⊤ := fun s => measure_ne_top Hm s
  have hterm : ∀ π, |((R.filter fun x => G x = π).card : ℝ) / R.card -
      ((markerMeasure ψ L Y hYc) {x | ∀ w : W, x w = π w}).toReal| ≤
        ((R.filter fun x => G x = π ∧ ¬ goodData ψ j J x).card : ℝ) / R.card +
          (Hm (A π \ Gd)).toReal := by
    intro π
    rw [hμA, ← measure_inter_add_sdiff (A π) hGdm, ENNReal.toReal_add (hfin _) (hfin _),
      hgood, hval _ (Finset.filter_subset _ _)]
    have hsplit : ((R.filter fun x => G x = π).card : ℝ) =
        (R.filter fun x => G x = π ∧ goodData ψ j J x).card +
          (R.filter fun x => G x = π ∧ ¬ goodData ψ j J x).card := by
      rw [← Finset.filter_filter, ← Finset.filter_filter, ← Nat.cast_add,
        Finset.card_filter_add_card_filter_not]
    rw [hsplit, add_div]
    have h0 : 0 ≤ (Hm (A π \ Gd)).toReal := ENNReal.toReal_nonneg
    have h1 : (0 : ℝ) ≤ ((R.filter fun x => G x = π ∧ ¬ goodData ψ j J x).card : ℝ) / R.card :=
      by positivity
    rw [abs_le]
    constructor <;> linarith
  have hsumc : ∑ π : W → Fin (p ^ 2) × (Λ → Fin d → ZMod p),
      ((R.filter fun x => G x = π ∧ ¬ goodData ψ j J x).card : ℝ) / R.card =
        ((R.filter fun x => ¬ goodData ψ j J x).card : ℝ) / R.card := by
    rw [← Finset.sum_div]
    congr 1
    rw [← Nat.cast_sum]
    congr 1
    rw [Finset.card_eq_sum_card_fiberwise (f := G) (s := R.filter fun x => ¬ goodData ψ j J x)
      (t := Finset.univ) fun _ _ => Finset.mem_univ _]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Finset.filter_filter]
    congr 1
    ext x
    simp only [Finset.mem_filter]
    tauto
  have hsumb : ∑ π : W → Fin (p ^ 2) × (Λ → Fin d → ZMod p), (Hm (A π \ Gd)).toReal =
      ((R.filter fun x => ¬ goodData ψ j J x).card : ℝ) / R.card := by
    rw [← ENNReal.toReal_sum fun π _ => hfin _, hunion, hbadset,
      hval _ (Finset.filter_subset _ _)]
  calc _ ≤ ∑ π : W → Fin (p ^ 2) × (Λ → Fin d → ZMod p),
        (((R.filter fun x => G x = π ∧ ¬ goodData ψ j J x).card : ℝ) / R.card +
          (Hm (A π \ Gd)).toReal) := Finset.sum_le_sum fun π _ => hterm π
    _ = _ := by rw [Finset.sum_add_distrib, hsumc, hsumb]; ring

end Law

end B0175
