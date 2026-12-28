module

public import B0175.Entropy.MarkerSurjectivity

@[expose] public section

namespace B0175

section Law

variable {p : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ] {M : Subgroup Γ}
  (ψ : M →* Multiplicative ℤ) (j : ℕ) {Λ : Type*} [Fintype Λ] {d : ℕ}
  {L : Λ → MarkerClass p → Subgroup Γ} (J : ℕ)

variable (M) in
noncomputable def haarData {W : Finset Γ} :
    MarkerParameters p Γ Λ (Fin d → ZMod p) →+ PatternData p M j Λ d J W :=
  AddMonoidHom.mk' (fun q => (fun c => PadicInt.toZModPow (2 * j) (q.1 (c : Γ ⧸ M).out),
      fun w i κ => q.2 i κ w))
    (fun q q' => by
      refine Prod.ext (funext fun c => ?_) rfl
      simp only [Prod.fst_add, Pi.add_apply, map_add])

noncomputable def haarOffset {W : Finset Γ} : PatternData p M j Λ d J W :=
  (fun c => PadicInt.toZModPow (2 * j) (basePhase ψ (c : Γ ⧸ M).out), 0)

theorem toZModPow_phaseOf (m : M) :
    PadicInt.toZModPow (2 * j) (phaseOf (p := p) ψ m) = psiResidue ψ j m := by
  simp [phaseOf, psiResidue]

omit [Fintype Λ] in
theorem toZModPow_markerPhase {W : Finset Γ} {Y : ∀ i κ, AddSubgroup (L i κ → Fin d → ZMod p)}
    {q : MarkerParameters p Γ Λ (Fin d → ZMod p)} (hq : q ∈ markerParameterSubgroup M L Y)
    (w : W) :
    PadicInt.toZModPow (2 * j) (q.1 w + basePhase ψ w) =
      (haarData M j J (W := W) q + haarOffset ψ j J).1 (blockOf M w) +
        psiResidue ψ j (cosetOffset M w) := by
  have hw := out_mul_cosetOffset M (w : Γ)
  have h1 : q.1 w = q.1 (((w : Γ) : Γ ⧸ M).out) := by
    conv_lhs => rw [← hw]
    exact hq.1 _ _
  have h2 : basePhase (p := p) ψ (w : Γ) = basePhase ψ (((w : Γ) : Γ ⧸ M).out) +
      phaseOf ψ (cosetOffset M w) := by
    conv_lhs => rw [← hw]
    exact isPhaseFunction_basePhase ψ _ _
  rw [h1, h2, map_add, map_add, toZModPow_phaseOf, ← add_assoc]
  rfl

theorem markerDigit_eq_of_residue {z : PadicInt p} {r : ZMod (p ^ (2 * j))}
    (hr : PadicInt.toZModPow (2 * j) z = r) (hz : phaseResidue p j z ≠ 0) :
    markerDigit p z = markerDigit p ((r.val : ℕ) : PadicInt p) := by
  have e1 : phaseResidue p j z = r.val := by
    unfold phaseResidue
    rw [hr]
  have e2 : phaseResidue p j ((r.val : ℕ) : PadicInt p) = r.val := by
    rw [phaseResidue_natCast, Nat.mod_eq_of_lt (ZMod.val_lt r)]
  rw [markerDigit_eq hz, markerDigit_eq (show phaseResidue p j ((r.val : ℕ) : PadicInt p) ≠ 0
    by rw [e2, ← e1]; exact hz), e1, e2]

theorem inMarkerClass_iff_of_residue {z : PadicInt p} {r : ZMod (p ^ (2 * j))}
    (hr : PadicInt.toZModPow (2 * j) z = r) {κ : MarkerClass p} (hκ : κ.1.1 < j) :
    InMarkerClass κ z ↔ InMarkerClass κ ((r.val : ℕ) : PadicInt p) := by
  have e1 : phaseResidue p j z = r.val := by
    unfold phaseResidue
    rw [hr]
  have e2 : phaseResidue p j ((r.val : ℕ) : PadicInt p) = r.val := by
    rw [phaseResidue_natCast, Nat.mod_eq_of_lt (ZMod.val_lt r)]
  rw [inMarkerClass_iff_of_le (show κ.1.1 + 1 ≤ j by omega),
    inMarkerClass_iff_of_le (show κ.1.1 + 1 ≤ j by omega), e1, e2]

omit [Fintype Λ] in
theorem markerMap_eq_patternFunction {W : Finset Γ}
    {Y : ∀ i κ, AddSubgroup (L i κ → Fin d → ZMod p)} (hJ : J ≤ j)
    {q : MarkerParameters p Γ Λ (Fin d → ZMod p)} (hq : q ∈ markerParameterSubgroup M L Y)
    (w : W) (hgood : phaseResidue p J (q.1 w + basePhase ψ w) ≠ 0) :
    markerMap ψ q w = patternFunction ψ j J (haarData M j J (W := W) q + haarOffset ψ j J) w := by
  set z := q.1 w + basePhase ψ w with hz
  have hr := toZModPow_markerPhase ψ j J hq w
  rw [← hz] at hr
  set r := (haarData M j J (W := W) q + haarOffset ψ j J).1 (blockOf M w) +
    psiResidue ψ j (cosetOffset M w) with hr_def
  have hzj : phaseResidue p j z ≠ 0 := by
    intro h0
    apply hgood
    rw [← phaseResidue_mod hJ, h0, Nat.zero_mod]
  obtain ⟨κ₀, hκ₀, hκ₀J⟩ := exists_inMarkerClass hgood
  have hκ₀' : InMarkerClass κ₀ ((r.val : ℕ) : PadicInt p) :=
    (inMarkerClass_iff_of_residue j hr (by omega)).1 hκ₀
  have hmem : κ₀ ∈ classesBelow (p := p) J := mem_classesBelow.2 hκ₀J
  refine Prod.ext (Fin.ext ?_) (funext fun i => ?_)
  · exact markerDigit_eq_of_residue j hr hzj
  · simp only [markerMap, patternFunction]
    rw [← hz, ← hr_def, classValue_of_mem hκ₀, classValue_of_mem hκ₀', dite_eq_left hmem]
    simp [haarData, haarOffset]

end Law

end B0175
