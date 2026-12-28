module

public import B0175.Entropy.MarkerPatternLaw

@[expose] public section

namespace B0175

open MeasureTheory

section HaarImage

variable {p : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ] {M : Subgroup Γ}
  (j : ℕ) {Λ : Type*} [Fintype Λ] {d : ℕ}
  {L : Λ → MarkerClass p → Subgroup Γ} (J : ℕ)

theorem toZModPow_natCast_val (r : ZMod (p ^ (2 * j))) :
    PadicInt.toZModPow (2 * j) ((r.val : ℕ) : PadicInt p) = r := by
  rw [map_natCast, ZMod.natCast_zmod_val]

theorem image_haarData {W : Finset Γ} {Y : ∀ i κ, AddSubgroup (L i κ → Fin d → ZMod p)}
    (hY : ∀ i κ, ∀ l₀ : L i κ, ∀ y ∈ Y i κ, (fun l => y (l₀ * l)) ∈ Y i κ) :
    (haarData M j J (W := W) (Λ := Λ) (d := d)) ''
        (markerParameterSubgroup M L Y : Set (MarkerParameters p Γ Λ (Fin d → ZMod p))) =
      (patternImage M j J L Y W : Set (PatternData p M j Λ d J W)) := by
  classical
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [Finset.mem_coe, mem_patternImage_iff]
    intro i κ
    rw [← image_coinduced_eq_cosetPatterns W (hY i κ)]
    exact ⟨q.2 i κ, hq.2 i κ, rfl⟩
  · intro hx
    rw [Finset.mem_coe, mem_patternImage_iff] at hx
    have hval : ∀ i (κ : classesBelow (p := p) J),
        ∃ y ∈ coinduced (L i κ) (Y i κ : Set (L i κ → Fin d → ZMod p)),
          (fun w : W => y w) = fun w => x.2 w i κ := by
      intro i κ
      have h := hx i κ
      rw [← image_coinduced_eq_cosetPatterns W (hY i κ)] at h
      obtain ⟨y, hy, he⟩ := h
      exact ⟨y, hy, he⟩
    choose y hy hyx using hval
    let zq : Γ ⧸ M → PadicInt p := fun a =>
      if h : a ∈ windowBlocks M W then (((x.1 ⟨a, h⟩).val : ℕ) : PadicInt p) else 0
    let yy : Λ → MarkerClass p → Γ → Fin d → ZMod p := fun i κ =>
      if h : κ ∈ classesBelow (p := p) J then y i ⟨κ, h⟩ else 0
    refine ⟨(fun g => zq (g : Γ ⧸ M), yy), ⟨fun g m => ?_, fun i κ => ?_⟩, ?_⟩
    · show zq ((g * m : Γ) : Γ ⧸ M) = zq (g : Γ ⧸ M)
      rw [QuotientGroup.mk_mul_of_mem g m.2]
    · by_cases h : κ ∈ classesBelow (p := p) J
      · show yy i κ ∈ coinducedAddSubgroup (Y i κ)
        simp only [yy, dite_eq_left h]
        exact hy i ⟨κ, h⟩
      · show yy i κ ∈ coinducedAddSubgroup (Y i κ)
        simp only [yy, dite_eq_right h]
        exact zero_mem _
    · refine Prod.ext (funext fun c => ?_) (funext fun w => funext fun i => funext fun κ => ?_)
      · show PadicInt.toZModPow (2 * j) (zq (((c : Γ ⧸ M).out : Γ) : Γ ⧸ M)) = x.1 c
        rw [QuotientGroup.out_eq']
        simp only [zq, dite_eq_left c.2]
        exact toZModPow_natCast_val j _
      · show yy i κ w = x.2 w i κ
        simp only [yy, dite_eq_left κ.2]
        exact congrFun (hyx i κ) w

end HaarImage

end B0175
