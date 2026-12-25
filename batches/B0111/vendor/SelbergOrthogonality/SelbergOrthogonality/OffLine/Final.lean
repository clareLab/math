module

public import SelbergOrthogonality.OffLine.Density
public import SelbergOrthogonality.FixedPoint.Finish
public import SelbergOrthogonality.Prescription.Range
public import SelbergOrthogonality.Boundary.Large
public import SelbergOrthogonality.Degree

@[expose] public section

namespace Selberg

theorem MainTheorem.mono {P Q : Coeff → Prop} (h : MainTheorem P)
    (hPQ : ∀ d L : ℕ, 5 ≤ d → ∀ a, BaseConclusion d L a → P a → Q a) : MainTheorem Q := by
  intro d hd n S C₀ L₀ hS
  obtain ⟨L₁, hL₁⟩ := h d hd n S C₀ L₀ hS
  refine ⟨L₁, fun L hL => ?_⟩
  obtain ⟨ε, c, hc⟩ := hL₁ L hL
  exact ⟨ε, c, fun i => ⟨(hc i).1, (hc i).2.1, (hc i).2.2.1,
    hPQ d L hd _ (hc i).2.1 (hc i).2.2.2⟩⟩

theorem HasDegree.unique {a : Coeff} (ha : a 1 = 1) {d e : ℝ} (hd : HasDegree a d)
    (he : HasDegree a e) : d = e := by
  obtain ⟨A, m, g, h, rfl⟩ := hd
  obtain ⟨B, n, f, h', rfl⟩ := he
  exact (h.hasDegree ha).unique (h'.hasDegree ha)

theorem sameEntireFE_hasDegree {ι : Type*} {d : ℝ} {F : ι → Coeff} (h : SameEntireFE d F)
    (i : ι) : HasDegree (F i) d := by
  obtain ⟨A, hA, hF⟩ := h
  obtain ⟨g, hg⟩ := hF i
  exact ⟨A, 0, g, hg, hA⟩

theorem density_of_main (h : MainTheorem SignedAt) : DensityTheorem := by
  have hmain : MainTheorem (fun a => ∀ e : ℕ, HasDegree a e → DensityZeros e a) := by
    refine h.mono fun d L hd a hB hS e hdeg => ?_
    obtain ⟨hP, hd₀, ⟨F, hF⟩, _⟩ := hB
    obtain ⟨d', hd', hM⟩ := hS
    have hed : e = d := by exact_mod_cast HasDegree.unique hP.1.1 hdeg hd₀
    have hd'd : d' = d := by exact_mod_cast HasDegree.unique hP.1.1 hd' hd₀
    subst e
    subst d'
    exact hF.densityZeros hP.1 hd (FixedPoint.baseArch_degree d L) hM
  refine ⟨?_, ?_, ?_⟩
  · intro d N hd hN M hM
    obtain ⟨h₁, h₂⟩ := Prescription.rangeConstruction_of_main hmain d N hd hN M hM
    constructor
    · intro hm
      obtain ⟨F, hR, hFE, hF⟩ := h₁ hm
      exact ⟨F, hR, hFE, fun j => hF j d (sameEntireFE_hasDegree hFE j)⟩
    · intro hm
      obtain ⟨F, hR, hFE, hreal, hF⟩ := h₂ hm
      exact ⟨F, hR, hFE, hreal, fun j => hF j d (sameEntireFE_hasDegree hFE j)⟩
  · intro d hd
    obtain ⟨Fp, Fm, h₁, h₂, h₃, hFE, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, hp, hm⟩ :=
      Boundary.large_of_main (extra := fun _ a => ∀ e : ℕ, HasDegree a e → DensityZeros e a)
        (fun _ => hmain) d hd
    exact ⟨Fp, Fm, h₁, h₂, h₃, hFE, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅,
      hp d (sameEntireFE_hasDegree hFE 0), hm d (sameEntireFE_hasDegree hFE 1)⟩
  · intro d N hd hN
    obtain ⟨F, α, h₁, h₂, hFE, h₄, h₅, h₆, h₇, hF⟩ :=
      Boundary.boundary_of_main (extra := fun _ a => ∀ e : ℕ, HasDegree a e → DensityZeros e a)
        (fun _ => hmain) d N hd hN
    exact ⟨F, α, h₁, h₂, hFE, h₄, h₅, h₆, h₇, fun i => hF i d (sameEntireFE_hasDegree hFE i)⟩

end Selberg
