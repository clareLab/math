module

public import B0199.Moment.Main.FirstMomentLemmas
public import B0199.Moment.Main.LevelFields

@[expose] public section

noncomputable section

namespace B0199.Moment.Main

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Filter Topology

def DetectionMassP : Prop :=
  ∀ (D : Datum) (M : ℕ), ∃ C : ℝ, ∀ᶠ H in atTop,
    ({χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧
      Arith.RegularP D.p (enlargedSet D) (lowFields D) lowIntervals (regConst D).1
        (regConst D).2 H χ ∧
      ¬ DetGood D H (supportSet D.p D.L (enlargedSet D) χ)}.ncard : ℝ) *
      Real.log (Real.log H) ^ M ≤ C * sc D H

def SmallRankDetectionP : Prop :=
  ∀ (D : Datum) (H : ℝ) (χ : PChar D.p D.F D.L), χ ∈ charSample D.p D.L (enlargedSet D) H →
    DetGood D H (supportSet D.p D.L (enlargedSet D) χ) →
    SmallRank D H (supportSet D.p D.L (enlargedSet D) χ)

theorem representativesFinite (hcount : Arith.CocycleCountP) (hfib : Arith.CharacterFibres) :
    RepresentativesFiniteP := fun _ d _ χ =>
  representatives_finite hcount hfib (lattice_stable d) χ _

theorem levelFieldsP (hcount : Arith.CocycleCountP) (hbig : Arith.EnlargedSetSpec) :
    LevelFieldsP := fun _ d m => Kprime_spec d m hcount hbig

theorem regConst_spec (hbig : Arith.EnlargedSetSpec) (hsm : Arith.SupportMomentsP)
    (D : Datum) : IsRegularityConstant D (lowFields D) lowIntervals (regConst D) := by
  apply Classical.epsilon_spec (p := IsRegularityConstant D (lowFields D) lowIntervals)
  have hK : ∀ K ∈ lowFields D, FiniteDimensional D.F K ∧ IsGalois D.F K ∧
      ∀ x : D.L, x ^ D.p = 1 → x ∈ K := by
    intro K hK
    obtain ⟨d, -, rfl⟩ := List.mem_map.1 hK
    exact ⟨(K1_spec d).2.1, (K1_spec d).2.2, fun x hx => roots_mem_K1 d hx⟩
  obtain ⟨C₀, w, hC₀, hw, h, -⟩ := hsm D.p D.F D.L (enlargedSet D) (hbig D).2.1
    (lowFields D) hK lowIntervals 1 one_pos lowIntervals_spec
  exact ⟨(C₀, w), hC₀, hw, h⟩

theorem lowGoodMass_of_detection (hfib : Arith.CharacterFibres) (hbig : Arith.EnlargedSetSpec)
    (hsm : Arith.SupportMomentsP) (hdet : DetectionMassP) (hsr : SmallRankDetectionP) :
    LowGoodMassP := by
  intro D M
  obtain ⟨-, -, hreg⟩ := regConst_spec hbig hsm D
  obtain ⟨C₁, h₁⟩ := hreg M
  obtain ⟨C₂, h₂⟩ := hdet D M
  refine ⟨C₁ + C₂, ?_⟩
  filter_upwards [h₁, h₂, eventually_ge_atTop (Real.exp 1)] with H e₁ e₂ hH
  have hb : 0 ≤ Real.log (Real.log H) ^ M := by
    have h1 : 1 ≤ Real.log H := by
      rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) hH)]
      exact hH
    exact pow_nonneg (Real.log_nonneg h1) M
  have hS := charSample_finite hfib hbig D H
  set X := {χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧
    ¬ Arith.RegularP D.p (enlargedSet D) (lowFields D) lowIntervals (regConst D).1
      (regConst D).2 H χ}
  set Y := {χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧
    Arith.RegularP D.p (enlargedSet D) (lowFields D) lowIntervals (regConst D).1
      (regConst D).2 H χ ∧
    ¬ DetGood D H (supportSet D.p D.L (enlargedSet D) χ)}
  have hsub : {χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ χ ∉ LowGood D H} ⊆ X ∪ Y := by
    rintro χ ⟨hcs, hng⟩
    by_cases h1 : Arith.RegularP D.p (enlargedSet D) (lowFields D) lowIntervals (regConst D).1
        (regConst D).2 H χ
    · by_cases h2 : DetGood D H (supportSet D.p D.L (enlargedSet D) χ)
      · exact absurd ⟨⟨χ, rfl, h1⟩, h2, hsr D H χ hcs h2⟩ hng
      · exact Or.inr ⟨hcs, h1, h2⟩
    · exact Or.inl ⟨hcs, h1⟩
  have hfin : (X ∪ Y).Finite := hS.subset (by
    rintro χ (h | h)
    · exact h.1
    · exact h.1)
  have hc : ({χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ χ ∉ LowGood D H}.ncard : ℝ) ≤
      X.ncard + Y.ncard := by
    have := (Set.ncard_le_ncard hsub hfin).trans (Set.ncard_union_le X Y)
    exact_mod_cast this
  have e₁' : (X.ncard : ℝ) * Real.log (Real.log H) ^ M ≤ C₁ * sc D H := e₁
  calc _ ≤ ((X.ncard : ℝ) + Y.ncard) * Real.log (Real.log H) ^ M :=
        mul_le_mul_of_nonneg_right hc hb
    _ = (X.ncard : ℝ) * Real.log (Real.log H) ^ M + Y.ncard * Real.log (Real.log H) ^ M := by
        ring
    _ ≤ C₁ * sc D H + C₂ * sc D H := by linarith
    _ = (C₁ + C₂) * sc D H := by ring

theorem firstMomentBounds_of_parts (hfib : Arith.CharacterFibres)
    (hbig : Arith.EnlargedSetSpec) (hsm : Arith.SupportMomentsP) (hcount : Arith.CocycleCountP)
    (hfm : FirstMomentP) (hgen : GeneratingColumnsP) (hdet : DetectionMassP)
    (hsr : SmallRankDetectionP) (hreq : RequiredMassP) : FirstMomentBoundsP :=
  firstMomentBounds_of_lemmas hfib hbig hsm (representativesFinite hcount hfib)
    (allowedCountBound) hfm hgen (levelFieldsP hcount hbig)
    (lowGoodMass_of_detection hfib hbig hsm hdet hsr) hreq

end B0199.Moment.Main
