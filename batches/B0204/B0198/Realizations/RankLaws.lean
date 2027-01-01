module

public import B0198.Realizations.CrossForms

@[expose] public section

noncomputable section

namespace B0198.Twists

open B0198.Arithmetic NumberField

theorem vanishes_zero {F : Type} [Field F] [NumberField F] (U : Set (SquareClass F)) :
    Vanishes U fun _ => 0 := by
  intro h hh
  have : ∀ X, moment U (fun _ => 0) h X = 0 := fun X => by
    simp only [moment, average, Nat.cast_zero, zero_pow hh.ne', finsum_mem_zero, zero_div]
  exact tendsto_const_nhds.congr fun X => (this X).symm

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
  (A : AbelianRealization F L) {𝒜 : RealizationClass}

theorem rankOver_le (hE : AbelianHypotheses 𝒜) (hA : A ∈ 𝒜 F L) (a : SquareClass F) :
    A.rankOver a ≤ Module.finrank ℚ (A.Points a) := by
  have := finiteDimensional_endomorphisms A (hE.rosatiPositive F L A hA)
  rw [AbelianRealization.rankOver, ← Module.finrank_mul_finrank ℚ A.Endomorphisms (A.Points a)]
  exact Nat.le_mul_of_pos_left _ Module.finrank_pos

theorem rankOver_eq (hD : Module.finrank ℚ A.Endomorphisms = 1) (a : SquareClass F) :
    A.rankOver a = Module.finrank ℚ (A.Points a) := by
  rw [AbelianRealization.rankOver, ← Module.finrank_mul_finrank ℚ A.Endomorphisms (A.Points a),
    hD, one_mul]

theorem vanishes_rankOver (hG : Statements.GeneratingClasses) (hE : SemisimpleAbelianHypotheses 𝒜)
    (hA : A ∈ 𝒜 F L) : Vanishes Set.univ fun a => A.rankOver a - 1 := by
  have hK := hE.kummerDescent F L A hA
  by_cases hd : A.dimension = 0
  · refine vanishes_of_le (s := fun _ => 0) (fun a => ?_) (vanishes_zero _)
    have := rankOver_le A hE.toAbelianHypotheses hA a
    rw [finrank_points_of_dimension A hK hd a] at this
    omega
  have hH := cross_hypotheses A hE hA hd
  have hD := finiteDimensional_endomorphisms A (hE.rosatiPositive F L A hA)
  refine vanishes_of_generating hG hH _ (fun a ha => ?_) (fun a => ?_)
  · have := hE.mordellWeil F L A hA a
    have : Module.Finite A.Endomorphisms (A.Points a) :=
      Module.Finite.of_restrictScalars_finite ℚ A.Endomorphisms (A.Points a)
    let b := Module.finBasis A.Endomorphisms (A.Points a)
    have h2 : 2 ≤ Module.finrank A.Endomorphisms (A.Points a) := by
      unfold AbelianRealization.rankOver at ha
      omega
    let i0 : Fin (Module.finrank A.Endomorphisms (A.Points a)) := ⟨0, by omega⟩
    let i1 : Fin (Module.finrank A.Endomorphisms (A.Points a)) := ⟨1, by omega⟩
    have hinj : Function.Injective ![i0, i1] := by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> simp_all [i0, i1, Fin.ext_iff]
    have hli : LinearIndependent A.Endomorphisms ![b i0, b i1] := by
      convert b.linearIndependent.comp _ hinj using 1
      funext j
      fin_cases j <;> rfl
    exact isGenerating_of_points A (hE.equivariance F L A hA) (hE.faltings F L A hA) hK a _ _ hli
  · have := selmer_finiteDimensional hG hH a
    obtain ⟨hfin, hle⟩ := selmerRank_le_pair A.rep A.badPrimes A.localKummer a
    have h1 := finrank_points_le A hK (hE.mordellWeil F L A hA) a
    have h2 := rankOver_le A hE.toAbelianHypotheses hA a
    unfold AbelianRealization.selmerCorank at h1
    omega

theorem vanishes_selmerCorank (hG : Statements.GeneratingClasses)
    (hE : SemisimpleAbelianHypotheses 𝒜)
    (hA : A ∈ 𝒜 F L) (hD : Module.finrank ℚ A.Endomorphisms = 1) :
    Vanishes Set.univ fun a => A.selmerCorank a - 1 := by
  by_cases hd : A.dimension = 0
  · refine vanishes_of_le (s := fun _ => 0) (fun a => ?_) (vanishes_zero _)
    rw [selmerCorank_of_dimension A hd a]
  have hH := cross_hypotheses A hE hA hd
  refine vanishes_of_generating hG hH _ (fun a ha => ?_) (fun a => ?_)
  · have := selmer_finiteDimensional hG hH a
    obtain ⟨hfin, -⟩ := selmerRank_le_pair A.rep A.badPrimes A.localKummer a
    let b := Module.finBasis ℚ_[2] (selmer L A.rep A.badPrimes A.localKummer a)
    have h2 : 2 ≤ Module.finrank ℚ_[2] (selmer L A.rep A.badPrimes A.localKummer a) := by
      unfold AbelianRealization.selmerCorank selmerRank at ha
      omega
    let i0 : Fin (Module.finrank ℚ_[2] (selmer L A.rep A.badPrimes A.localKummer a)) :=
      ⟨0, by omega⟩
    let i1 : Fin (Module.finrank ℚ_[2] (selmer L A.rep A.badPrimes A.localKummer a)) :=
      ⟨1, by omega⟩
    have hinj : Function.Injective ![i0, i1] := by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> simp_all [i0, i1, Fin.ext_iff]
    obtain ⟨z1, hz1⟩ := Submodule.Quotient.mk_surjective _ (b i0).1
    obtain ⟨z2, hz2⟩ := Submodule.Quotient.mk_surjective _ (b i1).1
    have hli : LinearIndependent ℚ_[2] ![(Submodule.Quotient.mk z1 :
        H1 (twist A.rep (quadraticCharacter L a))), Submodule.Quotient.mk z2] := by
      have := (b.linearIndependent.comp _ hinj).map' _
        (Submodule.ker_subtype (selmer L A.rep A.badPrimes A.localKummer a))
      convert this using 1
      funext j
      fin_cases j
      · exact hz1
      · exact hz2
    exact isGenerating_of_classes A (hE.faltings F L A hA) hD a z1 z2 (hz1 ▸ (b i0).2)
      (hz2 ▸ (b i1).2) hli
  · have := selmer_finiteDimensional hG hH a
    obtain ⟨hfin, hle⟩ := selmerRank_le_pair A.rep A.badPrimes A.localKummer a
    unfold AbelianRealization.selmerCorank
    omega

end B0198.Twists
