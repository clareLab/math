module

public import B0204.Vanishing
public import B0204.Rosati
public import B0198.Densities.Limits

@[expose] public section

noncomputable section

namespace B0204

open B0198.Arithmetic B0198.Twists NumberField Filter Topology

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
  (A : AbelianRealization F L) {𝒜 : RealizationClass}

theorem exists_excess_bound (hG : B0198.Statements.GeneratingClasses)
    (hE : SemisimpleAbelianHypotheses 𝒜) (hA𝒜 : A ∈ 𝒜 F L)
    (hT : IsTotallyRealField A.Endomorphisms) :
    ∃ r : SquareClass F → ℕ, Vanishes Set.univ r ∧ ∀ a f, IsCommutantIdempotent A f →
      componentRank A f a - componentDegree A f ≤ r a := by
  have hA := hE.equivariance F L A hA𝒜
  have hF := hE.faltings F L A hA𝒜
  have hP := hE.polarisation F L A hA𝒜
  have hrs := rosati_eq_self A hP hF (hE.rosatiPositive F L A hA𝒜) hT
  obtain ⟨J, _, ε, hmem, hid, horth, hsum, hfield⟩ := exists_decomposition A hA hF hT.1
  exact ⟨fun a => ∑ j, (componentRank A (ε j) a - componentDegree A (ε j)),
    vanishes_sum _ _ fun j _ => vanishes_component A hG hE hA𝒜 hT.1
      (isCommutantIdempotent_of_mem A hA (hmem j) (hid j)) (weil_endSpan A hP hrs (hmem j))
      (hfield j),
    fun a f hf => excess_le A hA hF hT.1 ε hmem hid horth hsum hfield hG hE hA𝒜 hf a⟩

theorem totallyRealSelmerExcess (hG : B0198.Statements.GeneratingClasses) :
    Statements.TotallyRealSelmerExcess := by
  intro 𝒜 hE F L _ _ _ _ _ k A e U hA hT he hU
  choose r hr hle using fun i => exists_excess_bound (A i) hG hE (hA i) (hT i)
  have hV : Vanishes U fun a => ∑ i, r i a :=
    vanishes_sum _ _ fun i _ => vanishes_of_density hU (hr i)
  refine ⟨vanishes_of_le (fun a => Finset.sum_le_sum fun i _ => hle i a (e i) (he i)) hV,
    vanishes_of_le (fun a => Finset.sum_le_sum fun i _ => ?_) hV, ?_⟩
  · have := finiteDimensional_endomorphisms (A i) (hE.rosatiPositive F L (A i) (hA i))
    rw [← componentRank_one, ← componentDegree_one (A i) (hE.faltings F L (A i) (hA i))]
    exact hle i a 1 ⟨one_mul 1, fun g => by rw [one_mul, mul_one]⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_mass_zero_of_vanishes hU hV)
      tendsto_const_nhds (fun X => mass_mono (fun a ha i f hf => ?_) X)
      (fun X => mass_le_one U _ X)
    have h1 := hle i a f hf
    have h0 : r i a = 0 := Finset.sum_eq_zero_iff.mp ha i (Finset.mem_univ i)
    omega

end B0204
