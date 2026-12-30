module

public import B0191.Hyperlinear.FamilyProducts

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Filter Topology SoficGroups

namespace UnitaryModel

variable {G : Type} [Group G] {U : UnitaryModel G} {S : Finset G}
  {Q : KazhdanPair.{0,0} G} {δ : ℕ → ℝ} {I : ℕ → Type} [∀ n, Fintype (I n)]
  {X : ∀ n, I n → ComplexMatrix (U.size n)}

theorem family_displacement_tendsto (hδ : Tendsto δ (hyperfilter ℕ) (𝓝 0))
    (h : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ g ∈ S,
      Q.kazhdanConstant * familyDisplacement (X n) (U.unitary n g) ≤ δ n)
    (g : G) (hg : g ∈ S) :
    Tendsto (fun n => familyDisplacement (X n) (U.unitary n g)) (hyperfilter ℕ) (𝓝 0) := by
  have ht := hδ.div_const Q.kazhdanConstant
  rw [zero_div] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [h] with n hn
  exact (le_div_iff₀ Q.positive).mpr ((mul_comm _ _).trans_le (hn g hg))

theorem exists_approximating_family (hδ : Tendsto δ (hyperfilter ℕ) (𝓝 0))
    (h : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), U.HasFamilyApproximation S Q (δ n) n)
    (hx : ∀ n, IsContractiveFamily (X n))
    (hi : ∀ g ∈ S, Tendsto (fun n => familyDisplacement (X n) (U.unitary n g))
      (hyperfilter ℕ) (𝓝 0)) :
    ∃ Y : ∀ n, I n → ComplexMatrix (U.size n),
      (∀ n, IsContractiveFamily (Y n)) ∧
      (∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ g ∈ S,
        Q.kazhdanConstant * familyDisplacement (Y n) (U.unitary n g) ≤ δ n) ∧
      Tendsto (fun n => ‖familyVector (X n) - familyVector (Y n)‖) (hyperfilter ℕ) (𝓝 0) := by
  classical
  let f (n : ℕ) (g : G) := familyDisplacement (X n) (U.unitary n g)
  let b (n : ℕ) := (2 * ∑ g ∈ S, f n g) + δ n
  have ht : Tendsto b (hyperfilter ℕ) (𝓝 0) := by
    simpa [b, f] using ((tendsto_finsetSum S hi).const_mul 2).add hδ
  have he (n) : ∃ Y : I n → ComplexMatrix (U.size n), IsContractiveFamily Y ∧
      (U.HasFamilyApproximation S Q (δ n) n →
        (∀ g ∈ S, Q.kazhdanConstant * familyDisplacement Y (U.unitary n g) ≤ δ n) ∧
        Q.kazhdanConstant * ‖familyVector (X n) - familyVector Y‖ ≤ b n) := by
    by_cases ha : U.HasFamilyApproximation S Q (δ n) n
    · obtain ⟨Y, hy, ⟨g, hg, hb⟩, hu⟩ := ha (I n) (X n) (hx n)
      simp only [familyConjugation_apply] at hb hu
      refine ⟨Y, hy, fun _ => ⟨hu, hb.trans ?_⟩⟩
      have hh : f n g ≤ ∑ a ∈ S, f n a :=
        Finset.single_le_sum (f := f n) (fun _ _ => norm_nonneg _) hg
      exact add_le_add_left (mul_le_mul_of_nonneg_left hh (by norm_num)) _
    exact ⟨X n, hx n, fun hh => (ha hh).elim⟩
  choose Y hy hu using he
  refine ⟨Y, hy, h.mono (fun n hn => (hu n hn).1), ?_⟩
  have hv := ht.div_const Q.kazhdanConstant
  rw [zero_div] at hv
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hv
  filter_upwards [h] with n hn
  exact (le_div_iff₀ Q.positive).mpr ((mul_comm _ _).trans_le (hu n hn).2)

end UnitaryModel

end

end B0191
