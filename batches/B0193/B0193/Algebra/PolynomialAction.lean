module

public import B0193.Algebra.DenseScalarExtension

public section

namespace B0193

open MvPolynomial MvPowerSeries.WithPiTopology

variable {R σ M : Type} [CommRing R] [TopologicalSpace R]
  [AddCommGroup M] [Module (MvPolynomial σ R) M]
  [TopologicalSpace M] [IsTopologicalAddGroup M]

theorem continuous_polynomial_action
    (hc : Continuous (fun z : R × M => (C z.1 : MvPolynomial σ R) • z.2))
    (hx : ∀ i : σ, Continuous fun x : M => (X i : MvPolynomial σ R) • x)
    (f : MvPolynomial σ R) : Continuous fun x : M => f • x := by
  induction f using MvPolynomial.induction_on with
  | C a => exact hc.comp (continuous_const.prodMk continuous_id)
  | add f g hf hg => simp only [add_smul]; exact hf.add hg
  | mul_X f i hf => simp only [mul_smul]; exact hf.comp (hx i)

theorem continuous_truncated_action [DecidableEq σ]
    (hc : Continuous (fun z : R × M => (C z.1 : MvPolynomial σ R) • z.2))
    (hx : ∀ i : σ, Continuous fun x : M => (X i : MvPolynomial σ R) • x)
    (n : σ →₀ ℕ) :
    Continuous fun z : MvPowerSeries σ R × M => MvPowerSeries.trunc' R n z.1 • z.2 := by
  simp only [MvPowerSeries.trunc', MvPowerSeries.truncFinset_apply, Finset.sum_smul]
  apply continuous_finsetSum
  intro i _
  simp only [monomial_eq, mul_smul]
  exact hc.comp (((continuous_coeff R i).comp continuous_fst).prodMk
    ((continuous_polynomial_action hc hx _).comp continuous_snd))

omit [TopologicalSpace R] [TopologicalSpace M] [IsTopologicalAddGroup M] in
theorem truncation_mod_subgroup [DecidableEq σ] (U : AddSubgroup M)
    (n : σ →₀ ℕ) (hn : ∀ i : σ, ∀ x : M, (X i : MvPolynomial σ R) ^ n i • x ∈ U)
    (f : MvPolynomial σ R) (x : M) :
    f • x - MvPowerSeries.trunc' R n (f : MvPowerSeries σ R) • x ∈ U := by
  let g := f - MvPowerSeries.trunc' R n (f : MvPowerSeries σ R)
  rw [← sub_smul]
  change g • x ∈ U
  rw [g.as_sum, Finset.sum_smul]
  apply U.sum_mem
  intro a ha
  have h : ¬ a ≤ n := by
    intro he
    apply mem_support_iff.mp ha
    simp [g, MvPowerSeries.coeff_trunc', he]
  obtain ⟨i, hi⟩ := not_forall.mp (show ¬ ∀ i, a i ≤ n i from h)
  have he : Finsupp.single i (n i) ≤ a :=
    Finsupp.single_le_iff.mpr (le_of_not_ge hi)
  have hd : (X i : MvPolynomial σ R) ^ n i ∣ monomial a (g.coeff a) := by
    refine ⟨monomial (a - Finsupp.single i (n i)) (g.coeff a), ?_⟩
    rw [← monomial_single_add, add_tsub_cancel_of_le he]
  obtain ⟨b, hb⟩ := hd
  rw [hb, mul_smul]
  exact hn i _

end B0193
