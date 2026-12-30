module

public import B0193.Algebra.PolynomialAction

public section

namespace B0193

open MvPolynomial MvPowerSeries.WithPiTopology

theorem continuous_series_action : Statements.ContinuousSeriesAction := by
  classical
  intro R σ M _ _ _ _ _ _ _ _ _ _ _ _
  constructor
  · rintro ⟨μ, ⟨hc, he⟩, _⟩
    let := μ
    let : ContinuousSMul (MvPowerSeries σ R) M := hc
    refine ⟨?_, ?_, ?_⟩
    · simp only [← he, coe_C]
      exact (continuous_C.comp continuous_fst).smul continuous_snd
    · intro i
      simp only [← he, coe_X]
      exact continuous_const.smul continuous_id
    intro U ho i
    have hs : ({0} : Set (MvPowerSeries σ R)) ×ˢ (Set.univ : Set M) ⊆
        (fun z : MvPowerSeries σ R × M => z.1 • z.2) ⁻¹' (U : Set M) := by
      rintro ⟨r, x⟩ ⟨hr, _⟩
      obtain rfl : r = 0 := hr
      simp
    obtain ⟨A, B, ha, _, hz, hb, h⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ
        (ho.preimage continuous_smul) hs
    have ht := isTopologicallyNilpotent_of_constantCoeff_zero
      (f := (MvPowerSeries.X i : MvPowerSeries σ R)) (by simp)
    obtain ⟨n, hn⟩ := (ht.eventually (ha.mem_nhds (hz (Set.mem_singleton _)))).exists
    refine ⟨n, fun x => ?_⟩
    rw [← he, coe_pow, coe_X]
    exact h (a := (MvPowerSeries.X i ^ n, x)) ⟨hn, hb (Set.mem_univ _)⟩
  · rintro ⟨hc, hx, hn⟩
    apply dense_scalar_extension (MvPolynomial σ R) (MvPowerSeries σ R) M
      coeToMvPowerSeries.ringHom denseRange_toMvPowerSeries
    intro U ho
    choose n hn using hn U ho
    let m := Finsupp.equivFunOnFinite.symm n
    refine ⟨fun z => QuotientAddGroup.mk (MvPowerSeries.trunc' R m z.1 • z.2),
      QuotientAddGroup.continuous_mk.comp (continuous_truncated_action hc hx m), ?_⟩
    intro f x
    apply QuotientAddGroup.eq.mpr
    rw [add_comm, ← sub_eq_add_neg]
    exact truncation_mod_subgroup U m (by simpa [m] using hn) f x

end B0193
