module

public import B0198.Cohomology.CommonQuadraticSplitting
public import B0198.Cohomology.Compatible
public import B0198.Cohomology.QuadraticExtension
public import B0198.Cohomology.SquareApproximation

public section

namespace B0198.Cohomology

open NumberField IsDedekindDomain

theorem square_of_scaled_square {k : Type} [Field k] {a b t x : k}
    (hb : b ≠ 0) (ht : b = a * t ^ 2) (hx : x ^ 2 = b) : ∃ y : k, y ^ 2 = a := by
  have hn : t ≠ 0 := by
    intro e
    simp [e] at ht
    exact hb ht
  exact ⟨x / t, by rw [div_pow, hx, ht, mul_div_cancel_right₀ _ (pow_ne_zero 2 hn)]⟩

theorem completion_charZero {K : Type} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) : CharZero (p.adicCompletion K) := by
  let i := algebraMap K (p.adicCompletion K)
  exact charZero_of_inj_zero fun n hn =>
    (Nat.cast_eq_zero (R := K)).mp (i.injective (by rwa [map_natCast, map_zero]))

theorem simultaneousLocalSplitting : Statements.SimultaneousLocalSplitting := by
  intro K _ _ r hr c hc hn hf ht hb
  let S : Set (HeightOneSpectrum (𝓞 K)) := Sum.inl ⁻¹' ramificationSet r c
  have fs : S.Finite := hf.preimage Sum.inl_injective.injOn
  have ns : S.Nonempty := by
    obtain ⟨p | v, hw⟩ := hn
    · exact ⟨p, hw⟩
    · exact (ht.2 v hw).elim
  choose a ha split using fun p : S =>
    @commonQuadraticSplitting (p.val.adicCompletion K) _ (completion_charZero p.val)
      (ht.1 p.val p.property)
  obtain ⟨d, hd⟩ := simultaneousSquareclasses K S fs a
  have nd : ¬ ∃ x : K, x ^ 2 = d.val := by
    rintro ⟨x, hx⟩
    let p : S := ⟨_, ns.choose_spec⟩
    obtain ⟨t, et⟩ := hd p
    let i := algebraMap K (p.val.adicCompletion K)
    apply ha p
    exact square_of_scaled_square ((map_ne_zero i).mpr d.ne_zero) et
      ((map_pow i x 2).symm.trans (congrArg i hx))
  obtain ⟨H, ho, hi, nf, u, hu⟩ := quadratic_extension d nd
  let E := IntermediateField.fixedField H
  refine ⟨H, ho, hi, nf, ?_, ?_⟩
  · intro w
    obtain ⟨p, j, hj⟩ := finite_completion_map (K := K) w
    rw [← hj]
    by_cases hp : p ∈ S
    · let q : S := ⟨p, hp⟩
      obtain ⟨t, et⟩ := hd q
      obtain ⟨f, he, hs⟩ := hr.1 p
      apply splitting_of_restriction he hs
      apply split q _ ((r (.inl p)).pull_cocycle hc) (hb (.inl p)) _ j
      let i := algebraMap K (p.adicCompletion K)
      let k := algebraMap E (w.adicCompletion E)
      have e : k u ^ 2 = j (i d.val) := by
        rw [← map_pow, hu]
        exact (DFunLike.congr_fun hj d.val).symm
      exact square_of_scaled_square ((map_ne_zero j).mpr ((map_ne_zero i).mpr d.ne_zero))
        ((congrArg j et).trans (by rw [map_mul, map_pow])) e
    · apply splittingTower K _ _ _ j c
      exact (hr.finite_iff hc p).mp (not_not.mp hp)
  · intro w
    obtain ⟨v, j, hj⟩ := infinite_completion_map (K := K) w
    rw [← hj]
    apply splittingTower K _ _ _ j c
    exact (hr.infinite_iff hc v).mp (not_not.mp (ht.2 v))

end B0198.Cohomology
