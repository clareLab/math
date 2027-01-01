module

public import B0198.Moment.Means.ColourCounts
public import B0198.Moment.Means.SeparatingSize
public import B0198.Moment.Means.CompositumDegree
public import B0198.Moment.Means.VertexRows
public import B0198.Arithmetic.NegativeReciprocals

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube NumberField

variable {D : Datum}

open scoped Classical in
theorem compositum_bounds (hbig : Arith.IsEnlargedAll) (hsec : Local.SectionFamilies)
    (hpf : Arith.PrefixFieldBounds) (d : LowDatum D) {k : ℕ} (hk : 7 ≤ k) :
    ∃ (n : ℕ) (ca cb : ℝ), 0 ≤ cb ∧ ∀ (fr : CubeFrame D), fr.d = d → fr.k = k → ∀ Y : ℝ, 1 ≤ Y →
      (∀ i, ∀ p ∈ candidates D fr.k fr.X (fr.prefixRecords i), primeNorm p ≤ Y) →
      ∀ (P : (Fin fr.k → Bool) → Fin fr.k → PrimeIdeal D.F × PrimeIdeal D.F)
        (f : (Fin fr.k → Bool) → Gal(D.L/D.F) → PrefixRing D fr.d.lattice fr.k)
        (Rp : Finset (PrimeIdeal D.F)),
        (∀ ν, PrefixProblem fr.d ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F))) (P ν)
          (fun i => twistDifference fr.d (P ν i).1 (P ν i).2) (f ν)) →
        (∀ ν i, (P ν i).1 ∈ candidates D fr.k fr.X (fr.prefixRecords i) ∧
          (P ν i).2 ∈ candidates D fr.k fr.X (fr.prefixRecords i)) →
        (∀ ν i, (P ν i).1 ∈ Rp ∧ (P ν i).2 ∈ Rp) → Rp.card ≤ 3 * fr.k →
        ∀ [NumberField (prefixCompositum fr P f)],
          Module.finrank ℚ (prefixCompositum fr P f) ≤ n ∧
          Module.finrank D.F (prefixCompositum fr P f) ≤ n ∧
          |(absoluteDiscriminant (prefixCompositum fr P f) : ℝ)| ≤
            Real.exp (ca + cb * (Real.log Y + 1)) := by
  set K₀ := residualField D d.lattice with hK₀
  have : FiniteDimensional D.F K₀ := finiteDimensional_residualField d
  let iK₀ : NumberField K₀ := numberField_intermediateField K₀
  obtain ⟨J₁, -, hJ₁⟩ := hpf D d k hk
  set Bd : ℕ := 2 ^ (k + 2 ^ k * D.n) * Module.finrank D.F K₀
  set r : ℕ := (k + 2 ^ k * D.n) * 2 ^ k
  set w : ℝ := (r : ℝ) * 2 ^ (r - 1) * Module.finrank D.F K₀
  have hw : 0 ≤ w := by positivity
  refine ⟨Module.finrank ℚ D.F * Bd ^ (2 ^ k),
    2 ^ r * Real.log (absoluteDiscriminant K₀) + w * (3 * Module.finrank ℚ D.F * Real.log 2 +
      ∑ p ∈ enlargedSet D, Real.log (primeNorm p)), w * (3 * k), by positivity, ?_⟩
  intro fr hd hkk Y hY hnorm P f Rp hf hcand hRp hRc iT
  subst hd hkk
  have hP : ∀ ν i, (P ν i).1 ∉ enlargedSet D ∧ (P ν i).2 ∉ enlargedSet D := fun ν i =>
    ⟨(hcand ν i).1.1, (hcand ν i).2.1⟩
  have hdeg : ∀ ν, Module.finrank D.F
      (prefixField fr.d (fun i => twistDifference fr.d (P ν i).1 (P ν i).2) (f ν)) ≤ Bd :=
    fun ν => finrank_prefixField_le hbig hsec hpf fr.d hk _ (P ν) (f ν) (hP ν) (hf ν)
  have hdegF : Module.finrank D.F (prefixCompositum fr P f) ≤ Bd ^ (2 ^ fr.k) := by
    refine (finrank_iSup_le _).trans ?_
    calc ∏ ν, Module.finrank D.F
          (prefixField fr.d (fun i => twistDifference fr.d (P ν i).1 (P ν i).2) (f ν))
        ≤ ∏ _ν : Fin fr.k → Bool, Bd := Finset.prod_le_prod fun ν _ => hdeg ν
      _ = Bd ^ (2 ^ fr.k) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin]
  have hfr1 : 1 ≤ Module.finrank ℚ D.F := Module.finrank_pos
  have hdegQ : Module.finrank ℚ (prefixCompositum fr P f) =
      Module.finrank ℚ D.F * Module.finrank D.F (prefixCompositum fr P f) :=
    (Module.finrank_mul_finrank ℚ D.F (prefixCompositum fr P f)).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [hdegQ]
    exact Nat.mul_le_mul_left _ hdegF
  · exact hdegF.trans (Nat.le_mul_of_pos_left _ hfr1)
  set R : Finset (PrimeIdeal D.F) :=
    Rp.filter fun p => ∃ ν i, p = (P ν i).1 ∨ p = (P ν i).2 with hRdef
  have hRsub : R.card ≤ 3 * fr.k := (Finset.card_filter_le _ _).trans hRc
  have hRmem : ∀ ν i, (P ν i).1 ∈ R ∧ (P ν i).2 ∈ R := fun ν i =>
    ⟨Finset.mem_filter.mpr ⟨(hRp ν i).1, ν, i, Or.inl rfl⟩,
      Finset.mem_filter.mpr ⟨(hRp ν i).2, ν, i, Or.inr rfl⟩⟩
  have hRnorm : ∀ p ∈ R, primeNorm p ≤ Y := by
    intro p hp
    obtain ⟨-, ν, i, h | h⟩ := Finset.mem_filter.mp hp
    · exact h ▸ hnorm i _ (hcand ν i).1
    · exact h ▸ hnorm i _ (hcand ν i).2
  have hadm : ∀ ν,
      (∀ i, (2 : 𝓞 D.F) ∉ (P ν i).1.asIdeal ∧ (2 : 𝓞 D.F) ∉ (P ν i).2.asIdeal ∧
        (P ν i).1 ∉ enlargedSet D ∧ (P ν i).2 ∉ enlargedSet D) ∧
      (∀ i, IsLocallyConstant (twistDifference fr.d (P ν i).1 (P ν i).2) ∧
        ∀ g h, twistDifference fr.d (P ν i).1 (P ν i).2 (g * h) =
          twistDifference fr.d (P ν i).1 (P ν i).2 g +
            twistDifference fr.d (P ν i).1 (P ν i).2 h) ∧
      (∀ i (q : PrimeIdeal D.F), q ∉ enlargedSet D → (∀ j, q ≠ (P ν j).1 ∧ q ≠ (P ν j).2) →
        ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F),
          twistDifference fr.d (P ν i).1 (P ν i).2 g = 0) ∧
      PrefixProblem fr.d ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F))) (P ν)
        (fun i => twistDifference fr.d (P ν i).1 (P ν i).2) (f ν) := fun ν =>
    ⟨fun i => ⟨odd_of_not_mem_enlargedSet hbig (hP ν i).1,
      odd_of_not_mem_enlargedSet hbig (hP ν i).2, (hP ν i).1, (hP ν i).2⟩,
      fun i => ⟨isLocallyConstant_twistDifference hsec hbig fr.d (hP ν i).1 (hP ν i).2,
        twistDifference_mul hsec hbig fr.d (hP ν i).1 (hP ν i).2⟩,
      fun i q hq hqP g hg => twistDifference_inertia hsec hbig fr.d (hP ν i).1 (hP ν i).2 hq
        (hqP i).1 (hqP i).2 hg, hf ν⟩
  have hcardι : Fintype.card (Fin fr.k → Bool) ≤ 2 ^ fr.k := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  let iT' : NumberField ↥(⨆ ν, prefixField fr.d
    (fun i => twistDifference fr.d (P ν i).1 (P ν i).2) (f ν) : IntermediateField D.F D.L) := iT
  have hlog : Real.log (absoluteDiscriminant (prefixCompositum fr P f)) ≤
      2 ^ r * Real.log (absoluteDiscriminant K₀) + w *
        (3 * Module.finrank ℚ D.F * Real.log 2 + ∑ p ∈ enlargedSet D, Real.log (primeNorm p) +
          ∑ p ∈ R, (Real.log (primeNorm p) + 1)) :=
    (hJ₁ (Fin fr.k → Bool)
      (fun _ => ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F)))) P
      (fun ν i => twistDifference fr.d (P ν i).1 (P ν i).2) f R hcardι hadm hRmem hRsub).2.2
  have hY0 : 0 < Y := by linarith
  have hsumR : ∑ p ∈ R, (Real.log (primeNorm p) + 1) ≤ 3 * fr.k * (Real.log Y + 1) := by
    have hl : 0 ≤ Real.log Y + 1 := by linarith [Real.log_nonneg hY]
    calc ∑ p ∈ R, (Real.log (primeNorm p) + 1) ≤ ∑ _p ∈ R, (Real.log Y + 1) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have h1 : 1 ≤ primeNorm p := one_le_primeNorm p
          have := Real.log_le_log (by linarith) (hRnorm p hp)
          linarith
      _ = R.card * (Real.log Y + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * fr.k * (Real.log Y + 1) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hRsub) hl
  have hdisc1 := one_le_absoluteDiscriminant (prefixCompositum fr P f)
  rw [abs_of_nonneg (by linarith)]
  calc absoluteDiscriminant (prefixCompositum fr P f)
      = Real.exp (Real.log (absoluteDiscriminant (prefixCompositum fr P f))) :=
        (Real.exp_log (by linarith)).symm
    _ ≤ Real.exp (2 ^ r * Real.log (absoluteDiscriminant K₀) + w *
          (3 * Module.finrank ℚ D.F * Real.log 2 + ∑ p ∈ enlargedSet D, Real.log (primeNorm p)) +
          w * (3 * fr.k) * (Real.log Y + 1)) := by
        refine Real.exp_le_exp.mpr (hlog.trans ?_)
        have h1 := mul_le_mul_of_nonneg_left hsumR hw
        have e1 : w * (3 * Module.finrank ℚ D.F * Real.log 2 +
            ∑ p ∈ enlargedSet D, Real.log (primeNorm p) + ∑ p ∈ R, (Real.log (primeNorm p) + 1)) =
            w * (3 * Module.finrank ℚ D.F * Real.log 2 +
              ∑ p ∈ enlargedSet D, Real.log (primeNorm p)) +
              w * ∑ p ∈ R, (Real.log (primeNorm p) + 1) := by ring
        have e2 : w * (3 * fr.k * (Real.log Y + 1)) = w * (3 * fr.k) * (Real.log Y + 1) := by
          ring
        linarith

end B0198.Moment.Means
