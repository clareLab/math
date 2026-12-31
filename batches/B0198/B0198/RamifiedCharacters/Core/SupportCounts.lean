module

public import B0198.RamifiedCharacters.Core.SupportRegularity
public import Mathlib.NumberTheory.NumberField.Ideal.Asymptotics
public import Mathlib.Algebra.BigOperators.Associated

public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField Filter Topology

variable {F : Type} [Field F] [NumberField F]

theorem one_le_primeNorm (p : PrimeIdeal F) : 1 ≤ primeNorm p := by
  unfold primeNorm
  have h : Ideal.absNorm p.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact p.ne_bot
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr h

theorem mem_of_dvd_prod {U : Finset (PrimeIdeal F)} {r : PrimeIdeal F}
    (h : r.asIdeal ∣ ∏ q ∈ U, q.asIdeal) : r ∈ U := by
  obtain ⟨q, hq, hd⟩ := (Prime.dvd_finsetProd_iff r.prime _).mp h
  have e : r = q := IsDedekindDomain.HeightOneSpectrum.ext
    (q.isMaximal.eq_of_le r.isPrime.ne_top (Ideal.le_of_dvd hd)).symm
  rw [e]
  exact hq

theorem prod_asIdeal_injective :
    Function.Injective (fun U : Finset (PrimeIdeal F) => ∏ q ∈ U, q.asIdeal) := by
  intro U U' h
  have h' : ∏ q ∈ U, q.asIdeal = ∏ q ∈ U', q.asIdeal := h
  ext r
  constructor
  · intro hr
    exact mem_of_dvd_prod ((Finset.dvd_prod_of_mem _ hr).trans (dvd_of_eq h'))
  · intro hr
    exact mem_of_dvd_prod ((Finset.dvd_prod_of_mem _ hr).trans (dvd_of_eq h'.symm))

theorem absNorm_prod_asIdeal (U : Finset (PrimeIdeal F)) :
    (Ideal.absNorm (∏ q ∈ U, q.asIdeal) : ℝ) = ∏ q ∈ U, primeNorm q := by
  rw [map_prod, Nat.cast_prod]
  rfl

theorem exists_card_supports_le : ∃ C : ℝ, ∀ᶠ X : ℕ in atTop,
    (({U : Finset (PrimeIdeal F) | ∏ q ∈ U, primeNorm q ≤ X} : Set _).ncard : ℝ) ≤ C * X := by
  obtain ⟨L, hL⟩ : ∃ L, Tendsto (fun s : ℝ =>
      (Nat.card {I : Ideal (𝓞 F) // (Ideal.absNorm I : ℝ) ≤ s} : ℝ) / s) atTop (𝓝 L) :=
    ⟨_, NumberField.Ideal.tendsto_norm_le_div_atTop F⟩
  refine ⟨L + 1, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (hL.eventually (gt_mem_nhds
    (lt_add_one L))), eventually_ge_atTop 1] with X hX hX1
  have hXpos : (0 : ℝ) < X := by exact_mod_cast hX1
  have hfin : Finite {I : Ideal (𝓞 F) // (Ideal.absNorm I : ℝ) ≤ (X : ℝ)} := by
    have := (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 F) X).to_subtype
    exact Finite.of_injective
      (fun I => (⟨I.1, by exact_mod_cast I.2⟩ : {I : Ideal (𝓞 F) | Ideal.absNorm I ≤ X}))
      (fun I J h => Subtype.ext (Subtype.mk.inj h))
  have hinj : (({U : Finset (PrimeIdeal F) | ∏ q ∈ U, primeNorm q ≤ X} : Set _).ncard) ≤
      Nat.card {I : Ideal (𝓞 F) // (Ideal.absNorm I : ℝ) ≤ (X : ℝ)} := by
    rw [← Nat.card_coe_set_eq]
    refine Nat.card_le_card_of_injective (fun U => ⟨∏ q ∈ U.1, q.asIdeal, ?_⟩) ?_
    · rw [absNorm_prod_asIdeal]
      exact U.2
    · intro U V h
      exact Subtype.ext (prod_asIdeal_injective (congrArg Subtype.val h))
  have h2 := (div_lt_iff₀ hXpos).mp hX
  calc _ ≤ (Nat.card {I : Ideal (𝓞 F) // (Ideal.absNorm I : ℝ) ≤ (X : ℝ)} : ℝ) := by
        exact_mod_cast hinj
    _ ≤ (L + 1) * X := h2.le

theorem le_mul_zpow_floor {N Z ρ : ℝ} (hN : 0 < N) (hZ : 0 < Z) (hρ : 1 < ρ) :
    N ≤ Z * ρ ^ (⌊Real.log (N / Z) / Real.log ρ⌋ + 1) := by
  have hlog : 0 < Real.log ρ := Real.log_pos hρ
  set t := Real.log (N / Z) / Real.log ρ
  have h1 : t < ((⌊t⌋ + 1 : ℤ) : ℝ) := by
    push_cast
    exact Int.lt_floor_add_one t
  have h2 : Real.log (N / Z) < Real.log ρ * ((⌊t⌋ + 1 : ℤ) : ℝ) := by
    have := (div_lt_iff₀ hlog).mp h1
    linarith
  have h3 : N / Z < ρ ^ (⌊t⌋ + 1) := by
    rw [← Real.exp_log (div_pos hN hZ), ← Real.rpow_intCast, Real.rpow_def_of_pos (by linarith)]
    exact Real.exp_lt_exp.mpr h2
  rw [div_lt_iff₀ hZ] at h3
  linarith

theorem one_le_inv_localWeight (S : Finset (PrimeIdeal F)) (ξ : LocalClasses S) :
    1 ≤ (localWeight S ξ)⁻¹ := by
  unfold localWeight
  rw [inv_inv]
  calc (1 : ℝ) = ∏ _p : S, (1 : ℝ) := Finset.prod_const_one.symm
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
        fun p _ => one_le_pow₀ (one_le_primeNorm p.val)

theorem prod_primeNorm_le_of_regularSupport {L : Type} [Field L] [Algebra F L]
    [IsAlgClosure F L] {S : Finset (PrimeIdeal F)} {Ks : List (IntermediateField F L)}
    {Is : List (ℝ → ℝ × ℝ)} {C₀ w : ℝ} {X : ℕ} {ξ : LocalClasses S}
    {U : Finset (PrimeIdeal F)} (h : RegularSupport S Ks Is C₀ w X ξ ↑U) :
    ∏ q ∈ U, primeNorm q ≤ X := by
  obtain ⟨-, -, -, -, hw, -⟩ := h
  set Z := Real.exp (Real.log (Real.log X) ^ 8) with hZdef
  set ρ := 1 + Real.exp (-Real.log (Real.log X)) with hρdef
  have hZ : 0 < Z := Real.exp_pos _
  have hρ : 1 < ρ := by
    rw [hρdef]
    linarith [Real.exp_pos (-Real.log (Real.log X))]
  have e1 : {p ∈ (↑U : Set (PrimeIdeal F)) | Z < primeNorm p} =
      ↑(U.filter fun p => Z < primeNorm p) := (Finset.coe_filter _ _).symm
  have e2 : {p ∈ (↑U : Set (PrimeIdeal F)) | primeNorm p ≤ Z} =
      ↑(U.filter fun p => ¬ Z < primeNorm p) := by
    rw [Finset.coe_filter]
    ext p
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, not_lt]
  rw [e1, e2, finprod_mem_coe_finset, finprod_mem_coe_finset] at hw
  have hlarge : ∏ q ∈ U.filter (fun p => Z < primeNorm p), primeNorm q ≤
      ∏ q ∈ U.filter (fun p => Z < primeNorm p),
        Z * ρ ^ (⌊Real.log (primeNorm q / Z) / Real.log ρ⌋ + 1) :=
    Finset.prod_le_prod₀ (fun q _ => (zero_lt_one.trans_le (one_le_primeNorm q)).le)
      fun q _ => le_mul_zpow_floor (zero_lt_one.trans_le (one_le_primeNorm q)) hZ hρ
  have hsmall0 : 0 ≤ ∏ q ∈ U.filter (fun p => ¬ Z < primeNorm p), primeNorm q :=
    Finset.prod_nonneg fun q _ => (zero_lt_one.trans_le (one_le_primeNorm q)).le
  have hlarge0 : 0 ≤ ∏ q ∈ U.filter (fun p => Z < primeNorm p),
      Z * ρ ^ (⌊Real.log (primeNorm q / Z) / Real.log ρ⌋ + 1) :=
    Finset.prod_nonneg fun q _ => mul_nonneg hZ.le (zpow_nonneg (by linarith) _)
  have hW := one_le_inv_localWeight S ξ
  rw [← Finset.prod_filter_mul_prod_filter_not U (fun p => Z < primeNorm p)]
  calc _ ≤ (∏ q ∈ U.filter (fun p => Z < primeNorm p),
        Z * ρ ^ (⌊Real.log (primeNorm q / Z) / Real.log ρ⌋ + 1)) *
          ∏ q ∈ U.filter (fun p => ¬ Z < primeNorm p), primeNorm q :=
        mul_le_mul_of_nonneg_right hlarge hsmall0
    _ ≤ (∏ q ∈ U.filter (fun p => Z < primeNorm p),
        Z * ρ ^ (⌊Real.log (primeNorm q / Z) / Real.log ρ⌋ + 1)) *
          (∏ q ∈ U.filter (fun p => ¬ Z < primeNorm p), primeNorm q) *
            (localWeight S ξ)⁻¹ :=
        le_mul_of_one_le_right (mul_nonneg hlarge0 hsmall0) hW
    _ ≤ X := hw

end B0198.Moment
