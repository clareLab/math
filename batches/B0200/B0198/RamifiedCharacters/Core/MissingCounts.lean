module

public import B0198.RamifiedCharacters.Core.MissingLabels
public import B0198.RamifiedCharacters.Core.MatchingBound
public import B0198.RamifiedCharacters.Core.PairedBounds
public import B0198.RamifiedCharacters.Core.FirstMomentAssembly

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters Filter Topology

variable {D : Datum}

theorem eventually_rpow_le_rpow (A A₀ γ : ℝ) (hγ : 0 < γ) :
    ∀ᶠ b : ℝ in atTop, A * b ^ (1/5 : ℝ) + A₀ ≤ γ * b ^ (0.35 : ℝ) := by
  have h1 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.15)).eventually
    (gt_mem_nhds (show (0 : ℝ) < γ / (2 * (|A| + 1)) by positivity))
  have h2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.35)).eventually_ge_atTop
    (2 * |A₀| / γ)
  filter_upwards [h1, h2, eventually_gt_atTop (0 : ℝ)] with b hb hb2 hb0
  have e : b ^ (1/5 : ℝ) = b ^ (0.35 : ℝ) * b ^ (-(0.15 : ℝ)) := by
    rw [← Real.rpow_add hb0]
    norm_num
  have hc : |A| * (γ / (2 * (|A| + 1))) ≤ γ / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg A]
  have hp0 : 0 ≤ b ^ (0.35 : ℝ) := Real.rpow_nonneg hb0.le _
  have hn0 : 0 ≤ b ^ (-(0.15 : ℝ)) := Real.rpow_nonneg hb0.le _
  have h3 : A * b ^ (1/5 : ℝ) ≤ γ * b ^ (0.35 : ℝ) / 2 := by
    rw [e]
    calc A * (b ^ (0.35 : ℝ) * b ^ (-(0.15 : ℝ)))
        ≤ |A| * (b ^ (0.35 : ℝ) * b ^ (-(0.15 : ℝ))) :=
          mul_le_mul_of_nonneg_right (le_abs_self A) (mul_nonneg hp0 hn0)
      _ ≤ |A| * (b ^ (0.35 : ℝ) * (γ / (2 * (|A| + 1)))) := by
          gcongr
      _ = b ^ (0.35 : ℝ) * (|A| * (γ / (2 * (|A| + 1)))) := by ring
      _ ≤ b ^ (0.35 : ℝ) * (γ / 2) := mul_le_mul_of_nonneg_left hc hp0
      _ = γ * b ^ (0.35 : ℝ) / 2 := by ring
  have h4 : A₀ ≤ γ * b ^ (0.35 : ℝ) / 2 := by
    have := (div_le_iff₀ hγ).1 hb2
    linarith [le_abs_self A₀]
  linarith

theorem eventually_missing_le (q μ σ w M : ℕ) (hq : 1 ≤ q) (hμ : 1 ≤ μ) (δ : ℝ)
    (hδ : 0 < δ) :
    ∀ᶠ b : ℝ in atTop, ∀ ns W n : ℕ, (ns : ℝ) ≤ b ^ (1/10 : ℝ) →
      (W : ℝ) ≤ w * b ^ (1/5 : ℝ) → δ * b ^ (0.35 : ℝ) ≤ n →
        b ^ M * ((μ : ℝ) ^ (σ * (W + 1)) * ((q : ℝ) ^ (ns + 1) * (1 - 1 / q) ^ n)) ≤ 1 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hμ0 : (0 : ℝ) < μ := by exact_mod_cast hμ
  have lq := Real.log_nonneg (show (1 : ℝ) ≤ q by exact_mod_cast hq)
  have lμ := Real.log_nonneg (show (1 : ℝ) ≤ μ by exact_mod_cast hμ)
  filter_upwards [eventually_rpow_le_rpow (5 * M + σ * w * Real.log μ + Real.log q)
    (σ * Real.log μ + Real.log q) (δ / q) (div_pos hδ hq0),
    eventually_ge_atTop (1 : ℝ)] with b hb hb1 ns W n hns hW hn
  have hb0 : 0 < b := by linarith
  have hb5 : b ^ (1/10 : ℝ) ≤ b ^ (1/5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hb1 (by norm_num)
  have hlog : Real.log b ≤ 5 * b ^ (1/5 : ℝ) := by
    have h := Real.log_le_rpow_div hb0.le (show (0 : ℝ) < 1/5 by norm_num)
    rw [div_div_eq_mul_div, div_one] at h
    linarith
  have eM : b ^ M = Real.exp (M * Real.log b) := by
    rw [Real.exp_nat_mul, Real.exp_log hb0]
  have e1 : (μ : ℝ) ^ (σ * (W + 1)) = Real.exp ((σ * (W + 1) : ℕ) * Real.log μ) := by
    rw [Real.exp_nat_mul, Real.exp_log hμ0]
  have e2 : (q : ℝ) ^ (ns + 1) = Real.exp ((ns + 1 : ℕ) * Real.log q) := by
    rw [Real.exp_nat_mul, Real.exp_log hq0]
  have e3 : (1 - 1 / (q : ℝ)) ^ n ≤ Real.exp (n * (-(1 / q))) := by
    rw [Real.exp_nat_mul]
    have h0 : 0 ≤ 1 - 1 / (q : ℝ) := by
      rw [sub_nonneg, div_le_one hq0]
      exact_mod_cast hq
    have h1 : 1 - 1 / (q : ℝ) ≤ Real.exp (-(1 / q)) := by
      have := Real.add_one_le_exp (-(1 / (q : ℝ)))
      linarith
    exact pow_le_pow_left₀ h0 h1 n
  have hM' : (M : ℝ) * Real.log b ≤ M * (5 * b ^ (1/5 : ℝ)) :=
    mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg M)
  have hW' : ((W : ℝ) + 1) * Real.log μ ≤ (w * b ^ (1/5 : ℝ) + 1) * Real.log μ :=
    mul_le_mul_of_nonneg_right (by linarith) lμ
  have hns' : ((ns : ℝ) + 1) * Real.log q ≤ (b ^ (1/5 : ℝ) + 1) * Real.log q :=
    mul_le_mul_of_nonneg_right (by linarith) lq
  have hn' : δ / q * b ^ (0.35 : ℝ) ≤ (n : ℝ) * (1 / q) := by
    rw [div_mul_eq_mul_div, mul_one_div]
    gcongr
  have hσ := mul_le_mul_of_nonneg_left hW' (Nat.cast_nonneg σ : (0 : ℝ) ≤ σ)
  calc b ^ M * ((μ : ℝ) ^ (σ * (W + 1)) * ((q : ℝ) ^ (ns + 1) * (1 - 1 / q) ^ n))
      ≤ Real.exp (M * Real.log b) * (Real.exp ((σ * (W + 1) : ℕ) * Real.log μ) *
          (Real.exp ((ns + 1 : ℕ) * Real.log q) * Real.exp (n * (-(1 / q))))) := by
        rw [← eM, ← e1, ← e2]
        gcongr
    _ = Real.exp (M * Real.log b + (σ * (W + 1) : ℕ) * Real.log μ +
          (ns + 1 : ℕ) * Real.log q + n * (-(1 / q))) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add]
        ring
    _ ≤ Real.exp 0 := by
        apply Real.exp_le_exp.2
        push_cast
        linarith
    _ = 1 := Real.exp_zero

open scoped Classical in
theorem card_missing_le_offMissing {d : LowDatum D} (hd : HasReferencePair d)
    {c₁ c₂ e₁ e₂ : ℝ} (hc₂ : 0 < c₂) (Dstar : ℝ) {k : ℕ} (hk : 1 ≤ k)
    {I : ℝ → ℝ × ℝ} (hI : I ∈ intervalList k) (v : Residue D d.lattice 1) (M : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ a : SquareClass D.F, ∀ ξ ξ' : LocalClasses (enlargedSet D),
      RegularSupport (enlargedSet D) (referenceFields' D) lowIntervals c₁ c₂ X ξ
        (oddSupport (enlargedSet D) a) →
      RegularSupport (enlargedSet D) (levelFields' D (k + 1)) (intervalList k) e₁ e₂ X ξ'
        (oddSupport (enlargedSet D) a) →
      SmallRank' D X a → ∀ zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2,
        (({m | m ∈ labelSet d X a zS ∧ MissesLabel d k X a I v m}.ncard : ℕ) : ℝ) ≤
          1 / bOf X ^ M + offMissing d k X a Dstar zS I v /
            ∏ i : LargePosition D X a, (annihilatorCard d i.1.1 : ℝ) := by
  set q := Fintype.card (Residue D d.lattice 1)
  set μ := Nat.card (Residue D d.lattice 1 × ZMod 2 →+ ZMod 2)
  set σ := Nat.card (Set (Residue D d.lattice 1 × ZMod 2))
  set w := ⌈2 * Dstar / c₂⌉₊ + 1
  have : FiniteDimensional D.F (levelField d (k + 1)) := finiteDimensional_levelField d hd (k + 1)
  obtain ⟨deg, hdegdef⟩ : ∃ r : ℝ, r = (Module.finrank D.F (levelField d (k + 1)) : ℝ) :=
    ⟨_, rfl⟩
  have hdeg : 0 < deg := by
    rw [hdegdef]
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank D.F (levelField d (k + 1)))
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hq : 1 ≤ q := Fintype.card_pos
  have hμ : 1 ≤ μ := card_addMonoidHom_pos
  have hmemK := levelField_mem_levelFields' hd (k + 1)
  filter_upwards [tendsto_bOf.eventually
      (eventually_missing_le q μ σ w M hq hμ (1 / (8 * k * deg)) (by positivity)),
    tendsto_bOf.eventually (intervalList_spec hk I hI),
    tendsto_bOf.eventually (eventually_ge_atTop 1)]
    with X hB hIX hb a _ _ ha ha' hsr zS
  have hb0 : 0 < bOf X := by linarith
  set Pl := ∏ i : LargePosition D X a, (annihilatorCard d i.1.1 : ℝ)
  have hPl : 0 < Pl := Finset.prod_pos fun i _ => by exact_mod_cast annihilatorCard_pos d i.1.1
  have hPl_eq : ∏ p ∈ Finset.univ.filter
      (fun p : oddSupportFinset D a => p.1 ∈ largePrimes D X a), (annihilatorCard d p.1 : ℝ) =
      Pl := Finset.prod_subtype (p := fun p : oddSupportFinset D a => p.1 ∈ largePrimes D X a)
        _ (fun p => by simp) (fun p => (annihilatorCard d p.1 : ℝ))
  set ns := ((Finset.univ : Finset (oddSupportFinset D a)).filter
    fun p => p.1 ∉ largePrimes D X a).card
  have hns : (ns : ℝ) ≤ bOf X ^ (1/10 : ℝ) := by
    have h : (({p | (p ∉ enlargedSet D ∧ ¬ Even (ord p (Quotient.out a))) ∧
        primeNorm p ≤ Real.exp (bOf X ^ 8)} : Set (PrimeIdeal D.F)).ncard : ℝ) ≤
        bOf X ^ (1/10 : ℝ) := ha.2.1
    refine le_trans (le_of_eq ?_) h
    rw [show ns = ((Finset.univ : Finset (oddSupportFinset D a)).filter
      fun p => p.1 ∉ largePrimes D X a).card from rfl,
      card_filter_subtype_eq_ncard (oddSupportFinset D a) (fun x => x ∉ largePrimes D X a)]
    congr 2
    ext p
    constructor
    · rintro ⟨hp, hl⟩
      have hp' := mem_oddSupportFinset.1 hp
      exact ⟨hp', le_of_not_gt fun h => hl ⟨hp', h⟩⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨mem_oddSupportFinset.2 ⟨h1, h2⟩, fun hl => absurd hl.2 (not_lt.2 h3)⟩
  have hprodall : ∏ p : oddSupportFinset D a, (annihilatorCard d p.1 : ℝ) ≤
      Pl * (q : ℝ) ^ ns := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun p : oddSupportFinset D a => p.1 ∈ largePrimes D X a), hPl_eq]
    refine mul_le_mul_of_nonneg_left ?_ hPl.le
    calc _ ≤ ∏ p ∈ (Finset.univ : Finset (oddSupportFinset D a)).filter
          (fun p => p.1 ∉ largePrimes D X a), (q : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
            fun p _ => by exact_mod_cast annihilatorCard_le d p.1
      _ = (q : ℝ) ^ ns := Finset.prod_const _
  have hwin : ∀ t : ℝ, (({p ∈ oddSupport (enlargedSet D) a | t ≤ cellLogLog X p ∧
      cellLogLog X p ≤ t + c₂}).ncard : ℝ) ≤ bOf X ^ (1/5 : ℝ) := ha.2.2.1
  set W := ⌊(w : ℝ) * bOf X ^ (1/5 : ℝ)⌋₊
  have hWle : (W : ℝ) ≤ w * bOf X ^ (1/5 : ℝ) := Nat.floor_le (by positivity)
  have hW : ∀ i ∈ (Set.univ : Set (LargePosition D X a)),
      {j : LargePosition D X a | ¬ IsFar X Dstar i.1.1 j.1.1}.ncard ≤ W := by
    intro i _
    apply Nat.le_floor
    have h1 := ncard_near_le (oddSupport (enlargedSet D) a) (oddSupport_finite _ a)
      (cellLogLog X) c₂ Dstar (bOf X ^ (1/5 : ℝ)) hc₂ hwin (cellLogLog X i.1.1)
    refine le_trans ?_ h1
    have h2 : {j : LargePosition D X a | ¬ IsFar X Dstar i.1.1 j.1.1}.ncard ≤
        {p ∈ oddSupport (enlargedSet D) a | |cellLogLog X i.1.1 - cellLogLog X p| < Dstar}.ncard :=
      Set.ncard_le_ncard_of_injOn (fun j => j.1.1)
        (fun j hj => ⟨mem_oddSupportFinset.1 j.1.2, not_le.1 hj⟩)
        (fun j _ j' _ e => Subtype.ext (Subtype.ext e))
        ((oddSupport_finite _ a).subset fun p hp => hp.1)
    exact_mod_cast h2
  have hfullspan : ∀ m ∈ fullLabels d X a zS,
      AddSubgroup.closure {x | ∃ i ∈ (Set.univ : Set (LargePosition D X a)),
        ∃ σ : Gal(D.L/D.F), x = extendedAction d σ (m i.1)} = ⊤ := by
    rintro m ⟨-, hm⟩
    rw [← hm]
    congr 1
    ext x
    constructor
    · rintro ⟨i, -, g, rfl⟩
      exact ⟨i.1, i.2, g, rfl⟩
    · rintro ⟨p, hp, g, rfl⟩
      exact ⟨⟨p, hp⟩, Set.mem_univ _, g, rfl⟩
  let J := (Finset.univ : Finset (oddSupportFinset D a)).filter fun p =>
    p.1 ∈ largePrimes D X a ∧ (I (bOf X)).1 ≤ cellLogLog X p.1 ∧
      cellLogLog X p.1 ≤ (I (bOf X)).2 ∧ IsSplitIn (levelField d (k + 1)) p.1
  have hJ : ∀ p ∈ J, IsSplitIn (referenceField d) p.1 := fun p hp =>
    isSplitIn_referenceField_of_levelField (Finset.mem_filter.1 hp).2.2.2.2
  have hJcard : 1 / (8 * k * deg) * bOf X ^ (0.35 : ℝ) ≤ (J.card : ℝ) := by
    have hreg := ha'.2.2.2.2.2 (levelField d (k + 1)) hmemK I hI
    have e : (J.card : ℝ) = (({p ∈ largePrimes D X a | (I (bOf X)).1 ≤ cellLogLog X p ∧
        cellLogLog X p ≤ (I (bOf X)).2 ∧ IsSplitIn (levelField d (k + 1)) p} :
          Set (PrimeIdeal D.F)).ncard : ℝ) := by
      rw [card_filter_subtype_eq_ncard (oddSupportFinset D a) (fun x =>
        x ∈ largePrimes D X a ∧ (I (bOf X)).1 ≤ cellLogLog X x ∧
          cellLogLog X x ≤ (I (bOf X)).2 ∧ IsSplitIn (levelField d (k + 1)) x)]
      congr 2
      ext x
      exact ⟨fun h => h.2, fun h => ⟨mem_oddSupportFinset.2 h.1.1, h⟩⟩
    rw [e]
    refine le_trans ?_ hreg
    rw [← hdegdef]
    have h8 : 0 < 8 * deg := by positivity
    calc 1 / (8 * k * deg) * bOf X ^ (0.35 : ℝ) = (1 / k * bOf X ^ (0.35 : ℝ)) / (8 * deg) := by
          field_simp
      _ ≤ ((I (bOf X)).2 - (I (bOf X)).1) / (8 * deg) :=
          div_le_div_of_nonneg_right hIX.2.2 h8.le
  set A := (Set.toFinite (missingLabels d k X a zS I v)).toFinset
  obtain ⟨K₁, hK₁def⟩ : ∃ r : ℝ, r = ((μ ^ (σ * (W + 1)) : ℕ) : ℝ) := ⟨_, rfl⟩
  have hK10 : 0 ≤ K₁ := by rw [hK₁def]; exact Nat.cast_nonneg _
  have hper : ∀ m ∈ A, (((dualTuples d X a).filter fun l =>
      l ∈ matchingSet d X a Dstar m).card : ℝ) ≤ K₁ := by
    intro m hmA
    have hm := (Set.Finite.mem_toFinset _).1 hmA
    rw [hK₁def]
    exact_mod_cast card_matching_le_one_interval d X a Dstar m Set.univ (hfullspan m hm.1) W hW
  have hAcard : (A.card : ℝ) ≤
      ({m | m ∈ smallLabels d X a zS ∧ ∃ v', ∀ p ∈ J, (m p).1 ≠ v'}.ncard : ℝ) := by
    have hsub : (↑A : Set _) ⊆ {m | m ∈ smallLabels d X a zS ∧ ∃ v', ∀ p ∈ J, (m p).1 ≠ v'} := by
      intro m hmA
      have hm := (Set.Finite.mem_toFinset _).1 (Finset.mem_coe.1 hmA)
      refine ⟨hm.1.1, v, fun p hp => ?_⟩
      obtain ⟨-, h1, h2, h3, h4⟩ := Finset.mem_filter.1 hp
      exact hm.2 p h1 h2 h3 h4
    have h := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset] at h
    exact_mod_cast h
  have hc2 := card_missing_smallLabels_le hd X a zS J hJ
  have hBX := hB ns W J.card hns hWle hJcard
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hpow0 : (0 : ℝ) ≤ (1 - 1 / (q : ℝ)) ^ J.card := by
    apply pow_nonneg
    rw [sub_nonneg, div_le_one (by exact_mod_cast hq)]
    exact_mod_cast hq
  have hK₁ : K₁ = (μ : ℝ) ^ (σ * (W + 1)) := by rw [hK₁def, Nat.cast_pow]
  have hbM : 0 < bOf X ^ M := pow_pos hb0 M
  have hsum : ∑ m ∈ A, (((dualTuples d X a).filter fun l =>
      l ∈ matchingSet d X a Dstar m).card : ℝ) ≤ Pl * (1 / bOf X ^ M) := by
    calc _ ≤ ∑ _m ∈ A, K₁ := Finset.sum_le_sum hper
      _ = (A.card : ℝ) * K₁ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((q : ℝ) * (∏ p : oddSupportFinset D a, (annihilatorCard d p.1 : ℝ)) *
            (1 - 1 / (q : ℝ)) ^ J.card) * K₁ :=
          mul_le_mul_of_nonneg_right (hAcard.trans hc2) hK10
      _ ≤ ((q : ℝ) * (Pl * (q : ℝ) ^ ns) * (1 - 1 / (q : ℝ)) ^ J.card) * K₁ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hprodall hq0) hpow0) hK10
      _ = Pl * ((μ : ℝ) ^ (σ * (W + 1)) * ((q : ℝ) ^ (ns + 1) * (1 - 1 / q) ^ J.card)) := by
          rw [hK₁]
          ring
      _ ≤ Pl * (1 / bOf X ^ M) := by
          apply mul_le_mul_of_nonneg_left _ hPl.le
          rw [le_div_iff₀ hbM]
          linarith
  have hmain : (({m | m ∈ labelSet d X a zS ∧ MissesLabel d k X a I v m}.ncard : ℕ) : ℝ) * Pl ≤
      ∑ m ∈ A, (((dualTuples d X a).filter fun l => l ∈ matchingSet d X a Dstar m).card : ℝ) +
        offMissing d k X a Dstar zS I v := card_missing_mul_le d k X a Dstar zS I v
  rw [← sub_le_iff_le_add', le_div_iff₀ hPl, sub_mul]
  have e : (1 / bOf X ^ M) * Pl = Pl * (1 / bOf X ^ M) := mul_comm _ _
  linarith

end B0198.Moment
