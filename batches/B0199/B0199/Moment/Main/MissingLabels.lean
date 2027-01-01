module

public import B0199.Moment.Main.MatchingBound
public import B0199.Moment.Main.LabelFilters

@[expose] public section

noncomputable section

namespace B0199.Moment.Main

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Filter Topology

variable {D : Datum}

theorem K1_le_Kprime (d : LowDatum D) (m : ℕ) : K1 d ≤ Kprime d m := by
  intro x hx
  rw [Kprime_eq]
  exact (IntermediateField.mem_fixedField_iff _ x).2 fun g hg =>
    (IntermediateField.mem_fixingSubgroup_iff _ g).1 hg.1 x hx

theorem isSplitIn_K1_of_Kprime (d : LowDatum D) (m : ℕ) {q : PrimeIdeal D.F}
    (h : IsSplitIn (Kprime d m) q) : IsSplitIn (K1 d) q :=
  fun g hg => fixingSubgroup_anti (K1_le_Kprime d m) (h g hg)

theorem eventually_missing_le (q μ σ k : ℕ) (hq : 1 ≤ q) (hμ : 1 ≤ μ) (δ : ℝ) (hδ : 0 < δ)
    (M : ℕ) : ∀ᶠ b : ℝ in atTop, ∀ ns W n : ℕ, (ns : ℝ) ≤ b ^ (1/10 : ℝ) →
      (W : ℝ) ≤ k * b ^ (1/5 : ℝ) → δ * b ^ (0.35 : ℝ) ≤ n →
        (μ : ℝ) ^ (σ * (W + 1)) * ((q : ℝ) ^ (ns + 1) * (1 - 1 / q) ^ n) * b ^ M ≤ 1 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hμ0 : (0 : ℝ) < μ := by exact_mod_cast hμ
  have lq := Real.log_nonneg (show (1 : ℝ) ≤ q by exact_mod_cast hq)
  have lμ := Real.log_nonneg (show (1 : ℝ) ≤ μ by exact_mod_cast hμ)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (σ : ℝ) * k * Real.log μ + Real.log q + 5 * M := ⟨_, rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A' : ℝ, A' = (σ : ℝ) * Real.log μ + Real.log q := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = δ / q := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; exact div_pos hδ hq0
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hA'0 : 0 ≤ A' := by rw [hA']; positivity
  have h1 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.15)).eventually
    (ge_mem_nhds (show (0 : ℝ) < c / (2 * (A + 1)) by positivity))
  have h2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.35)).eventually_ge_atTop (2 * A' / c)
  filter_upwards [h1, h2, eventually_ge_atTop (1 : ℝ)] with b hb1 hb2 hb
  intro ns W n hns hW hn
  have hb0 : 0 < b := by linarith
  have e15 : b ^ (1/5 : ℝ) = b ^ (-0.15 : ℝ) * b ^ (0.35 : ℝ) := by
    rw [← Real.rpow_add hb0]
    norm_num
  have hlogb : Real.log b ≤ 5 * b ^ (1/5 : ℝ) := by
    have h := Real.log_le_rpow_div hb0.le (show (0 : ℝ) < 1/5 by norm_num)
    rw [div_eq_mul_inv] at h
    norm_num at h
    linarith
  have h10 : b ^ (1/10 : ℝ) ≤ b ^ (1/5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hb (by norm_num)
  have hpos35 : 0 ≤ b ^ (0.35 : ℝ) := Real.rpow_nonneg hb0.le _
  have hpos15 : 0 ≤ b ^ (-0.15 : ℝ) := Real.rpow_nonneg hb0.le _
  have hkey : A * b ^ (1/5 : ℝ) + A' ≤ c * b ^ (0.35 : ℝ) := by
    have t0 : A * b ^ (-0.15 : ℝ) ≤ c / 2 := by
      calc A * b ^ (-0.15 : ℝ) ≤ (A + 1) * (c / (2 * (A + 1))) :=
            mul_le_mul (by linarith) hb1 hpos15 (by linarith)
        _ = c / 2 := by field_simp
    have t1 : A * b ^ (1/5 : ℝ) ≤ c / 2 * b ^ (0.35 : ℝ) := by
      rw [e15, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right t0 hpos35
    have t2 : A' ≤ c / 2 * b ^ (0.35 : ℝ) := by
      rw [div_le_iff₀ hc0] at hb2
      linarith
    linarith
  have hq1 : 0 ≤ 1 - 1 / (q : ℝ) := by
    rw [sub_nonneg, div_le_one hq0]
    exact_mod_cast hq
  have f1 : (μ : ℝ) ^ (σ * (W + 1)) = Real.exp (((σ * (W + 1) : ℕ) : ℝ) * Real.log μ) := by
    rw [Real.exp_nat_mul, Real.exp_log hμ0]
  have f2 : (q : ℝ) ^ (ns + 1) = Real.exp (((ns + 1 : ℕ) : ℝ) * Real.log q) := by
    rw [Real.exp_nat_mul, Real.exp_log hq0]
  have f3 : (1 - 1 / (q : ℝ)) ^ n ≤ Real.exp ((n : ℝ) * (-(1 / q))) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hq1 (by linarith [Real.add_one_le_exp (-(1 / (q : ℝ)))]) n
  have f4 : b ^ M = Real.exp ((M : ℝ) * Real.log b) := by
    rw [Real.exp_nat_mul, Real.exp_log hb0]
  have hexp : ((σ * (W + 1) : ℕ) : ℝ) * Real.log μ + ((ns + 1 : ℕ) : ℝ) * Real.log q +
      (n : ℝ) * (-(1 / q)) + (M : ℝ) * Real.log b ≤ 0 := by
    push_cast
    have e1 : (σ : ℝ) * ((W : ℝ) + 1) * Real.log μ ≤
        (σ : ℝ) * (k * b ^ (1/5 : ℝ) + 1) * Real.log μ := by
      apply mul_le_mul_of_nonneg_right _ lμ
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have e2 : ((ns : ℝ) + 1) * Real.log q ≤ (b ^ (1/5 : ℝ) + 1) * Real.log q :=
      mul_le_mul_of_nonneg_right (by linarith) lq
    have e3 : (n : ℝ) * (-(1 / q)) ≤ -(c * b ^ (0.35 : ℝ)) := by
      rw [hc, mul_neg, neg_le_neg_iff, div_mul_eq_mul_div, mul_one_div]
      exact div_le_div_of_nonneg_right hn hq0.le
    have e4 : (M : ℝ) * Real.log b ≤ (M : ℝ) * (5 * b ^ (1/5 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogb (Nat.cast_nonneg _)
    have e5 : (σ : ℝ) * (k * b ^ (1/5 : ℝ) + 1) * Real.log μ + (b ^ (1/5 : ℝ) + 1) * Real.log q +
        (M : ℝ) * (5 * b ^ (1/5 : ℝ)) = A * b ^ (1/5 : ℝ) + A' := by
      rw [hA, hA']
      ring
    linarith
  have hprod : (μ : ℝ) ^ (σ * (W + 1)) * ((q : ℝ) ^ (ns + 1) * (1 - 1 / q) ^ n) * b ^ M ≤
      Real.exp (((σ * (W + 1) : ℕ) : ℝ) * Real.log μ + ((ns + 1 : ℕ) : ℝ) * Real.log q +
        (n : ℝ) * (-(1 / q)) + (M : ℝ) * Real.log b) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add, ← f1, ← f2, ← f4]
    have hb' : 0 ≤ b ^ M := pow_nonneg hb0.le M
    have hμ' : 0 ≤ (μ : ℝ) ^ (σ * (W + 1)) := pow_nonneg hμ0.le _
    have hq' : 0 ≤ (q : ℝ) ^ (ns + 1) := pow_nonneg hq0.le _
    calc (μ : ℝ) ^ (σ * (W + 1)) * ((q : ℝ) ^ (ns + 1) * (1 - 1 / q) ^ n) * b ^ M
        ≤ (μ : ℝ) ^ (σ * (W + 1)) * ((q : ℝ) ^ (ns + 1) * Real.exp ((n : ℝ) * (-(1 / q)))) *
            b ^ M :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left f3 hq') hμ') hb'
      _ = _ := by ring
  calc _ ≤ _ := hprod
    _ ≤ Real.exp 0 := Real.exp_le_exp.2 hexp
    _ = 1 := Real.exp_zero

open scoped Classical in
theorem card_matching_le_of_full (hmo : Algebra.MatchingOdd) (d : LowDatum D) {H Dstar : ℝ}
    {P : Finset (PrimeIdeal D.F)} {γ : PrimeIdeal D.F → ZMod D.p} (hγ : ∀ q : P, γ q.1 ≠ 0)
    {c₂ β : ℝ} (hc₂ : 0 < c₂)
    (hwin : ∀ t : ℝ, (({p ∈ (↑P : Set (PrimeIdeal D.F)) | t ≤ logLevel H p ∧
      logLevel H p ≤ t + c₂}).ncard : ℝ) ≤ β)
    (W : ℕ) (hW : ((⌈2 * Dstar / c₂⌉₊ + 1 : ℕ) : ℝ) * β ≤ W)
    {zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p} {s : P → Residue D d.lattice 1}
    (hs : s ∈ fullLabels d H P γ zS) :
    ((dualTuples d H P).filter fun l => l ∈ matchingSet d H P γ Dstar s).card ≤
      Fintype.card (Residue D d.lattice 1 →+ ZMod D.p) ^
        (Nat.card (Set (Residue D d.lattice 1 × ZMod D.p)) * (W + 1)) := by
  set μ := Fintype.card (Residue D d.lattice 1 →+ ZMod D.p)
  set σ := Nat.card (Set (Residue D d.lattice 1 × ZMod D.p))
  have hμ : 1 ≤ μ := Fintype.card_pos
  have hnear : ∀ i : LargePosition H P,
      {j : LargePosition H P | ¬ IsFarP H Dstar i.1.1 j.1.1}.ncard ≤ W := by
    intro i
    have h1 := B0198.Moment.ncard_near_le (↑P : Set (PrimeIdeal D.F)) P.finite_toSet
      (logLevel H) c₂ Dstar β hc₂ hwin (logLevel H i.1.1)
    have h2 : {j : LargePosition H P | ¬ IsFarP H Dstar i.1.1 j.1.1}.ncard ≤
        {p ∈ (↑P : Set (PrimeIdeal D.F)) |
          |logLevel H i.1.1 - logLevel H p| < Dstar}.ncard :=
      Set.ncard_le_ncard_of_injOn (fun j => j.1.1)
        (fun j hj => ⟨j.1.2, not_le.1 hj⟩)
        (fun j _ j' _ e => Subtype.ext (Subtype.ext e))
        (P.finite_toSet.subset fun p hp => hp.1)
    have h3 : (({j : LargePosition H P | ¬ IsFarP H Dstar i.1.1 j.1.1}.ncard : ℕ) : ℝ) ≤ W :=
      (Nat.cast_le.2 h2).trans (h1.trans hW)
    exact_mod_cast h3
  have hspan : AddSubgroup.closure {x | ∃ i ∈ (Set.univ : Set (LargePosition H P)),
      ∃ σ : Gal(D.L/D.F), x = extendedAction d σ (s i.1, 1)} = ⊤ := by
    rw [← hs.2]
    congr 1
    ext x
    constructor
    · rintro ⟨i, -, g, rfl⟩
      exact ⟨i.1, i.2, g, rfl⟩
    · rintro ⟨q, hq, g, rfl⟩
      exact ⟨⟨q, hq⟩, Set.mem_univ _, g, rfl⟩
  let _ := extendedMulAction d
  obtain ⟨S, -, hScard, hS⟩ := B0198.Moment.exists_small_spanning_subset
    (fun i : LargePosition H P => ((s i.1, 1) : Residue D d.lattice 1 × ZMod D.p))
    Set.univ hspan
  let N := (Finset.univ : Finset (LargePosition H P)).filter
    fun j => ∃ i ∈ S, ¬ IsFarP H Dstar i.1.1 j.1.1
  have hN : ∀ j : LargePosition H P, j ∉ N → ∀ i ∈ S, IsFarP H Dstar i.1.1 j.1.1 := by
    intro j hj i hi
    by_contra hn
    exact hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hi, hn⟩)
  have hNcard : N.card ≤ S.card * W := by
    have hsub : N ⊆ S.biUnion fun i => (Finset.univ : Finset (LargePosition H P)).filter
        fun j => ¬ IsFarP H Dstar i.1.1 j.1.1 := by
      intro j hj
      obtain ⟨i, hi, hn⟩ := (Finset.mem_filter.1 hj).2
      exact Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_filter.2 ⟨Finset.mem_univ _, hn⟩⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ => ?_)).trans (by rw [smul_eq_mul])
    have h := hnear i
    rw [← Set.ncard_coe_finset, Finset.coe_filter]
    simpa only [Finset.mem_univ, true_and] using h
  have h := (matchingOdd_applied hmo d (Dstar := Dstar) hγ s S hS).2 N hN
  refine h.trans (Nat.pow_le_pow_right hμ ?_)
  have : S.card * W ≤ σ * W := Nat.mul_le_mul_right _ hScard
  calc S.card + N.card ≤ σ + σ * W := Nat.add_le_add hScard (hNcard.trans this)
    _ = σ * (W + 1) := by ring

open scoped Classical in
theorem card_missing_le (hmo : Algebra.MatchingOdd) (d : LowDatum D) {H Dstar : ℝ}
    {P : Finset (PrimeIdeal D.F)} {γ : PrimeIdeal D.F → ZMod D.p} (hγ : ∀ q : P, γ q.1 ≠ 0)
    {c₂ β : ℝ} (hc₂ : 0 < c₂)
    (hwin : ∀ t : ℝ, (({p ∈ (↑P : Set (PrimeIdeal D.F)) | t ≤ logLevel H p ∧
      logLevel H p ≤ t + c₂}).ncard : ℝ) ≤ β)
    (W : ℕ) (hW : ((⌈2 * Dstar / c₂⌉₊ + 1 : ℕ) : ℝ) * β ≤ W)
    (J : Finset P) (hJ : ∀ q ∈ J, IsSplitIn (K1 d) q.1) (w : Residue D d.lattice 1)
    (a : PrimeIdeal D.F → Residue D d.lattice 1 → Prop)
    (ha : ∀ q ∈ J, IsLargePrime H q.1 ∧ ∀ v, a q.1 v → v ≠ w)
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p) :
    ((labelSet d H P γ zS ∩ labelFilter H a).ncard : ℝ) *
        ∏ i : LargePosition H P, (kernelCard d i.1.1 : ℝ) ≤
      Fintype.card (Residue D d.lattice 1) * (∏ q : P, (kernelCard d q.1 : ℝ)) *
          (1 - 1 / (Fintype.card (Residue D d.lattice 1) : ℝ)) ^ J.card *
          (Fintype.card (Residue D d.lattice 1 →+ ZMod D.p) : ℝ) ^
            (Nat.card (Set (Residue D d.lattice 1 × ZMod D.p)) * (W + 1)) +
        offMatchingOn d H P γ Dstar a zS := by
  set μ := Fintype.card (Residue D d.lattice 1 →+ ZMod D.p)
  set σ := Nat.card (Set (Residue D d.lattice 1 × ZMod D.p))
  set Ff := (Set.toFinite (fullLabels d H P γ zS)).toFinset.filter
    (fun s => s ∈ labelFilter H a)
  have h1 := card_labelSet_filter_mul_le d H P γ Dstar a zS
  have h2 : ∑ s ∈ Ff, (((dualTuples d H P).filter fun l =>
      l ∈ matchingSet d H P γ Dstar s).card : ℝ) ≤ (Ff.card : ℝ) * (μ : ℝ) ^ (σ * (W + 1)) := by
    have h := Finset.sum_le_card_nsmul Ff (fun s => (((dualTuples d H P).filter fun l =>
      l ∈ matchingSet d H P γ Dstar s).card : ℝ)) ((μ : ℝ) ^ (σ * (W + 1))) fun s hs => by
        have hs' := (Set.Finite.mem_toFinset _).1 (Finset.mem_filter.1 hs).1
        exact_mod_cast card_matching_le_of_full hmo d hγ hc₂ hwin W hW hs'
    rwa [nsmul_eq_mul] at h
  have h3 : (Ff.card : ℝ) ≤
      ({s | s ∈ smallLabels d H P γ zS ∧ ∃ v, ∀ q ∈ J, s q ≠ v}.ncard : ℝ) := by
    have hsub : (↑Ff : Set (P → Residue D d.lattice 1)) ⊆
        {s | s ∈ smallLabels d H P γ zS ∧ ∃ v, ∀ q ∈ J, s q ≠ v} := by
      intro s hs
      rw [Finset.coe_filter] at hs
      obtain ⟨hsF, hsa⟩ := hs
      have hs' := (Set.Finite.mem_toFinset _).1 hsF
      refine ⟨hs'.1, w, fun q hq => ?_⟩
      obtain ⟨hl, hv⟩ := ha q hq
      exact hv _ (hsa q hl)
    have h := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset] at h
    exact_mod_cast h
  have h4 := card_missing_smallLabels_le d H P γ zS J hJ
  have hμ0 : (0 : ℝ) ≤ (μ : ℝ) ^ (σ * (W + 1)) := pow_nonneg (Nat.cast_nonneg _) _
  calc _ ≤ _ := h1
    _ ≤ (Ff.card : ℝ) * (μ : ℝ) ^ (σ * (W + 1)) + offMatchingOn d H P γ Dstar a zS := by
        linarith
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_right (h3.trans h4) hμ0
        linarith

end B0199.Moment.Main
