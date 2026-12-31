module

public import B0198.Moment.Arith.CellCounts
public import B0198.Moment.Arith.EnlargedSet

@[expose] public section

namespace B0198.Moment.Arith

open B0198.Arithmetic B0198.Twists NumberField Finset Filter Topology
open scoped Classical

theorem loglog_zpow_lt {Z ρ : ℝ} (hZ : Real.exp 1 < Z) (hρ : 1 < ρ) {c c' : ℤ} (hc : 0 ≤ c)
    (h : c < c') : Real.log (Real.log (Z * ρ ^ c)) < Real.log (Real.log (Z * ρ ^ c')) := by
  have hZ0 : 0 < Z := lt_trans (Real.exp_pos 1) hZ
  have h1 : Z ≤ Z * ρ ^ c := le_mul_of_one_le_right hZ0.le (one_le_zpow₀ hρ.le hc)
  have h2 : Z * ρ ^ c < Z * ρ ^ c' := mul_lt_mul_of_pos_left (zpow_lt_zpow_right₀ hρ h) hZ0
  have h3 : 1 < Real.log (Z * ρ ^ c) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith
  exact Real.log_lt_log (by linarith) (Real.log_lt_log (by linarith) h2)

theorem eq_of_loglog_zpow_eq {Z ρ : ℝ} (hZ : Real.exp 1 < Z) (hρ : 1 < ρ) {c c' : ℤ}
    (hc : 0 ≤ c) (hc' : 0 ≤ c')
    (h : Real.log (Real.log (Z * ρ ^ c)) = Real.log (Real.log (Z * ρ ^ c'))) : c = c' := by
  rcases lt_trichotomy c c' with hlt | heq | hgt
  · exact absurd h (loglog_zpow_lt hZ hρ hc hlt).ne
  · exact heq
  · exact absurd h (loglog_zpow_lt hZ hρ hc' hgt).ne'

variable {F : Type} [Field F] [NumberField F]

theorem sum_inv_primeNorm_same_cell_le :
    ∃ K : ℝ, 0 < K ∧ ∀ b : ℝ, 2 ≤ b → (Module.finrank ℚ F : ℝ) ≤ b →
      ∀ (P : Finset (PrimeIdeal F)) (p : PrimeIdeal F), Real.exp (b ^ 8) < primeNorm p →
        ∑ q ∈ P.filter (fun q => Real.exp (b ^ 8) < primeNorm q ∧
            cellIndex (Real.exp (b ^ 8)) (1 + Real.exp (-b)) q =
              cellIndex (Real.exp (b ^ 8)) (1 + Real.exp (-b)) p), (primeNorm q)⁻¹ ≤
          K * Real.exp (-b) := by
  obtain ⟨κ, C, hκ, hC, hcell⟩ := sum_inv_primeNorm_cell_le F
  refine ⟨2 * κ + 4 * C, by positivity, fun b hb2 hbn P p hp => ?_⟩
  set Z := Real.exp (b ^ 8) with hZdef
  set ρ := 1 + Real.exp (-b) with hρdef
  have hb8 : (2 : ℝ) ≤ b ^ 8 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hb2 8
    norm_num at this
    linarith
  have hZ0 : 0 < Z := Real.exp_pos _
  have hZ : Real.exp 2 ≤ Z := Real.exp_le_exp.mpr hb8
  have hZ2 : (2 : ℝ) ≤ Z := le_trans (by linarith [Real.add_one_le_exp 2]) hZ
  have hρ1 : 1 < ρ := by linarith [Real.exp_pos (-b)]
  have hρ2 : ρ ≤ 2 := by linarith [Real.exp_le_one_iff.mpr (show -b ≤ 0 by linarith)]
  have hn1 : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  set n := (Module.finrank ℚ F : ℝ) with hndef
  have hτ0 : Z ^ (-1 / n) ≤ Real.exp (-b) := by
    rw [hZdef, ← Real.exp_mul]
    apply Real.exp_le_exp.mpr
    have h7 : b ≤ b ^ 7 := by
      calc b = b ^ 1 := (pow_one b).symm
        _ ≤ b ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h8 : n * b ≤ b ^ 8 := by
      have : b ^ 8 = b ^ 7 * b := by ring
      rw [this]
      nlinarith
    rw [show b ^ 8 * (-1 / n) = -(b ^ 8 / n) by ring, neg_le_neg_iff, le_div_iff₀ (by linarith)]
    linarith
  have hZb : Z⁻¹ ≤ Real.exp (-b) := by
    rw [hZdef, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have : b ≤ b ^ 8 := by
      calc b = b ^ 1 := (pow_one b).symm
        _ ≤ b ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  obtain ⟨hc0, -, -⟩ := cellIndex_bounds hZ0 hρ1 hp
  set Y := Z * ρ ^ cellIndex Z ρ p with hY
  have hZY : Z ≤ Y := le_mul_of_one_le_right hZ0.le (one_le_zpow₀ hρ1.le hc0)
  have h := hcell (P.filter fun q => Z < primeNorm q ∧ cellIndex Z ρ q = cellIndex Z ρ p) Y ρ
    (hZ2.trans hZY) hρ1.le hρ2 (by
      intro q hq
      obtain ⟨-, hq1, hq2⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hlo', hhi'⟩ := cellIndex_bounds hZ0 hρ1 hq1
      rw [hq2] at hlo' hhi'
      refine ⟨hlo', ?_⟩
      rw [zpow_add_one₀ (by linarith)] at hhi'
      rw [hY]
      linarith)
  have h1 : Y ^ (-1 / n) ≤ Z ^ (-1 / n) :=
    Real.rpow_le_rpow_of_nonpos hZ0 hZY (by
      rw [neg_div]
      exact neg_nonpos.mpr (by positivity))
  have h2 : κ / Y ≤ κ * Z⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hZ0 hZY) hκ.le
  have h3 : ρ - 1 = Real.exp (-b) := by rw [hρdef]; ring
  rw [h3] at h
  calc _ ≤ κ * Real.exp (-b) + κ / Y + 4 * C * Y ^ (-1 / n) := h
    _ ≤ κ * Real.exp (-b) + κ * Real.exp (-b) + 4 * C * Real.exp (-b) := by
        gcongr
        · exact h2.trans (mul_le_mul_of_nonneg_left hZb hκ.le)
        · exact h1.trans hτ0
    _ = (2 * κ + 4 * C) * Real.exp (-b) := by ring

theorem rapidlyDecreasing_cell_levels (S : Finset (PrimeIdeal F))
    (hS : ∀ p : PrimeIdeal F, (2 : 𝓞 F) ∈ p.asIdeal → p ∈ S) (k : ℕ) (t : ℕ → ℕ → ℝ) :
    RapidlyDecreasing fun X a =>
      let b := Real.log (Real.log X)
      let Z := Real.exp (b ^ 8)
      let ρ := 1 + Real.exp (-b)
      ∃ p ∈ supportFinset S a, Z < primeNorm p ∧
        ∃ i < k, Real.log (Real.log (Z * ρ ^ cellIndex Z ρ p)) = t X i := by
  obtain ⟨A, hA, hcount⟩ := card_sample_supports_le S hS
  obtain ⟨K, hK, hcell⟩ := sum_inv_primeNorm_same_cell_le (F := F)
  intro M
  refine ⟨A * k * K * M.factorial, ?_⟩
  have hb : Tendsto (fun X : ℕ => Real.log (Real.log X)) atTop atTop :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 ^ 16),
    hb.eventually_ge_atTop (Module.finrank ℚ F : ℝ)] with X hX hbn
  have hb2 : 2 ≤ Real.log (Real.log X) := two_le_loglog hX
  set b := Real.log (Real.log X) with hbdef
  set Z := Real.exp (b ^ 8) with hZdef
  set ρ := 1 + Real.exp (-b) with hρdef
  have hb0 : 0 ≤ b := by linarith
  have hb8 : (2 : ℝ) ≤ b ^ 8 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hb2 8
    norm_num at this
    linarith
  have hZ1 : Real.exp 1 < Z := Real.exp_lt_exp.mpr (by linarith)
  have hZ0 : 0 < Z := Real.exp_pos _
  have hρ1 : 1 < ρ := by linarith [Real.exp_pos (-b)]
  set P := primesUpTo F X with hP
  set R := (sample_finite (F := F) X).toFinset with hR
  set Q : ℕ → Finset (PrimeIdeal F) := fun i =>
    P.filter fun q => Z < primeNorm q ∧ Real.log (Real.log (Z * ρ ^ cellIndex Z ρ q)) = t X i
    with hQ
  have hQsum : ∀ i, ∑ q ∈ Q i, (primeNorm q)⁻¹ ≤ K * Real.exp (-b) := by
    intro i
    rcases (Q i).eq_empty_or_nonempty with he | ⟨p, hp⟩
    · rw [he, Finset.sum_empty]
      positivity
    · obtain ⟨-, hp1, hp2⟩ := Finset.mem_filter.mp hp
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (hcell b hb2 hbn P p hp1)
      · intro q hq
        obtain ⟨hqP, hq1, hq2⟩ := Finset.mem_filter.mp hq
        refine Finset.mem_filter.mpr ⟨hqP, hq1, ?_⟩
        exact eq_of_loglog_zpow_eq hZ1 hρ1 (cellIndex_bounds hZ0 hρ1 hq1).1
          (cellIndex_bounds hZ0 hρ1 hp1).1 (hq2.trans hp2.symm)
      · intro q _ _
        exact (inv_pos.mpr (primeNorm_pos q)).le
  set U := (Finset.range k).biUnion fun i => (Q i).biUnion fun p =>
    R.filter fun a => {p} ⊆ supportFinset S a with hU
  have hsub : {a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧ ∃ p ∈ supportFinset S a,
      Z < primeNorm p ∧ ∃ i < k, Real.log (Real.log (Z * ρ ^ cellIndex Z ρ p)) = t X i} ⊆
      ↑U := by
    rintro a ⟨ha, p, hp, hZp, i, hi, hlev⟩
    refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi,
      Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨?_, hZp, hlev⟩, ?_⟩⟩)
    · exact (mem_primesUpTo (Nat.cast_nonneg X) p).mpr (primeNorm_le_of_mem_support S hS ha hp)
    · refine Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ha, ?_⟩
      exact Finset.singleton_subset_iff.mpr hp
  have hle := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at hle
  have hterm : ∀ p : PrimeIdeal F, ((R.filter fun a => {p} ⊆ supportFinset S a).card : ℝ) ≤
      A * X * (primeNorm p)⁻¹ := by
    intro p
    have he : (↑(R.filter fun a => {p} ⊆ supportFinset S a) : Set (SquareClass F)) =
        {a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧ {p} ⊆ supportFinset S a} := by
      ext a
      rw [Finset.coe_filter]
      show (a ∈ R ∧ _) ↔ (a ∈ sample (Set.univ : Set (SquareClass F)) X ∧ _)
      rw [hR, Set.Finite.mem_toFinset]
    rw [← Set.ncard_coe_finset, he]
    refine (hcount X {p}).trans_eq ?_
    rw [supportNorm, norm_supportIdeal, Finset.prod_singleton, div_eq_mul_inv]
  have hAX : (0 : ℝ) ≤ A * X := by positivity
  have hcard : (U.card : ℝ) ≤ k * (A * X * (K * Real.exp (-b))) := by
    calc (U.card : ℝ) ≤ ∑ i ∈ Finset.range k, (((Q i).biUnion fun p =>
          R.filter fun a => {p} ⊆ supportFinset S a).card : ℝ) := by
          rw [hU]
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ i ∈ Finset.range k, ∑ p ∈ Q i,
          ((R.filter fun a => {p} ⊆ supportFinset S a).card : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ i ∈ Finset.range k, ∑ p ∈ Q i, A * X * (primeNorm p)⁻¹ := by
          apply Finset.sum_le_sum
          intro i _
          exact Finset.sum_le_sum fun p _ => hterm p
      _ = ∑ i ∈ Finset.range k, A * X * ∑ p ∈ Q i, (primeNorm p)⁻¹ := by
          simp only [Finset.mul_sum]
      _ ≤ ∑ i ∈ Finset.range k, A * X * (K * Real.exp (-b)) := by
          apply Finset.sum_le_sum
          intro i _
          exact mul_le_mul_of_nonneg_left (hQsum i) hAX
      _ = k * (A * X * (K * Real.exp (-b))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hbM0 : (0 : ℝ) ≤ b ^ M := pow_nonneg hb0 M
  have he := pow_mul_exp_neg_le hb0 M
  have hAkKX : (0 : ℝ) ≤ A * k * K * X := by positivity
  calc _ ≤ (U.card : ℝ) * b ^ M := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) hbM0
    _ ≤ k * (A * X * (K * Real.exp (-b))) * b ^ M := mul_le_mul_of_nonneg_right hcard hbM0
    _ = A * k * K * X * (b ^ M * Real.exp (-b)) := by ring
    _ ≤ A * k * K * X * M.factorial := mul_le_mul_of_nonneg_left he hAkKX
    _ = A * k * K * M.factorial * X := by ring

theorem tendsto_mass_of_rapidlyDecreasing {Q : ℕ → SquareClass F → Prop}
    (h : RapidlyDecreasing Q) : Tendsto (fun X : ℕ => mass Set.univ (Q X) X) atTop (𝓝 0) := by
  obtain ⟨E, hE⟩ := mass_mul_le Q h 1
  have hb : Tendsto (fun X : ℕ => Real.log (Real.log X)) atTop atTop :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop
  have hE0 : Tendsto (fun X : ℕ => E / Real.log (Real.log X)) atTop (𝓝 0) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => E) atTop (𝓝 E)).div_atTop hb
  refine squeeze_zero' (Eventually.of_forall fun X => ?_) ?_ hE0
  · show 0 ≤ mass Set.univ (Q X) X
    rw [mass_eq_ncard]
    positivity
  · filter_upwards [hE, hb.eventually_gt_atTop 0] with X hX hb0
    rw [pow_one] at hX
    show mass Set.univ (Q X) X ≤ E / Real.log (Real.log X)
    rw [le_div_iff₀ hb0]
    exact hX

theorem interiorEndpointMass : InteriorEndpointMass := by
  intro D k _
  have hS : ∀ p : PrimeIdeal D.F, (2 : 𝓞 D.F) ∈ p.asIdeal → p ∈ enlargedSet D :=
    fun p hp => (isEnlargedAll D).1 (D.dyadic p hp)
  have h := rapidlyDecreasing_cell_levels (enlargedSet D) hS k fun X i =>
    bOf X ^ (0.35 : ℝ) + i * (bOf X ^ (0.45 : ℝ) - bOf X ^ (0.35 : ℝ)) / k
  refine tendsto_mass_of_rapidlyDecreasing (h.mono (Eventually.of_forall fun X a _ ha => ?_))
  obtain ⟨p, hp, i, -, hi, hlev⟩ := ha
  exact ⟨p, (mem_supportFinset _ a p).mpr hp.1, hp.2, i, hi, hlev⟩

end B0198.Moment.Arith
