module

public import B0199.Moment.Arith.BoundaryWeights
public import B0198.Moment.Arith.SplitCounts

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField Filter Topology Asymptotics
open scoped Pointwise Classical

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F] {L : Type} [Field L]
  [Algebra F L] [IsAlgClosure F L]

variable (L) in
theorem frobenius_mem_decomposition (q : PrimeIdeal F) (φ : Gal(L/F))
    (hφ : IsFrobenius L q (primeAbove L q) φ) : φ ∈ decomposition L (.inl q) := by
  obtain ⟨hP, hlies⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := L) q
  set P := primeAbove L q with hPdef
  have hq : q.asIdeal.IsMaximal := q.isMaximal
  have hcomap : (P.comap (algebraMap (𝓞 F) (𝓞 L))).IsMaximal := by
    have e := Ideal.over_def P q.asIdeal
    rw [Ideal.under] at e
    rw [← e]
    exact hq
  have hmax : P.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap _
    (fun x => (NumberField.RingOfIntegers.isIntegral x).tower_top) P hcomap
  have hφP : ∀ w ∈ P, φ • w ∈ P := by
    intro w hw
    have h1 := hφ w
    have h2 : w ^ Nat.card (𝓞 F ⧸ q.asIdeal) ∈ P :=
      Ideal.pow_mem_of_mem P hw _ (Nat.card_pos (α := 𝓞 F ⧸ q.asIdeal))
    have := P.add_mem h1 h2
    rwa [sub_add_cancel] at this
  have hle : P ≤ φ⁻¹ • P := by
    intro w hw
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
    exact hφP w hw
  have hne : φ⁻¹ • P ≠ ⊤ := by
    intro htop
    have h1 : (1 : 𝓞 L) ∈ φ⁻¹ • P := htop ▸ Submodule.mem_top
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, smul_one] at h1
    exact hP.ne_top ((Ideal.eq_top_iff_one P).mpr h1)
  have heq : P = φ⁻¹ • P := hmax.eq_of_le hne hle
  rw [decomposition, MulAction.mem_stabilizer_iff]
  calc φ • P = φ • (φ⁻¹ • P) := by rw [← heq]
    _ = P := smul_inv_smul φ P

variable (p) in
theorem norm_mod_of_split (q : PrimeIdeal F) (hq : (p : 𝓞 F) ∉ q.asIdeal)
    (K : IntermediateField F L) (hK : ∀ x : L, x ^ p = 1 → x ∈ K)
    (hs : ∀ g ∈ decomposition L (.inl q), g ∈ K.fixingSubgroup) :
    Ideal.absNorm q.asIdeal ≡ 1 [MOD p] := by
  obtain ⟨hP, hlies⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := L) q
  set P := primeAbove L q with hPdef
  have hpos := (Fact.out : p.Prime).pos
  have hpP : (p : 𝓞 L) ∉ P := p_notMem_of_liesOver p q hq _
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  have : NeZero (p : L) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L p
  obtain ⟨φ, hφ⟩ := B0198.RamifiedCharacters.absolute_frobenius F L q P hP hlies
  set N := Nat.card (𝓞 F ⧸ q.asIdeal) with hN
  have hζint : IsIntegral ℤ ζ :=
    IsIntegral.of_pow hpos (by rw [hζ.pow_eq_one]; exact isIntegral_one)
  let z : 𝓞 L := ⟨ζ, hζint⟩
  have hz : z ^ p = 1 := RingOfIntegers.ext (by exact hζ.pow_eq_one)
  have hφz : (φ • z) ^ p = 1 := by rw [← smul_pow', hz, smul_one]
  have hzN : (z ^ N) ^ p = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]
  have hφζ : φ ζ = ζ ^ N := by
    have e := root_eq_of_sub_mem p P hpP (z ^ N) (φ • z) hzN hφz (hφ z)
    exact congrArg (fun w : 𝓞 L => (w : L)) e
  have hφK : φ ∈ K.fixingSubgroup := hs φ (frobenius_mem_decomposition L q φ hφ)
  have hfix : φ ζ = ζ := (IntermediateField.mem_fixingSubgroup_iff K φ).mp hφK ζ
    (hK ζ hζ.pow_eq_one)
  have hN1 : 1 ≤ N := Nat.card_pos (α := 𝓞 F ⧸ q.asIdeal)
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (Fact.out : p.Prime).ne_zero
  have h2 : ζ ^ (N - 1) = 1 := by
    have e : ζ ^ (N - 1) * ζ = 1 * ζ := by
      rw [← pow_succ, Nat.sub_add_cancel hN1, one_mul, ← hφζ, hfix]
    exact mul_right_cancel₀ hζ0 e
  have hdvd := (hζ.pow_eq_one_iff_dvd (N - 1)).mp h2
  have hmod : N ≡ 1 [MOD p] := ((Nat.modEq_iff_dvd' hN1).mpr hdvd).symm
  rw [hN, B0198.Moment.Arith.card_quotient_eq_absNorm] at hmod
  exact hmod

theorem eventually_log_le_rpow : ∀ᶠ b : ℝ in atTop, 8 * Real.log b ≤ b ^ (0.35 : ℝ) := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 0.35)).bound
    (by norm_num : (0 : ℝ) < 1 / 8)
  filter_upwards [h, eventually_ge_atTop 1] with b hb hb1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hb1),
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hb
  linarith

variable (p L) in
theorem weight_split (S : Finset (PrimeIdeal F))
    (hS : ∀ q : PrimeIdeal F, (p : 𝓞 F) ∈ q.asIdeal → q ∈ S) (K : IntermediateField F L)
    (hK : FiniteDimensional F K ∧ IsGalois F K ∧ ∀ x : L, x ^ p = 1 → x ∈ K)
    (I : ℝ → ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hI : ∀ᶠ b : ℝ in atTop, b ^ (0.35 : ℝ) ≤ (I b).1 ∧ (I b).2 ≤ 0.9 * b ∧
      δ * b ^ (0.35 : ℝ) ≤ (I b).2 - (I b).1) :
    ∀ M : ℕ, ∃ A : ℝ, ∀ᶠ H : ℝ in atTop,
      (∑ᶠ h ∈ {h : Finset (PrimeIdeal F) | setNorm h ≤ H ∧
          ((h.filter fun q => Real.exp (Real.log (Real.log H) ^ 8) < primeNorm q ∧
            (I (Real.log (Real.log H))).1 ≤ B0198.Moment.Arith.loglogLevel
              (Real.exp (Real.log (Real.log H) ^ 8))
              (1 + Real.exp (-Real.log (Real.log H) ^ 2)) q ∧
            B0198.Moment.Arith.loglogLevel (Real.exp (Real.log (Real.log H) ^ 8))
              (1 + Real.exp (-Real.log (Real.log H) ^ 2)) q < (I (Real.log (Real.log H))).2 ∧
            ∀ g ∈ decomposition L (.inl q), g ∈ K.fixingSubgroup).card : ℝ) <
          ((I (Real.log (Real.log H))).2 - (I (Real.log (Real.log H))).1) /
            (8 * Module.finrank F K)}, supportWeight p S h) *
        Real.log (Real.log H) ^ M ≤ A * scale p F L H := by
  obtain ⟨hfd, hgal, hμ⟩ := hK
  have : NumberField K := NumberField.of_module_finite F K
  obtain ⟨CK, hCK, hsplit⟩ := splitReciprocals F K
  obtain ⟨C₄, hC₄, -, -, -, h4⟩ := weightedSupportCounts p F L S hS
  set D := (Module.finrank F K : ℝ) with hD
  have hD1 : 1 ≤ D := Nat.one_le_cast.mpr (Module.finrank_pos (R := F) (M := K))
  set s0 := (S.card : ℝ) with hs0
  have hs00 : 0 ≤ s0 := Nat.cast_nonneg _
  set E := 2 / D + 2 * CK + s0 with hE
  set c := δ / (8 * D) with hc
  have hc0 : 0 < c := by positivity
  intro M
  refine ⟨C₄ * Real.exp 1 * Real.exp (E / 4) * ((3 * M).factorial * (1 / c) ^ (3 * M)), ?_⟩
  have hb : Tendsto (fun H : ℝ => Real.log (Real.log H)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hroot : Tendsto (fun b : ℝ => b ^ (0.35 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop 3, hb.eventually_ge_atTop 2, hb.eventually hI,
    hb.eventually eventually_log_le_rpow, hb.eventually (hroot.eventually_ge_atTop 2)]
    with H hH3 hb2 hIH hE3H hxx2
  have hsc : 0 ≤ scale p F L H := scale_nonneg p L (by linarith)
  set b := Real.log (Real.log H) with hbdef
  set Z := Real.exp (b ^ 8) with hZdef
  set θ := 1 + Real.exp (-b ^ 2) with hθdef
  obtain ⟨hZ, hθ1, hθ2⟩ := cell_parameters hb2
  set u := (I b).1 with hu
  set v := (I b).2 with hv
  obtain ⟨hub, hvb, hvu⟩ := hIH
  have hb0 : 0 ≤ b := by linarith
  have hH0 : 0 < H := by linarith
  have hlogH0 : 0 < Real.log H := Real.log_pos (by linarith)
  have hexpb : Real.exp b = Real.log H := Real.exp_log hlogH0
  set xx := b ^ (0.35 : ℝ) with hxx
  have hu2 : 2 ≤ u := le_trans hxx2 hub
  have hxx0 : 0 ≤ xx := by linarith
  have hvu0 : 0 ≤ v - u := le_trans (mul_nonneg hδ.le hxx0) hvu
  set Y₁ := Real.exp (Real.exp (u + 1)) with hY₁
  set Y₂ := Real.exp (Real.exp (v - 1)) with hY₂
  have hee : ∀ t : ℝ, 1 ≤ t → (3 : ℝ) ≤ Real.exp (Real.exp t) := by
    intro t ht
    have h1 := Real.add_one_le_exp t
    have h2 := Real.add_one_le_exp (Real.exp t)
    linarith
  have hY₁3 : (3 : ℝ) ≤ Y₁ := hee _ (by linarith)
  have hY₂3 : (3 : ℝ) ≤ Y₂ := hee _ (by linarith)
  have hZY₁ : Z ≤ Y₁ := by
    rw [hZdef, hY₁]
    apply Real.exp_le_exp.mpr
    have hb8 : b ^ 8 = Real.exp (8 * Real.log b) := by
      rw [show (8 : ℝ) * Real.log b = Real.log (b ^ 8) by rw [Real.log_pow]; norm_num,
        Real.exp_log (pow_pos (by linarith) 8)]
    rw [hb8]
    apply Real.exp_le_exp.mpr
    linarith
  have hY₂H : Y₂ ≤ H := by
    rw [hY₂]
    have h1 : Real.exp (v - 1) ≤ Real.log H := by
      rw [← hexpb]
      exact Real.exp_le_exp.mpr (by linarith)
    calc Real.exp (Real.exp (v - 1)) ≤ Real.exp (Real.log H) := Real.exp_le_exp.mpr h1
      _ = H := Real.exp_log hH0
  have hlev := fun q : PrimeIdeal F =>
    B0198.Moment.Arith.loglogLevel_bounds (F := F) hZ hθ1 hθ2 q
  set mine : PrimeIdeal F → Prop := fun q => Z < primeNorm q ∧
    u ≤ B0198.Moment.Arith.loglogLevel Z θ q ∧ B0198.Moment.Arith.loglogLevel Z θ q < v ∧
    ∀ g ∈ decomposition L (.inl q), g ∈ K.fixingSubgroup with hmine
  set Q : Set (PrimeIdeal F) := {q | IsAllowed p S q ∧ mine q} with hQ
  have hQa : ∀ q ∈ Q, IsAllowed p S q := fun q hq => hq.1
  set l := ⌈(v - u) / (8 * D)⌉₊ with hl
  have hl1 : (l : ℝ) < (v - u) / (8 * D) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmono := weight_mono p S (H := H) hH0.le
    (R := fun h => ((h.filter mine).card : ℝ) < (v - u) / (8 * D))
    (R' := fun h => (h.filter (· ∈ Q)).card < l)
    (fun h _ hR => by
      have hsub : h.filter (· ∈ Q) ⊆ h.filter mine := fun q hq => by
        rw [Finset.mem_filter] at hq ⊢
        exact ⟨hq.1, hq.2.2⟩
      have h1 : ((h.filter (· ∈ Q)).card : ℝ) < l :=
        lt_of_le_of_lt (by exact_mod_cast Finset.card_le_card hsub)
          (lt_of_lt_of_le hR (Nat.le_ceil _))
      exact_mod_cast h1)
  have key := h4 Q l H hH3 hQa
  have hnn : ∀ q : PrimeIdeal F, 0 ≤ (primeNorm q)⁻¹ :=
    fun q => (inv_pos.mpr (primeNorm_pos q)).le
  set V := (primesUpTo F Y₂).filter fun q => q ∉ S ∧ splitsCompletely K q ∧ Y₁ < primeNorm q
    with hV
  set σ := ∑ q ∈ V, (primeNorm q)⁻¹ with hσdef
  have hσ0 : 0 ≤ σ := Finset.sum_nonneg fun q _ => hnn q
  have hσ : (v - u - 2) / D - 2 * CK - s0 ≤ σ := by
    set A := (primesUpTo F Y₂).filter fun q => splitsCompletely K q with hA
    have h1 := Finset.sum_filter_add_sum_filter_not A (fun q => q ∈ S) (fun q => (primeNorm q)⁻¹)
    set B := A.filter fun q => q ∉ S with hB
    have h2 := Finset.sum_filter_add_sum_filter_not B (fun q => Y₁ < primeNorm q)
      (fun q => (primeNorm q)⁻¹)
    have h3 : ∑ q ∈ A.filter (fun q => q ∈ S), (primeNorm q)⁻¹ ≤ s0 := by
      calc _ ≤ ∑ q ∈ S, (primeNorm q)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => (Finset.mem_filter.mp hq).2)
              (fun q _ _ => hnn q)
        _ ≤ ∑ q ∈ S, (1 : ℝ) := Finset.sum_le_sum fun q _ =>
            inv_le_one_of_one_le₀ (le_trans (by norm_num) (primeNorm_two_le q))
        _ = s0 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have h4' : ∑ q ∈ B.filter (fun q => Y₁ < primeNorm q), (primeNorm q)⁻¹ ≤ σ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun q _ _ => hnn q)
      intro q hq
      obtain ⟨hqB, hq1⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqA, hqS⟩ := Finset.mem_filter.mp hqB
      obtain ⟨hq2, hqsc⟩ := Finset.mem_filter.mp hqA
      exact Finset.mem_filter.mpr ⟨hq2, hqS, hqsc, hq1⟩
    have h5 : ∑ q ∈ B.filter (fun q => ¬ Y₁ < primeNorm q), (primeNorm q)⁻¹ ≤
        reciprocalSum (K := F) (splitsCompletely K) Y₁ := by
      unfold reciprocalSum
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun q _ _ => hnn q)
      intro q hq
      obtain ⟨hqB, hq1⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqA, -⟩ := Finset.mem_filter.mp hqB
      obtain ⟨-, hqsc⟩ := Finset.mem_filter.mp hqA
      exact Finset.mem_filter.mpr ⟨(mem_primesUpTo (by linarith) q).mpr (not_lt.mp hq1), hqsc⟩
    have h7 := (abs_le.mp (hsplit Y₂ hY₂3)).1
    have h8 := (abs_le.mp (hsplit Y₁ hY₁3)).2
    have h6 : reciprocalSum (K := F) (splitsCompletely K) Y₂ = ∑ q ∈ A, (primeNorm q)⁻¹ := rfl
    rw [hY₂, Real.log_exp, Real.log_exp] at h7
    rw [hY₁, Real.log_exp, Real.log_exp] at h8
    have h9 : (v - u - 2) / D = (v - 1) / D - (u + 1) / D := by ring
    rw [← hY₂] at h7
    rw [← hY₁] at h8
    linarith
  have hVQ : ∀ q ∈ V, q ∈ Q ∧ primeNorm q ≤ H := by
    intro q hq
    obtain ⟨hq2, hqS, hqsc, hqY⟩ := Finset.mem_filter.mp hq
    have hqY₂ : primeNorm q ≤ Y₂ := (mem_primesUpTo (by linarith) q).mp hq2
    have hsplitq := B0198.Moment.Arith.decomposition_le_of_split K q hqsc
    have hqp : (p : 𝓞 F) ∉ q.asIdeal := fun h => hqS (hS q h)
    have hll1 : u + 1 < Real.log (Real.log (primeNorm q)) :=
      (Real.lt_log_iff_exp_lt (B0198.Moment.Arith.log_primeNorm_pos q)).mpr
        ((Real.lt_log_iff_exp_lt (primeNorm_pos q)).mpr hqY)
    have hll2 : Real.log (Real.log (primeNorm q)) ≤ v - 1 :=
      B0198.Moment.Arith.loglog_le_of_primeNorm_le hqY₂
    refine ⟨⟨⟨hqS, norm_mod_of_split p q hqp K hμ hsplitq⟩, lt_of_le_of_lt hZY₁ hqY,
      by linarith [(hlev q).1], by linarith [(hlev q).2], hsplitq⟩, hqY₂.trans hY₂H⟩
  set σQ := ∑ᶠ q ∈ {q | q ∈ Q ∧ primeNorm q ≤ H}, (primeNorm q)⁻¹ with hσQdef
  have hσQ : σ ≤ σQ := by
    have hfin : {q | q ∈ Q ∧ primeNorm q ≤ H} = ↑((primesUpTo F H).filter fun q => q ∈ Q) := by
      ext q
      simp [mem_primesUpTo hH0.le, and_comm]
    rw [hσQdef, hfin, finsum_mem_coe_finset]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => Finset.mem_filter.mpr
      ⟨(mem_primesUpTo hH0.le q).mpr (hVQ q hq).2, (hVQ q hq).1⟩) (fun q _ _ => hnn q)
  have hp1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    linarith
  have hexp1 : Real.exp (-(((p : ℝ) - 1) / 4) * σQ) ≤ Real.exp (-(σ / 4)) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hp1 (hσ0.trans hσQ)
    linarith
  have h2l : (2 : ℝ) ^ l ≤ Real.exp ((v - u) / (8 * D) + 1) := by
    calc (2 : ℝ) ^ l ≤ Real.exp 1 ^ l :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) l
      _ = Real.exp l := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ _ := Real.exp_le_exp.mpr hl1.le
  have hcomb : (2 : ℝ) ^ l * Real.exp (-(σ / 4)) ≤
      Real.exp 1 * Real.exp (E / 4) * Real.exp (-((v - u) / (8 * D))) := by
    calc _ ≤ Real.exp ((v - u) / (8 * D) + 1) * Real.exp (-(((v - u - 2) / D - 2 * CK - s0) / 4)) :=
          mul_le_mul h2l (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp 1 * Real.exp (E / 4) * Real.exp (-((v - u) / (8 * D))) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hE]
          congr 1
          ring
  have key' : ∑ᶠ h ∈ {h : Finset (PrimeIdeal F) | setNorm h ≤ H ∧ (h.filter (· ∈ Q)).card < l},
      supportWeight p S h ≤ C₄ * 2 ^ l * Real.exp (-(((p : ℝ) - 1) / 4) * σQ) * scale p F L H := by
    refine le_trans (le_of_eq (finsum_mem_congr ?_ fun _ _ => rfl)) key
    ext h
    simp only [Set.mem_ofPred_eq]
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩ <;> convert h2 using 2 <;> ext q <;> simp
  have hbM0 : 0 ≤ b ^ M := pow_nonneg hb0 M
  have hdecay : Real.exp (-((v - u) / (8 * D))) ≤ Real.exp (-(c * xx)) := by
    apply Real.exp_le_exp.mpr
    rw [neg_le_neg_iff, hc, show δ / (8 * D) * xx = δ * xx / (8 * D) by ring]
    exact div_le_div_of_nonneg_right hvu (by positivity)
  have hbx : b ^ M ≤ xx ^ (3 * M) := by
    have h1 : b ≤ xx ^ 3 := by
      rw [hxx, ← Real.rpow_natCast, ← Real.rpow_mul hb0]
      calc b = b ^ (1 : ℝ) := (Real.rpow_one b).symm
        _ ≤ b ^ ((0.35 : ℝ) * ((3 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [pow_mul]
    exact pow_le_pow_left₀ hb0 h1 M
  have hfin := B0198.Moment.Arith.pow_mul_exp_neg_mul_le hxx0 hc0 (3 * M)
  have hW : (2 : ℝ) ^ l * Real.exp (-(((p : ℝ) - 1) / 4) * σQ) * b ^ M ≤
      Real.exp 1 * Real.exp (E / 4) * ((3 * M).factorial * (1 / c) ^ (3 * M)) := by
    calc _ ≤ (2 : ℝ) ^ l * Real.exp (-(σ / 4)) * b ^ M :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp1 (by positivity)) hbM0
      _ ≤ Real.exp 1 * Real.exp (E / 4) * Real.exp (-((v - u) / (8 * D))) * b ^ M :=
          mul_le_mul_of_nonneg_right hcomb hbM0
      _ ≤ Real.exp 1 * Real.exp (E / 4) * Real.exp (-(c * xx)) * xx ^ (3 * M) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdecay (by positivity)) hbx hbM0 (by positivity)
      _ = Real.exp 1 * Real.exp (E / 4) * (xx ^ (3 * M) * Real.exp (-(c * xx))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hfin (by positivity)
  calc _ ≤ (C₄ * 2 ^ l * Real.exp (-(((p : ℝ) - 1) / 4) * σQ) * scale p F L H) * b ^ M :=
        mul_le_mul_of_nonneg_right (hmono.trans key') hbM0
    _ = C₄ * scale p F L H * ((2 : ℝ) ^ l * Real.exp (-(((p : ℝ) - 1) / 4) * σQ) * b ^ M) := by
        ring
    _ ≤ C₄ * scale p F L H *
        (Real.exp 1 * Real.exp (E / 4) * ((3 * M).factorial * (1 / c) ^ (3 * M))) :=
        mul_le_mul_of_nonneg_left hW (mul_nonneg hC₄.le hsc)
    _ = _ := by ring

end B0199.Moment.Arith
