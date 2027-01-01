module

public import B0199.Moment.Arith.DetectionCharacters
public import B0199.Moment.Arith.DetectionWeights
public import B0199.Moment.Arith.DetectionReciprocals
public import B0199.Moment.Arith.UpperCount
public import B0199.Moment.Arith.SplitWeights

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField IntermediateField Finset Filter
  Topology
open scoped Classical

theorem eventually_detection_scales (S : Finset ℝ) (E c : ℝ) (hc : 0 < c) :
    ∀ᶠ b : ℝ in atTop, 2 ≤ b ∧ b ^ 9 ≤ Real.exp (b / 2) ∧ 2 ≤ Real.exp (b / 2) ∧
      (∀ x ∈ S, x < Real.exp (b ^ 8)) ∧ b ^ E * Real.exp (-c * b) ≤ 1 := by
  have h9 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 9 (1 / 2) (by norm_num)).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hE := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero E c hc).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hexp : Tendsto (fun b : ℝ => Real.exp (b / 2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num))
  have hZ : Tendsto (fun b : ℝ => Real.exp (b ^ 8)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_pow_atTop (by norm_num))
  have hS : ∀ᶠ b : ℝ in atTop, ∀ x ∈ S, x < Real.exp (b ^ 8) :=
    (Filter.eventually_all_finset S).mpr fun x _ => hZ.eventually (eventually_gt_atTop x)
  filter_upwards [h9, hE, hexp.eventually (eventually_ge_atTop 2), hS, eventually_ge_atTop 2]
    with b h9 hE h2 hS hb
  refine ⟨hb, ?_, h2, hS, hE.le⟩
  have hb0 : 0 ≤ b := by linarith
  rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h9
  have hpos := Real.exp_pos (b / 2)
  have e : Real.exp (-(1 / 2) * b) * Real.exp (b / 2) = 1 := by
    rw [← Real.exp_add, show -(1 / 2 : ℝ) * b + b / 2 = 0 by ring, Real.exp_zero]
  have h10 := mul_lt_mul_of_pos_right h9 hpos
  rw [mul_assoc, e, mul_one, one_mul] at h10
  exact h10.le

theorem quotient_large {H b : ℝ} (hH : 3 ≤ H) (hb : b = Real.log (Real.log H)) (hb2 : 2 ≤ b)
    (h9 : b ^ 9 ≤ Real.exp (b / 2)) (h2 : 2 ≤ Real.exp (b / 2)) {F : Type} [Field F]
    [NumberField F] (t : Finset (PrimeIdeal F)) (htZ : ∀ q ∈ t, primeNorm q ≤ Real.exp (b ^ 8))
    (htc : (t.card : ℝ) ≤ b ^ (1 / 10 : ℝ)) :
    Real.exp (Real.exp (b / 2)) ≤ H / setNorm t ∧ Real.exp (b ^ 8) ≤ Real.exp (Real.exp (b / 2)) ∧
      3 ≤ Real.exp (Real.exp (b / 2)) ∧ 1 ≤ H / setNorm t := by
  have hb1 : 1 ≤ b := by linarith
  have hlogH : Real.log H = Real.exp b := by
    have hl : 0 < Real.log H := Real.log_pos (by linarith)
    rw [hb, Real.exp_log hl]
  have ht0 := setNorm_pos t
  have hlogt : Real.log (setNorm t) ≤ b ^ 9 := by
    unfold setNorm
    rw [Real.log_prod (fun q _ => (primeNorm_pos q).ne')]
    have h1 : ∀ q ∈ t, Real.log (primeNorm q) ≤ b ^ 8 := fun q hq => by
      rw [Real.log_le_iff_le_exp (primeNorm_pos q)]
      exact htZ q hq
    have h2 := Finset.sum_le_card_nsmul _ _ _ h1
    rw [nsmul_eq_mul] at h2
    have h3 : (t.card : ℝ) ≤ b := htc.trans (by
      calc b ^ (1 / 10 : ℝ) ≤ b ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hb1 (by norm_num)
        _ = b := Real.rpow_one b)
    have h4 : (t.card : ℝ) * b ^ 8 ≤ b * b ^ 8 := mul_le_mul_of_nonneg_right h3 (by positivity)
    nlinarith
  have hexpb : Real.exp b = Real.exp (b / 2) * Real.exp (b / 2) := by
    rw [← Real.exp_add]
    ring_nf
  have hq : Real.exp (b / 2) ≤ Real.log (H / setNorm t) := by
    rw [Real.log_div (by linarith) ht0.ne', hlogH, hexpb]
    nlinarith
  have hb8 : b ^ 8 ≤ Real.exp (b / 2) := by
    have : b ^ 8 ≤ b ^ 9 := by
      rw [pow_succ]
      exact le_mul_of_one_le_right (by positivity) hb1
    linarith
  have hHt : 0 < H / setNorm t := div_pos (by linarith) ht0
  refine ⟨?_, Real.exp_le_exp.mpr hb8, ?_, ?_⟩
  · rw [← Real.exp_log hHt]
    exact Real.exp_le_exp.mpr hq
  · have a1 := Real.add_one_le_exp (Real.exp (b / 2))
    linarith
  · rw [← Real.exp_log hHt, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)

theorem scale_div_le (p : ℕ) [Fact p.Prime] (F L : Type) [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L] {H N : ℝ} (hN : 1 ≤ N) (hHN : 1 ≤ H / N) :
    scale p F L (H / N) ≤ scale p F L H / N := by
  have hN0 : 0 < N := by linarith
  have hH : 1 ≤ H := by
    have := (le_div_iff₀ hN0).mp hHN
    nlinarith
  have hκ : 0 ≤ kappa p F L - 1 := by linarith [one_le_kappa p F L]
  unfold scale
  have h1 : Real.log (H / N) ^ (kappa p F L - 1) ≤ Real.log H ^ (kappa p F L - 1) := by
    apply Real.rpow_le_rpow (Real.log_nonneg hHN) _ hκ
    exact Real.log_le_log (by linarith) (div_le_self (by linarith) hN)
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hN0]
  exact mul_le_mul_of_nonneg_left h1 (by linarith)

theorem reciprocal_window_le {F : Type} [Field F] [NumberField F] (P : PrimeIdeal F → Prop)
    (Q : Set (PrimeIdeal F)) {Z Y₁ Y : ℝ} (hZ : 0 ≤ Z) (hZY : Z ≤ Y₁) (hY : Y₁ ≤ Y)
    (hQ : ∀ q, Z < primeNorm q → P q → q ∈ Q) :
    reciprocalSum P Y₁ - reciprocalSum P Z ≤
      ∑ᶠ q ∈ {q | q ∈ Q ∧ primeNorm q ≤ Y}, (primeNorm q)⁻¹ := by
  have hY₁ : 0 ≤ Y₁ := hZ.trans hZY
  rw [finsum_primes_eq_sum Q _ (hY₁.trans hY)]
  unfold reciprocalSum
  rw [← sum_filter_add_sum_filter_not ((primesUpTo F Y₁).filter P) (fun q => primeNorm q ≤ Z)]
  have e1 : ((primesUpTo F Y₁).filter P).filter (fun q => primeNorm q ≤ Z) =
      (primesUpTo F Z).filter P := by
    ext q
    simp only [mem_filter, mem_primesUpTo hY₁, mem_primesUpTo hZ]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hZY, h.2⟩, h.1⟩⟩
  rw [e1, add_sub_cancel_left]
  refine sum_le_sum_of_subset_of_nonneg (fun q hq => ?_)
    fun q _ _ => (inv_pos.mpr (primeNorm_pos q)).le
  simp only [mem_filter, mem_primesUpTo hY₁, not_le] at hq
  exact mem_filter.mpr ⟨(mem_primesUpTo (hY₁.trans hY) q).mpr (hq.1.1.trans hY),
    hQ q hq.2 hq.1.2⟩

set_option maxHeartbeats 1000000 in
theorem frobeniusDetectionP : FrobeniusDetectionP := by
  intro p _ hp2 hin F L _ _ _ _ _ S hS K hKf hKg hμ hKS U _ _ _ _ hUK φ hφ
  have : NumberField K := NumberField.of_module_finite F K
  have hKL : IsAlgClosure K L :=
    ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.tower_top (K := F) K⟩
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  have : NeZero (p : L) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  have hμK : ∃ ζ : K, IsPrimitiveRoot ζ p := by
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L p
    exact ⟨⟨ζ, hμ ζ hζ.pow_eq_one⟩, IsPrimitiveRoot.of_map_of_injective (f := algebraMap K L) hζ
      (algebraMap K L).injective⟩
  set d := Module.finrank F K with hd
  have hd0 : 0 < d := Module.finrank_pos
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd0
  obtain ⟨Ca, hCa, -, -, -, h4⟩ := weightedSupportCounts p F L S hS
  obtain ⟨C9, hC9, hprod⟩ := prod_allowed_le p L S hS
  set ZS := B0198.Moment.Arith.primesAbove K S with hZS
  set N₀ := (powerClassSet p K ∅).ncard with hN₀
  set D₀ : ℕ := (N₀ + 1) * p ^ (ZS.card + d) with hD₀
  have hD₀1 : 1 ≤ D₀ := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (Nat.succ_ne_zero _)
    (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  set M₀ := Real.log (Ideal.absNorm (rayModulusP p ZS) : ℝ) with hM₀
  have hM₀0 : 0 ≤ M₀ := by
    apply Real.log_nonneg
    have h0 : Ideal.absNorm (rayModulusP p ZS) ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact rayModulusP_ne_zero ZS
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
  set D₁ : ℝ := M₀ + d * d + 1 with hD₁
  have hp1 : (0 : ℝ) < p - 1 := by
    have := (Fact.out : p.Prime).two_le
    have : (2 : ℝ) ≤ p := by exact_mod_cast this
    linarith
  set c₀ : ℝ := ((p : ℝ) - 1) / (32 * d) with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  set κ := kappa p F L with hκ
  have hκ1 : 1 ≤ κ := one_le_kappa p F L
  set C₂ : ℝ := 2 * Ca * D₀ * Real.exp (((p : ℝ) - 1) * C9 * D₀) with hC₂
  refine ⟨c₀ / 2, C₂ + 1, by positivity, by positivity, ?_⟩
  have hjoint := jointReciprocals_general F K D₁ (by positivity)
  have hbig := eventually_detection_scales (S.image primeNorm) (8 * κ * D₀) (c₀ / 2) (by positivity)
  have hbt : Tendsto (fun H : ℝ => Real.log (Real.log H)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [hbt.eventually (hjoint.and hbig), eventually_ge_atTop 3] with H hHb hH3
  obtain ⟨hJ, hb2, h9, h2, hSZ, hpoly⟩ := hHb
  dsimp only
  set b := Real.log (Real.log H) with hbdef
  set Z := Real.exp (b ^ 8) with hZdef
  have hb1 : 1 ≤ b := by linarith
  have hZ0 : 0 ≤ Z := (Real.exp_pos _).le
  have hSZ' : ∀ q ∈ S, primeNorm q < Z := fun q hq => hSZ _ (mem_image_of_mem _ hq)
  let Zt : Finset (PrimeIdeal F) → Finset (PrimeIdeal K) := fun t =>
    B0198.Moment.Arith.primesAbove K (S ∪ t)
  have hpZt : ∀ t, ∀ w : PrimeIdeal K, (p : 𝓞 K) ∈ w.asIdeal → w ∈ Zt t := by
    intro t w hw
    change w ∈ B0198.Moment.Arith.primesAbove K (S ∪ t)
    rw [B0198.Moment.Arith.mem_primesAbove, mem_union]
    left
    apply hS
    change (p : 𝓞 F) ∈ w.asIdeal.under (𝓞 F)
    rw [Ideal.under_def, Ideal.mem_comap, map_natCast]
    exact hw
  let Θ : Finset (PrimeIdeal F) → Set (PChar p K L) := fun t =>
    {θ | θ.1 ≠ 1 ∧ ∀ w, w ∉ Zt t → ∀ g ∈ (primeAbove L w).inertia Gal(L/K), θ.1 g = 1}
  have hΘ : ∀ t, (Θ t).Finite ∧ (Θ t).ncard ≤ D₀ ^ (1 + t.card) := by
    intro t
    have h1 := encard_unramified_le (L := L) hμK (Zt t)
    have h2 := ncard_powerClassSet_le (p := p) (Zt t)
    have h3 : (Zt t).card ≤ ZS.card + d * t.card := by
      change (B0198.Moment.Arith.primesAbove K (S ∪ t)).card ≤ _
      rw [B0198.Moment.Arith.primesAbove_union]
      exact (card_union_le _ _).trans (Nat.add_le_add_left
        (B0198.Moment.Arith.card_primesAbove_le K t) _)
    have h4' : (powerClassSet p K (Zt t)).ncard ≤ D₀ ^ (1 + t.card) := by
      refine h2.trans ?_
      calc N₀ * p ^ (Zt t).card ≤ N₀ * p ^ (ZS.card + d * t.card) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Fact.out : p.Prime).pos h3)
        _ ≤ ((N₀ + 1) * p ^ ZS.card) * (p ^ d) ^ t.card := by
            rw [pow_add, ← mul_assoc, pow_mul]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
        _ ≤ D₀ * D₀ ^ t.card := by
            apply Nat.mul_le_mul
            · rw [hD₀, pow_add, ← mul_assoc]
              exact Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _)
            · apply Nat.pow_le_pow_left
              rw [hD₀, pow_add]
              have h1 : 1 ≤ (N₀ + 1) * p ^ ZS.card := Nat.one_le_iff_ne_zero.mpr
                (mul_ne_zero (Nat.succ_ne_zero _) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
              calc p ^ d = 1 * p ^ d := (one_mul _).symm
                _ ≤ (N₀ + 1) * p ^ ZS.card * p ^ d := Nat.mul_le_mul_right _ h1
                _ = (N₀ + 1) * (p ^ ZS.card * p ^ d) := by ring
        _ = D₀ ^ (1 + t.card) := by rw [pow_add, pow_one]
    have hsub : Θ t ⊆ {ψ : PChar p K L | ∀ Q : PrimeIdeal K, Q ∉ Zt t →
        ∀ g ∈ (primeAbove L Q).inertia Gal(L/K), ψ.1 g = 1} := fun θ hθ => hθ.2
    have h5 := (Set.encard_le_encard hsub).trans (h1.trans (ENat.natCast_le_natCast.mpr h4'))
    exact Set.encard_le_coe_iff_finite_ncard_le.mp h5
  have hsel : ∀ (t : Finset (PrimeIdeal F)) (θ : PChar p K L), ∃ χ : RayCharacter K,
      θ ∈ Θ t → χ.Nonprincipal ∧ χ.modulus.val = rayModulusP p (Zt t) ∧
        ∀ w, w ∉ Zt t → ∀ φw : Gal(L/K), IsFrobenius L w (primeAbove L w) φw →
          χ.value w.asIdeal = charValue p (θ.1 φw) := by
    intro t θ
    by_cases hθ : θ ∈ Θ t
    · obtain ⟨χ, hχ⟩ := exists_detection_character K hp2 hin hμ θ hθ.1 (Zt t) (hpZt t) hθ.2
      exact ⟨χ, fun _ => hχ⟩
    · exact ⟨B0198.Moment.Arith.principalRayCharacter (rayIdealP p (Zt t)),
        fun h => absurd h hθ⟩
  choose χs hχs using hsel
  let Qs : Finset (PrimeIdeal F) → PChar p K L → Set (PrimeIdeal F) := fun t θ =>
    {q | Z < primeNorm q ∧ detectsP F K (χs t θ) q}
  let T₀ := (primesUpTo F Z).powerset.filter fun t => (t.card : ℝ) ≤ b ^ (1 / 10 : ℝ)
  let J := T₀.sigma fun t => (hΘ t).1.toFinset
  have hstep1 : ∑ᶠ h ∈ {h : Finset (PrimeIdeal F) | setNorm h ≤ H ∧
        ((h.filter fun q => primeNorm q ≤ Z).card : ℝ) ≤ b ^ (1 / 10 : ℝ) ∧
        ∃ z : Gal(L/F) → U, IsLocallyConstant z ∧ (∀ g g', z (g * g') = z g + g • z g') ∧
          (∃ g ∈ K.fixingSubgroup, z g ≠ 0) ∧
          (∀ q : PrimeIdeal F, q ∉ S → (q ∉ h ∨ Z < primeNorm q) →
            ∀ g ∈ (primeAbove L q).inertia Gal(L/F), z g = 0) ∧
          ∀ q ∈ h, Z < primeNorm q → decomposition L (.inl q) ≤ K.fixingSubgroup →
            z (φ q) = 0}, supportWeight p S h ≤
      ∑ j ∈ J, ∑ᶠ h ∈ {h : Finset (PrimeIdeal F) | setNorm h ≤ H ∧
        (h.filter fun q => primeNorm q ≤ Z) = j.1 ∧ ∀ q ∈ h, q ∉ Qs j.1 j.2},
          supportWeight p S h := by
    refine le_trans (weight_mono p S (by linarith) ?_) (weight_biUnion_le p S (by linarith) J
      (fun j h => (h.filter fun q => primeNorm q ≤ Z) = j.1 ∧ ∀ q ∈ h, q ∉ Qs j.1 j.2))
    rintro h - ⟨hsmall, z, hzl, hz, ⟨g₀, hg₀, hz0⟩, hzI, hzφ⟩
    set t := h.filter fun q => primeNorm q ≤ Z with htdef
    obtain ⟨θ, ℓ, hθ1, hθ⟩ := exists_character_of_crossed (p := p) K hUK z hzl hz g₀ hg₀ hz0
    have hθΘ : θ ∈ Θ t := by
      refine ⟨hθ1, fun w hw => ?_⟩
      have hw' : B0198.Moment.Arith.primeBelow K w ∉ S ∪ t := by
        change w ∉ B0198.Moment.Arith.primesAbove K (S ∪ t) at hw
        rwa [B0198.Moment.Arith.mem_primesAbove] at hw
      rw [mem_union, not_or] at hw'
      refine crossed_character_unramified K hUK z hz θ ℓ hθ w (hKS _ hw'.1) ?_
      refine hzI _ hw'.1 ?_
      by_cases hqh : B0198.Moment.Arith.primeBelow K w ∈ h
      · right
        by_contra hle
        exact hw'.2 (mem_filter.mpr ⟨hqh, not_lt.mp hle⟩)
      · exact Or.inl hqh
    refine ⟨⟨t, θ⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr fun q hq =>
      (mem_primesUpTo hZ0 q).mpr (mem_filter.mp hq).2, hsmall⟩, (hΘ t).1.mem_toFinset.mpr hθΘ⟩,
      rfl, ?_⟩
    rintro q hqh ⟨hqZ, hsplit, w, hw, hχw⟩
    have hqS : q ∉ S := fun h => by linarith [hSZ' q h]
    have := hw.2
    have hwq : B0198.Moment.Arith.primeBelow K w = q :=
      B0198.Moment.Arith.primeBelow_eq_of_liesOver K w q
    have hqt : q ∉ t := fun h => by linarith [(mem_filter.mp h).2]
    have hwZ : w ∉ Zt t := by
      change w ∉ B0198.Moment.Arith.primesAbove K (S ∪ t)
      rw [B0198.Moment.Arith.mem_primesAbove, hwq, mem_union, not_or]
      exact ⟨hqS, hqt⟩
    have hdec := B0198.Moment.Arith.decomposition_le_of_split K q hsplit
    have hzφq : z (φ q) = 0 := hzφ q hqh hqZ hdec
    obtain ⟨φw, hφw⟩ := B0198.RamifiedCharacters.absolute_frobenius K L w _
      (B0198.RamifiedCharacters.primeAbove_spec w).1
      (B0198.RamifiedCharacters.primeAbove_spec w).2
    have hθφ := crossed_character_split K hUK z hz θ ℓ hθ q hsplit (φ q) (hφ q) hzφq w hwq
      (hθΘ.2 w hwZ) φw hφw
    have hval := (hχs t θ hθΘ).2.2 w hwZ φw hφw
    rw [hval, hθφ, charValue_one] at hχw
    exact hχw rfl
  have hterm : ∀ j ∈ J, ∑ᶠ h ∈ {h : Finset (PrimeIdeal F) | setNorm h ≤ H ∧
      (h.filter fun q => primeNorm q ≤ Z) = j.1 ∧ ∀ q ∈ h, q ∉ Qs j.1 j.2},
        supportWeight p S h ≤
      2 * Ca * Real.exp (-c₀ * b) * scale p F L H *
        (supportWeight p S j.1 / setNorm j.1) := by
    rintro ⟨t, θ⟩ hj
    obtain ⟨htT, hθt⟩ := mem_sigma.mp hj
    obtain ⟨htP, htc⟩ := mem_filter.mp htT
    have hθΘ : θ ∈ Θ t := (hΘ t).1.mem_toFinset.mp hθt
    obtain ⟨hnp, hmod, -⟩ := hχs t θ hθΘ
    have htZ : ∀ q ∈ t, primeNorm q ≤ Z := fun q hq =>
      (mem_primesUpTo hZ0 q).mp (mem_powerset.mp htP hq)
    obtain ⟨hY₁, hZY₁, hY₁3, hHt1⟩ := quotient_large hH3 hbdef hb2 h9 h2 t htZ htc
    have ht1 := one_le_setNorm t
    have hstep := weight_small_part_le p S t (Qs t θ) (Z := Z) (by linarith : (0 : ℝ) ≤ H)
    have hallow : ∀ q ∈ Qs t θ, IsAllowed p S q := by
      rintro q ⟨hqZ, hsplit, -⟩
      have hqS : q ∉ S := fun h => by linarith [hSZ' q h]
      exact ⟨hqS, norm_mod_of_split p q (fun h => hqS (hS q h)) K hμ
        (B0198.Moment.Arith.decomposition_le_of_split K q hsplit)⟩
    have hc4 := h4 (Qs t θ) 1 (H / setNorm t) (by linarith) hallow
    set t' := t.filter (· ∉ S) with ht'
    have hSt : S ∪ t = S ∪ t' := by
      ext q
      simp only [mem_union, ht', mem_filter]
      tauto
    have hlogmod : Real.log (idealNorm (χs t θ).modulus) ≤ D₁ * b ^ 9 := by
      have hmod' : idealNorm (χs t θ).modulus =
          (Ideal.absNorm (rayModulusP p (B0198.Moment.Arith.primesAbove K (S ∪ t'))) : ℝ) := by
        unfold idealNorm
        rw [hmod]
        change (Ideal.absNorm (rayModulusP p (B0198.Moment.Arith.primesAbove K (S ∪ t))) : ℝ) = _
        rw [hSt]
      rw [hmod']
      have hb8 : (0 : ℝ) ≤ b ^ 8 := by positivity
      have hl := log_absNorm_rayModulusP_le (p := p) K S t' hS
        (fun q hq => (mem_filter.mp hq).2) (b ^ 8) hb8 (fun q hq => by
          rw [Real.log_le_iff_le_exp (primeNorm_pos q)]
          exact htZ q (mem_filter.mp hq).1)
      have hcard : (t'.card : ℝ) ≤ b := by
        have h1 : (t'.card : ℝ) ≤ t.card := by exact_mod_cast card_filter_le _ _
        refine h1.trans (htc.trans ?_)
        calc b ^ (1 / 10 : ℝ) ≤ b ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hb1 (by norm_num)
          _ = b := Real.rpow_one b
      have hdd : ((d * t'.card : ℕ) : ℝ) * (d * b ^ 8) ≤ d * d * b ^ 9 := by
        push_cast
        have hd0' : (0 : ℝ) ≤ d := Nat.cast_nonneg _
        have : (t'.card : ℝ) * b ^ 8 ≤ b ^ 9 := by
          rw [show b ^ 9 = b * b ^ 8 by ring]
          exact mul_le_mul_of_nonneg_right hcard hb8
        nlinarith [mul_nonneg hd0' hd0']
      have hb9 : (1 : ℝ) ≤ b ^ 9 := one_le_pow₀ hb1
      rw [← hM₀] at hl
      rw [hD₁]
      have hM9 := mul_le_mul_of_nonneg_left hb9 hM₀0
      have hb90 : (0 : ℝ) ≤ b ^ 9 := by positivity
      linarith [hM9, hdd, hl, hb90]
    have hjt := hJ (χs t θ) hnp hlogmod
    have hwin := reciprocal_window_le (detectsP F K (χs t θ)) (Qs t θ) hZ0 hZY₁ hY₁
      (fun q hq hd => ⟨hq, hd⟩)
    have hsum : b / (8 * d) ≤ ∑ᶠ q ∈ {q | q ∈ Qs t θ ∧ primeNorm q ≤ H / setNorm t},
        (primeNorm q)⁻¹ := hjt.trans hwin
    have hexp : Real.exp (-(((p : ℝ) - 1) / 4) * ∑ᶠ q ∈ {q | q ∈ Qs t θ ∧
        primeNorm q ≤ H / setNorm t}, (primeNorm q)⁻¹) ≤ Real.exp (-c₀ * b) := by
      apply Real.exp_le_exp.mpr
      have : c₀ * b = ((p : ℝ) - 1) / 4 * (b / (8 * d)) := by
        rw [hc₀]
        field_simp
        ring
      have h := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ ((p : ℝ) - 1) / 4)
      linarith
    have hsc := scale_div_le p F L ht1 hHt1
    have hw0 := supportWeight_nonneg p S t
    have hsc0 : 0 ≤ scale p F L (H / setNorm t) := scale_nonneg p L hHt1
    have hA0 : (0 : ℝ) ≤ Ca * 2 ^ 1 := by positivity
    have hinner := mul_le_mul (mul_le_mul_of_nonneg_left hexp hA0) hsc hsc0
      (mul_nonneg hA0 (Real.exp_pos _).le)
    have hchain := mul_le_mul_of_nonneg_left (hc4.trans hinner) hw0
    refine hstep.trans (le_trans ?_ (le_of_le_of_eq hchain (by ring)))
    convert le_refl _ using 3
  refine hstep1.trans ((sum_le_sum hterm).trans ?_)
  rw [← mul_sum]
  have hSig : ∑ j ∈ J, supportWeight p S j.1 / setNorm j.1 ≤
      ∑ t ∈ (primesUpTo F Z).powerset, (D₀ : ℝ) ^ (1 + t.card) *
        (supportWeight p S t / setNorm t) := by
    rw [sum_sigma]
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset (fun t : Finset (PrimeIdeal F) =>
      (t.card : ℝ) ≤ b ^ (1 / 10 : ℝ)) _) fun t _ _ => ?_).trans' ?_
    · exact mul_nonneg (by positivity) (div_nonneg (supportWeight_nonneg p S t)
        (setNorm_pos t).le)
    · refine sum_le_sum fun t _ => ?_
      simp only [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (supportWeight_nonneg p S t)
        (setNorm_pos t).le)
      rw [← Set.ncard_eq_toFinset_card _ (hΘ t).1]
      exact_mod_cast (hΘ t).2
  have hP := sum_smallParts_le p S (primesUpTo F Z) D₀
  have hZ3 : 3 ≤ Z := by
    have a1 := Real.add_one_le_exp (b ^ 8)
    have : (2 : ℝ) ≤ b ^ 8 := by nlinarith [one_le_pow₀ (n := 7) hb1]
    linarith
  have hpr := hprod Z hZ3
  have hlogZ : Real.log Z = b ^ 8 := Real.log_exp _
  rw [hlogZ] at hpr
  have hpr0 : 0 ≤ ∏ q ∈ primesUpTo F Z, (1 + allowedWeight p S q / primeNorm q) :=
    prod_nonneg fun q _ => by
      have := allowedWeight_nonneg p S q
      have := primeNorm_pos q
      positivity
  have hpow : (∏ q ∈ primesUpTo F Z, (1 + allowedWeight p S q / primeNorm q)) ^ D₀ ≤
      Real.exp (((p : ℝ) - 1) * C9 * D₀) * b ^ (8 * κ * D₀) := by
    refine (pow_le_pow_left₀ hpr0 hpr D₀).trans (le_of_eq ?_)
    have hb0 : 0 ≤ b := by linarith
    have e1 : ((b ^ 8) ^ κ) ^ D₀ = b ^ (8 * κ * D₀) := by
      rw [← Real.rpow_natCast ((b ^ 8) ^ κ) D₀, ← Real.rpow_mul (by positivity),
        show (b ^ 8 : ℝ) = b ^ ((8 : ℕ) : ℝ) by norm_cast, ← Real.rpow_mul hb0]
      congr 1
      push_cast
      ring
    have e2 : Real.exp (((p : ℝ) - 1) * C9) ^ D₀ = Real.exp (((p : ℝ) - 1) * C9 * D₀) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [mul_pow, e1, e2]
  have hscale0 : 0 ≤ scale p F L H := scale_nonneg p L (by linarith)
  have hfin : ∑ j ∈ J, supportWeight p S j.1 / setNorm j.1 ≤
      D₀ * (Real.exp (((p : ℝ) - 1) * C9 * D₀) * b ^ (8 * κ * D₀)) :=
    hSig.trans (hP.trans (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)))
  have hexpsplit : Real.exp (-c₀ * b) = Real.exp (-(c₀ / 2) * b) * Real.exp (-(c₀ / 2) * b) := by
    rw [← Real.exp_add]
    ring_nf
  have hE0 := Real.exp_pos (-(c₀ / 2) * b)
  have hb0 : 0 ≤ b ^ (8 * κ * D₀) := by
    have : 0 ≤ b := by linarith
    positivity
  calc 2 * Ca * Real.exp (-c₀ * b) * scale p F L H * ∑ j ∈ J, supportWeight p S j.1 / setNorm j.1
      ≤ 2 * Ca * Real.exp (-c₀ * b) * scale p F L H *
          (D₀ * (Real.exp (((p : ℝ) - 1) * C9 * D₀) * b ^ (8 * κ * D₀))) := by
        refine mul_le_mul_of_nonneg_left hfin ?_
        positivity
    _ = C₂ * scale p F L H * Real.exp (-(c₀ / 2) * b) *
          (b ^ (8 * κ * D₀) * Real.exp (-(c₀ / 2) * b)) := by
        rw [hC₂, hexpsplit]
        ring
    _ ≤ C₂ * scale p F L H * Real.exp (-(c₀ / 2) * b) * 1 := by
        refine mul_le_mul_of_nonneg_left hpoly ?_
        positivity
    _ ≤ (C₂ + 1) * scale p F L H * Real.exp (-(c₀ / 2) * b) := by
        rw [mul_one]
        have : 0 ≤ scale p F L H * Real.exp (-(c₀ / 2) * b) := by positivity
        nlinarith

theorem detectionConditional : DetectionConditional := fun _ _ => frobeniusDetectionP

end B0199.Moment.Arith
