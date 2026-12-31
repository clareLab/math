module

public import B0198.Moment.Arith.CellCounts
public import B0198.Arithmetic.LocalClasses

@[expose] public section

namespace B0198.Moment.Arith

open B0198.Arithmetic B0198.Twists NumberField Finset Filter Topology
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

theorem loglog_pow_mul_rpow_le {X : ℝ} (hX : 3 ≤ X) {n : ℝ} (hn : 1 ≤ n) (M : ℕ) :
    Real.log (Real.log X) ^ M * X ^ (1 - 1 / n) ≤ n ^ M * M.factorial * X := by
  have hX0 : 0 < X := by linarith
  have hlX : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]
    have := Real.exp_one_lt_d9
    linarith
  have hb0 : 0 ≤ Real.log (Real.log X) := Real.log_nonneg hlX
  have hbl : Real.log (Real.log X) ≤ Real.log X := by
    have := Real.log_le_sub_one_of_pos (show 0 < Real.log X by linarith)
    linarith
  have h1 : X ^ (1 - 1 / n) * X ^ (1 / n) = X := by
    rw [← Real.rpow_add hX0]
    simp
  have h2 : X ^ (1 / n) = Real.exp (Real.log X / n) := by
    rw [Real.rpow_def_of_pos hX0]
    congr 1
    ring
  have hn0 : 0 < n := by linarith
  have h3 := Real.pow_div_factorial_le_exp (Real.log X / n) (by positivity) M
  have hf : (0 : ℝ) < M.factorial := by exact_mod_cast Nat.factorial_pos M
  rw [div_le_iff₀ hf] at h3
  have h4 : Real.log (Real.log X) ^ M ≤ n ^ M * M.factorial * X ^ (1 / n) := by
    calc Real.log (Real.log X) ^ M ≤ Real.log X ^ M := pow_le_pow_left₀ hb0 hbl M
      _ = n ^ M * (Real.log X / n) ^ M := by
          rw [div_pow]
          field_simp
      _ ≤ n ^ M * (Real.exp (Real.log X / n) * M.factorial) := by gcongr
      _ = n ^ M * M.factorial * X ^ (1 / n) := by rw [h2]; ring
  have hθ0 : 0 ≤ X ^ (1 - 1 / n) := Real.rpow_nonneg hX0.le _
  calc Real.log (Real.log X) ^ M * X ^ (1 - 1 / n) ≤
        n ^ M * M.factorial * X ^ (1 / n) * X ^ (1 - 1 / n) :=
        mul_le_mul_of_nonneg_right h4 hθ0
    _ = n ^ M * M.factorial * (X ^ (1 - 1 / n) * X ^ (1 / n)) := by ring
    _ = n ^ M * M.factorial * X := by rw [h1]

theorem supportNorm_supportFinset (S : Finset (PrimeIdeal F))
    (hS : ∀ p : PrimeIdeal F, (2 : 𝓞 F) ∈ p.asIdeal → p ∈ S) (a : SquareClass F) :
    supportNorm (supportFinset S a) = discriminantNorm a * localWeight S (localize S a) := by
  obtain ⟨-, -, hprod⟩ := oddPrimes_discriminant S hS a
  rw [← coe_supportFinset, finprod_mem_coe_finset] at hprod
  rw [supportNorm, norm_supportIdeal, ← hprod]

theorem rapidlyDecreasing_product (S : Finset (PrimeIdeal F))
    (hS : ∀ p : PrimeIdeal F, (2 : 𝓞 F) ∈ p.asIdeal → p ∈ S) :
    RapidlyDecreasing fun X a =>
      ((({p | p ∉ S ∧ ¬ Even (ord p (Quotient.out a))} : Set (PrimeIdeal F)).ncard : ℕ) : ℝ) ≤
        23 * Real.log (Real.log X) ∧
      ¬ ((∏ᶠ p ∈ {p ∈ ({p | p ∉ S ∧ ¬ Even (ord p (Quotient.out a))} : Set (PrimeIdeal F)) |
          Real.exp (Real.log (Real.log X) ^ 8) < primeNorm p},
          Real.exp (Real.log (Real.log X) ^ 8) * (1 + Real.exp (-Real.log (Real.log X))) ^
            (cellIndex (Real.exp (Real.log (Real.log X) ^ 8))
              (1 + Real.exp (-Real.log (Real.log X))) p + 1)) *
        (∏ᶠ p ∈ {p ∈ ({p | p ∉ S ∧ ¬ Even (ord p (Quotient.out a))} : Set (PrimeIdeal F)) |
          primeNorm p ≤ Real.exp (Real.log (Real.log X) ^ 8)}, primeNorm p) *
        (localWeight S (localize S a))⁻¹ ≤ X) := by
  obtain ⟨C', hC'⟩ := oddPrimes_fibre_bound S
  obtain ⟨κ, C, hκ, hC, hid⟩ := card_idealsUpTo_sub_le F
  have : Finite (LocalClasses S) := finiteLocalClasses F S
  let : Fintype (LocalClasses S) := Fintype.ofFinite _
  obtain ⟨ξ₀, -, hmin⟩ := Finset.exists_min_image Finset.univ (localWeight S)
    (Finset.univ_nonempty (α := LocalClasses S))
  set w₀ := localWeight S ξ₀ with hw₀
  have hw₀0 : 0 < w₀ := localWeight_pos S ξ₀
  have hn1 : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  set n := (Module.finrank ℚ F : ℝ) with hndef
  set N := (Fintype.card (LocalClasses S) : ℝ) with hN
  intro M
  refine ⟨C' * N * (23 * κ * (M + 1).factorial + 2 * C * (n ^ M * M.factorial)), ?_⟩
  filter_upwards [eventually_ge_atTop (2 ^ 16), eventually_ge_atTop ⌈Real.exp 23 / w₀⌉₊]
    with X hX hXw
  obtain ⟨hb2, hZ, hρ1, hρ2, hexpb⟩ := scale_bounds hX
  set b := Real.log (Real.log X) with hbdef
  set Z := Real.exp (b ^ 8) with hZdef
  set ρ := 1 + Real.exp (-b) with hρdef
  have hb0 : 0 ≤ b := by linarith
  have hZ0 : 0 < Z := Real.exp_pos _
  have hX3 : (3 : ℝ) ≤ X := by
    have : (2 : ℝ) ^ 16 ≤ X := by exact_mod_cast hX
    linarith
  have hX0 : (0 : ℝ) < X := by linarith
  set y := Real.exp (-b) with hy
  have hy0 : 0 < y := Real.exp_pos _
  set θ := Real.exp (-(23 * b * y)) with hθ
  have hby : b * y ≤ 1 := by
    rw [hy, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos b)]
    linarith [Real.add_one_le_exp b]
  have hby0 : 0 ≤ 23 * b * y := by positivity
  have hθ23 : Real.exp (-23) ≤ θ := by
    rw [hθ]
    apply Real.exp_le_exp.mpr
    have : 23 * b * y = 23 * (b * y) := by ring
    linarith
  have hθ1 : 1 - θ ≤ 23 * b * y := by
    have := Real.add_one_le_exp (-(23 * b * y))
    rw [← hθ] at this
    linarith
  have hθpos : 0 < θ := Real.exp_pos _
  have hθle1 : θ ≤ 1 := by
    rw [hθ]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hXw' : Real.exp 23 / w₀ ≤ X := Nat.ceil_le.mp hXw
  set T : LocalClasses S → Finset (Finset (PrimeIdeal F)) := fun ξ =>
    (primesUpTo F X).powerset.filter fun s =>
      localWeight S ξ * X * θ < supportNorm s ∧ supportNorm s ≤ localWeight S ξ * X with hT
  have hsub : {a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧
      ((({p | p ∉ S ∧ ¬ Even (ord p (Quotient.out a))} : Set (PrimeIdeal F)).ncard : ℕ) : ℝ) ≤
        23 * b ∧
      ¬ ((∏ᶠ p ∈ {p ∈ ({p | p ∉ S ∧ ¬ Even (ord p (Quotient.out a))} : Set (PrimeIdeal F)) |
          Z < primeNorm p}, Z * ρ ^ (cellIndex Z ρ p + 1)) *
        (∏ᶠ p ∈ {p ∈ ({p | p ∉ S ∧ ¬ Even (ord p (Quotient.out a))} : Set (PrimeIdeal F)) |
          primeNorm p ≤ Z}, primeNorm p) * (localWeight S (localize S a))⁻¹ ≤ X)} ⊆
      ↑(Finset.univ.biUnion fun ξ => (T ξ).biUnion fun s => (hC' ↑s).1.toFinset) := by
    rintro a ⟨ha, hrg, hfail⟩
    set sF := supportFinset S a with hsF
    have hL : {p ∈ ({p | p ∉ S ∧ ¬ Even (ord p (Quotient.out a))} : Set (PrimeIdeal F)) |
        Z < primeNorm p} = ↑(sF.filter fun p => Z < primeNorm p) := by
      ext p
      rw [Finset.mem_coe, Finset.mem_filter, hsF, mem_supportFinset]
      rfl
    have hSm : {p ∈ ({p | p ∉ S ∧ ¬ Even (ord p (Quotient.out a))} : Set (PrimeIdeal F)) |
        primeNorm p ≤ Z} = ↑(sF.filter fun p => ¬ Z < primeNorm p) := by
      ext p
      rw [Finset.mem_coe, Finset.mem_filter, hsF, mem_supportFinset, not_lt]
      rfl
    rw [hL, hSm, finprod_mem_coe_finset, finprod_mem_coe_finset] at hfail
    have hcard : ((sF.card : ℕ) : ℝ) ≤ 23 * b := by
      rw [hsF, ← Set.ncard_coe_finset, coe_supportFinset]
      exact hrg
    have hlw := localWeight_pos S (localize S a)
    have hdisc := supportNorm_supportFinset S hS a
    have hprodL : ∏ p ∈ sF.filter (fun p => Z < primeNorm p), Z * ρ ^ (cellIndex Z ρ p + 1) ≤
        ρ ^ (sF.filter fun p => Z < primeNorm p).card *
          ∏ p ∈ sF.filter (fun p => Z < primeNorm p), primeNorm p := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ ?_ ?_
      · intro p _
        exact mul_nonneg hZ0.le (zpow_nonneg (by linarith) _)
      · intro p hp
        have hp' := (Finset.mem_filter.mp hp).2
        obtain ⟨-, hlo, -⟩ := cellIndex_bounds hZ0 hρ1 hp'
        rw [zpow_add_one₀ (by linarith), ← mul_assoc]
        calc Z * ρ ^ cellIndex Z ρ p * ρ ≤ primeNorm p * ρ :=
              mul_le_mul_of_nonneg_right hlo (by linarith)
          _ = ρ * primeNorm p := mul_comm _ _
    have hpow : ρ ^ (sF.filter fun p => Z < primeNorm p).card ≤ θ⁻¹ := by
      have h1 : ρ ≤ Real.exp y := by
        rw [hρdef]
        linarith [Real.add_one_le_exp y]
      have h2 : ρ ^ (sF.filter fun p => Z < primeNorm p).card ≤ ρ ^ sF.card :=
        pow_le_pow_right₀ hρ1.le (Finset.card_filter_le _ _)
      have h3 : ρ ^ sF.card ≤ Real.exp y ^ sF.card := pow_le_pow_left₀ (by linarith) h1 _
      rw [← Real.exp_nat_mul] at h3
      have h4 : Real.exp (sF.card * y) ≤ θ⁻¹ := by
        rw [hθ, Real.exp_neg, inv_inv]
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_right hcard hy0.le
        linarith
      linarith
    have hsplit := Finset.prod_filter_mul_prod_filter_not sF (fun p => Z < primeNorm p)
      (f := primeNorm)
    have hsN : supportNorm sF = ∏ p ∈ sF, primeNorm p := by
      rw [supportNorm, norm_supportIdeal]
    have hlower : X * θ < discriminantNorm a := by
      have hSm0 : 0 ≤ ∏ p ∈ sF.filter (fun p => ¬ Z < primeNorm p), primeNorm p :=
        Finset.prod_nonneg fun p _ => (primeNorm_pos p).le
      have hlinv : 0 < (localWeight S (localize S a))⁻¹ := inv_pos.mpr hlw
      have hmain : (X : ℝ) < θ⁻¹ * discriminantNorm a := by
        refine lt_of_lt_of_le (not_le.mp hfail) ?_
        calc _ ≤ (ρ ^ (sF.filter fun p => Z < primeNorm p).card *
              ∏ p ∈ sF.filter (fun p => Z < primeNorm p), primeNorm p) *
              (∏ p ∈ sF.filter (fun p => ¬ Z < primeNorm p), primeNorm p) *
              (localWeight S (localize S a))⁻¹ := by gcongr
          _ = ρ ^ (sF.filter fun p => Z < primeNorm p).card *
              (supportNorm sF * (localWeight S (localize S a))⁻¹) := by
              rw [hsN, ← hsplit]
              ring
          _ = ρ ^ (sF.filter fun p => Z < primeNorm p).card * discriminantNorm a := by
              rw [hdisc]
              field_simp
          _ ≤ θ⁻¹ * discriminantNorm a := by
              apply mul_le_mul_of_nonneg_right hpow
              exact Nat.cast_nonneg _
      rw [inv_mul_eq_div, lt_div_iff₀ hθpos] at hmain
      exact hmain
    refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨localize S a, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨sF, ?_, ?_⟩⟩)
    · rw [hT]
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun p hp =>
        (mem_primesUpTo (Nat.cast_nonneg X) p).mpr (primeNorm_le_of_mem_support S hS ha hp), ?_, ?_⟩
      · rw [hdisc]
        have := mul_lt_mul_of_pos_left hlower hlw
        linarith
      · rw [hdisc]
        have hd : (discriminantNorm a : ℝ) ≤ X := by exact_mod_cast ha.2
        nlinarith
    · rw [Set.Finite.mem_toFinset]
      show oddPrimes S a = ↑sF
      rw [hsF, coe_supportFinset]
  have hle := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at hle
  have hTcard : ∀ ξ, ((T ξ).card : ℝ) ≤ κ * X * (23 * b * y) +
      2 * C * (X : ℝ) ^ (1 - 1 / n) := by
    intro ξ
    have hlw := localWeight_pos S ξ
    have hlw1 := localWeight_le_one S ξ
    have hY₁1 : 1 ≤ localWeight S ξ * X * θ := by
      have h1 : w₀ ≤ localWeight S ξ := hmin ξ (Finset.mem_univ _)
      have h2 : Real.exp 23 ≤ w₀ * X := by
        rw [div_le_iff₀ hw₀0] at hXw'
        linarith
      have h3 : Real.exp 23 * Real.exp (-23) = 1 := by rw [← Real.exp_add]; simp
      calc (1 : ℝ) = Real.exp 23 * Real.exp (-23) := h3.symm
        _ ≤ (w₀ * X) * θ := mul_le_mul h2 hθ23 (Real.exp_pos _).le (mul_pos hw₀0 hX0).le
        _ ≤ (localWeight S ξ * X) * θ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hX0.le) hθpos.le
    have hY₂0 : 0 ≤ localWeight S ξ * X := (mul_pos hlw hX0).le
    have hY₁₂ : localWeight S ξ * X * θ ≤ localWeight S ξ * X :=
      mul_le_of_le_one_right hY₂0 hθle1
    have hinj : Set.InjOn supportIdeal (↑(T ξ) : Set (Finset (PrimeIdeal F))) :=
      fun s _ t _ h => supportIdeal_injective h
    have himg : (T ξ).image supportIdeal ⊆
        idealsUpTo F (localWeight S ξ * X) \ idealsUpTo F (localWeight S ξ * X * θ) := by
      intro I hI
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hI
      obtain ⟨-, hs1, hs2⟩ := Finset.mem_filter.mp hs
      rw [Finset.mem_sdiff, mem_idealsUpTo hY₂0, mem_idealsUpTo (by linarith)]
      exact ⟨hs2, not_le.mpr hs1⟩
    have hsub' : idealsUpTo F (localWeight S ξ * X * θ) ⊆
        idealsUpTo F (localWeight S ξ * X) := by
      intro I hI
      rw [mem_idealsUpTo (by linarith)] at hI
      rw [mem_idealsUpTo hY₂0]
      linarith
    have h1 := Finset.card_le_card himg
    rw [Finset.card_image_of_injOn hinj, Finset.card_sdiff_of_subset hsub'] at h1
    have h2 := hid _ _ hY₁1 hY₁₂
    have h4 : ((T ξ).card : ℝ) ≤ ((idealsUpTo F (localWeight S ξ * X)).card : ℝ) -
        (idealsUpTo F (localWeight S ξ * X * θ)).card := by
      rw [← Nat.cast_sub (Finset.card_le_card hsub')]
      exact_mod_cast h1
    have h6 : localWeight S ξ * X * (1 - θ) ≤ X * (23 * b * y) := by
      have h7 : 0 ≤ 1 - θ := by linarith
      calc localWeight S ξ * X * (1 - θ) ≤ 1 * X * (1 - θ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlw1 hX0.le) h7
        _ = X * (1 - θ) := by ring
        _ ≤ X * (23 * b * y) := mul_le_mul_of_nonneg_left hθ1 hX0.le
    have h5 : κ * (localWeight S ξ * X - localWeight S ξ * X * θ) ≤ κ * X * (23 * b * y) := by
      calc κ * (localWeight S ξ * X - localWeight S ξ * X * θ) =
            κ * (localWeight S ξ * X * (1 - θ)) := by ring
        _ ≤ κ * (X * (23 * b * y)) := mul_le_mul_of_nonneg_left h6 hκ.le
        _ = κ * X * (23 * b * y) := by ring
    have h8 : (localWeight S ξ * X) ^ (1 - 1 / n) ≤ (X : ℝ) ^ (1 - 1 / n) := by
      apply Real.rpow_le_rpow hY₂0 (mul_le_of_le_one_left hX0.le hlw1)
      rw [sub_nonneg, div_le_one (by linarith)]
      exact hn1
    have h9 := mul_le_mul_of_nonneg_left h8 (by positivity : (0 : ℝ) ≤ 2 * C)
    linarith
  have hfib : ∀ s : Finset (PrimeIdeal F), ((hC' ↑s).1.toFinset.card : ℝ) ≤ C' := fun s => by
    rw [← Set.ncard_eq_toFinset_card _ (hC' ↑s).1]
    exact_mod_cast (hC' _).2
  have hC'0 : (0 : ℝ) ≤ C' := Nat.cast_nonneg _
  have hbound : (((Finset.univ.biUnion fun ξ => (T ξ).biUnion fun s =>
      (hC' ↑s).1.toFinset).card : ℕ) : ℝ) ≤
      N * (C' * (κ * X * (23 * b * y) + 2 * C * (X : ℝ) ^ (1 - 1 / n))) := by
    calc _ ≤ ∑ ξ, (((T ξ).biUnion fun s => (hC' ↑s).1.toFinset).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ ξ : LocalClasses S, C' * (κ * X * (23 * b * y) + 2 * C * (X : ℝ) ^ (1 - 1 / n)) := by
          apply Finset.sum_le_sum
          intro ξ _
          calc _ ≤ ∑ s ∈ T ξ, ((hC' ↑s).1.toFinset.card : ℝ) := by
                exact_mod_cast Finset.card_biUnion_le
            _ ≤ ∑ s ∈ T ξ, (C' : ℝ) := Finset.sum_le_sum fun s _ => hfib s
            _ = (T ξ).card * C' := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (κ * X * (23 * b * y) + 2 * C * (X : ℝ) ^ (1 - 1 / n)) * C' :=
                mul_le_mul_of_nonneg_right (hTcard ξ) hC'0
            _ = _ := by ring
      _ = N * (C' * (κ * X * (23 * b * y) + 2 * C * (X : ℝ) ^ (1 - 1 / n))) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hbM0 : (0 : ℝ) ≤ b ^ M := pow_nonneg hb0 M
  have he1 : b ^ (M + 1) * y ≤ (M + 1).factorial := pow_mul_exp_neg_le hb0 (M + 1)
  have he2 : b ^ M * (X : ℝ) ^ (1 - 1 / n) ≤ n ^ M * M.factorial * X :=
    loglog_pow_mul_rpow_le hX3 hn1 M
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  calc _ ≤ (((Finset.univ.biUnion fun ξ => (T ξ).biUnion fun s =>
        (hC' ↑s).1.toFinset).card : ℕ) : ℝ) * b ^ M :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hbM0
    _ ≤ N * (C' * (κ * X * (23 * b * y) + 2 * C * (X : ℝ) ^ (1 - 1 / n))) * b ^ M :=
        mul_le_mul_of_nonneg_right hbound hbM0
    _ = C' * N * (23 * κ * X * (b ^ (M + 1) * y) +
          2 * C * (b ^ M * (X : ℝ) ^ (1 - 1 / n))) := by ring
    _ ≤ C' * N * (23 * κ * X * (M + 1).factorial + 2 * C * (n ^ M * M.factorial * X)) := by
        gcongr
    _ = C' * N * (23 * κ * (M + 1).factorial + 2 * C * (n ^ M * M.factorial)) * X := by ring

end B0198.Moment.Arith
