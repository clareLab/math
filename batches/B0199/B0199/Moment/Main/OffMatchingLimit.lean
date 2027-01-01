module

public import B0199.Moment.Main.DeletedCells
public import B0198.RamifiedCharacters.Core.ReciprocalSums

@[expose] public section

noncomputable section

namespace B0199.Moment.Main

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Filter Topology

theorem half_le_log_one_add {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u / 2 ≤ Real.log (1 + u) := by
  have h := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < 1 + u)
  have hu' : (1 + u) ≠ 0 := by linarith
  have e : 1 - (1 + u)⁻¹ = u / (1 + u) := by
    field_simp
    ring
  rw [e] at h
  refine le_trans ?_ h
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]
  nlinarith

theorem card_cellSet_le {H : ℝ} (hL : 0 < Real.log H) (hb : 1 ≤ Real.log (Real.log H)) :
    ((cellSet H).card : ℝ) ≤
      3 * Real.exp (Real.log (Real.log H) ^ 2 + Real.log (Real.log H)) := by
  set b := Real.log (Real.log H) with hbdef
  have hu : Real.log H = Real.exp b := (Real.exp_log hL).symm
  set x := Real.log H / Real.log (1 + Real.exp (-b ^ 2)) with hx
  have hθ : 0 < Real.log (1 + Real.exp (-b ^ 2)) := log_cellBase_pos H
  have hq : 0 ≤ x := div_nonneg hL.le hθ.le
  have hM : (0 : ℤ) ≤ ⌊x⌋ := Int.floor_nonneg.2 hq
  have hcard : ((cellSet H).card : ℝ) = ⌊x⌋ + 1 := by
    unfold cellSet
    rw [Int.card_Icc, sub_zero]
    have e : (((⌊x⌋ + 1).toNat : ℤ) : ℝ) = ((⌊x⌋ + 1 : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg (by linarith)]
    have e' : (((⌊x⌋ + 1).toNat : ℕ) : ℝ) = (((⌊x⌋ + 1).toNat : ℤ) : ℝ) := by
      norm_cast
    rw [e', e]
    push_cast
    rfl
  have hlog : Real.exp (-b ^ 2) / 2 ≤ Real.log (1 + Real.exp (-b ^ 2)) :=
    half_le_log_one_add (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by nlinarith))
  have hprod : Real.exp (b ^ 2 + b) * Real.exp (-b ^ 2) = Real.exp b := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hx2 : x ≤ 2 * Real.exp (b ^ 2 + b) := by
    rw [hx, div_le_iff₀ hθ, hu]
    calc Real.exp b = 2 * Real.exp (b ^ 2 + b) * (Real.exp (-b ^ 2) / 2) := by
          rw [← hprod]
          ring
      _ ≤ 2 * Real.exp (b ^ 2 + b) * Real.log (1 + Real.exp (-b ^ 2)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
  have h1 : 1 ≤ Real.exp (b ^ 2 + b) := Real.one_le_exp (by positivity)
  rw [hcard]
  linarith [Int.floor_le x]

theorem tendsto_log_log : Tendsto (fun H : ℝ => Real.log (Real.log H)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

theorem eventually_cells_le (κ₀ γ c C₀ : ℝ) (n : ℕ) (hκ : 0 ≤ κ₀) (hγ : 1 ≤ γ)
    (hc : 0 < c) : ∀ᶠ H : ℝ in atTop,
      κ₀ * ((cellSet H).card : ℝ) ^ 2 * (1 + Real.log H) ^ n *
        (γ ^ ⌊C₀ * Real.log (Real.log H)⌋₊ *
          (1 + c * (1 + Real.log H)) ^ ⌊C₀ * Real.log (Real.log H)⌋₊) ≤
        Real.sqrt (Real.exp (Real.log (Real.log H) ^ 8)) := by
  have hγ0 : 0 < γ := by linarith
  have hc2 : 1 ≤ 1 + 2 * c := by linarith
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = |9 * κ₀ + n| +
      |4 + n + |C₀| * Real.log γ + |C₀| * Real.log (1 + 2 * c)| + |C₀| + 4 := ⟨_, rfl⟩
  filter_upwards [tendsto_log_log.eventually_ge_atTop (max 1 (2 * S)),
    Real.tendsto_log_atTop.eventually_gt_atTop 0] with H hX hL
  set b := Real.log (Real.log H) with hbdef
  have hb1 : 1 ≤ b := le_of_max_le_left hX
  have hbS : 2 * S ≤ b := le_of_max_le_right hX
  have hb0 : 0 < b := by linarith
  have hu : Real.log H = Real.exp b := (Real.exp_log hL).symm
  have hk : (⌊C₀ * b⌋₊ : ℝ) ≤ |C₀| * b := by
    rcases le_or_gt 0 (C₀ * b) with h | h
    · exact (Nat.floor_le h).trans (mul_le_mul_of_nonneg_right (le_abs_self C₀) hb0.le)
    · rw [Nat.floor_eq_zero.2 (by linarith)]
      push_cast
      exact mul_nonneg (abs_nonneg _) hb0.le
  have heb : 1 ≤ Real.exp b := Real.one_le_exp hb0.le
  have hC2 : ((cellSet H).card : ℝ) ^ 2 ≤ 9 * Real.exp (2 * b ^ 2 + 2 * b) := by
    calc ((cellSet H).card : ℝ) ^ 2 ≤ (3 * Real.exp (b ^ 2 + b)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (card_cellSet_le hL hb1) 2
      _ = 9 * Real.exp (2 * b ^ 2 + 2 * b) := by
          rw [mul_pow, ← Real.exp_nat_mul]
          push_cast
          ring_nf
  have hLn : (1 + Real.log H) ^ n ≤ Real.exp (n * (b + 1)) := by
    rw [Real.exp_nat_mul, hu]
    refine pow_le_pow_left₀ (by positivity) ?_ n
    rw [Real.exp_add]
    nlinarith [Real.add_one_le_exp (1 : ℝ), Real.exp_pos b]
  have hγk : γ ^ ⌊C₀ * b⌋₊ ≤ Real.exp (|C₀| * b * Real.log γ) := by
    calc γ ^ ⌊C₀ * b⌋₊ = Real.exp (Real.log γ) ^ ⌊C₀ * b⌋₊ := by
          rw [Real.exp_log hγ0]
      _ = Real.exp (⌊C₀ * b⌋₊ * Real.log γ) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (|C₀| * b * Real.log γ) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hk (Real.log_nonneg hγ))
  have hck : (1 + c * (1 + Real.log H)) ^ ⌊C₀ * b⌋₊ ≤
      Real.exp (|C₀| * b * (Real.log (1 + 2 * c) + b)) := by
    have hbase : 1 + c * (1 + Real.log H) ≤ Real.exp (Real.log (1 + 2 * c) + b) := by
      rw [Real.exp_add, Real.exp_log (by linarith), hu]
      nlinarith
    calc (1 + c * (1 + Real.log H)) ^ ⌊C₀ * b⌋₊
        ≤ Real.exp (Real.log (1 + 2 * c) + b) ^ ⌊C₀ * b⌋₊ :=
          pow_le_pow_left₀ (by rw [hu]; positivity) hbase _
      _ = Real.exp (⌊C₀ * b⌋₊ * (Real.log (1 + 2 * c) + b)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (|C₀| * b * (Real.log (1 + 2 * c) + b)) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hk
            (by linarith [Real.log_nonneg hc2]))
  have hκ9 : κ₀ * 9 ≤ Real.exp (9 * κ₀) := by
    have := Real.add_one_le_exp (9 * κ₀)
    linarith
  have hstep : κ₀ * ((cellSet H).card : ℝ) ^ 2 * (1 + Real.log H) ^ n *
      (γ ^ ⌊C₀ * b⌋₊ * (1 + c * (1 + Real.log H)) ^ ⌊C₀ * b⌋₊) ≤
      κ₀ * (9 * Real.exp (2 * b ^ 2 + 2 * b)) * Real.exp (n * (b + 1)) *
        (Real.exp (|C₀| * b * Real.log γ) *
          Real.exp (|C₀| * b * (Real.log (1 + 2 * c) + b))) := by
    have hL0 : 0 ≤ 1 + Real.log H := by rw [hu]; positivity
    refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hC2 hκ) hLn (pow_nonneg hL0 n)
      (mul_nonneg hκ (by positivity))) (mul_le_mul hγk hck (pow_nonneg ?_ _) (Real.exp_pos _).le)
      (mul_nonneg (pow_nonneg hγ0.le _) (pow_nonneg ?_ _)) (by positivity)
    · rw [hu]
      positivity
    · rw [hu]
      positivity
  have hpoly : 9 * κ₀ + (2 * b ^ 2 + 2 * b + n * (b + 1) + |C₀| * b * Real.log γ +
      |C₀| * b * (Real.log (1 + 2 * c) + b)) ≤ b ^ 8 / 2 := by
    have hb2 : b ≤ b ^ 2 := by nlinarith
    have hb21 : 1 ≤ b ^ 2 := one_le_pow₀ hb1
    have hb6 : b ≤ b ^ 6 := by
      have h5 : 1 ≤ b ^ 5 := one_le_pow₀ hb1
      nlinarith
    have e : 9 * κ₀ + (2 * b ^ 2 + 2 * b + n * (b + 1) + |C₀| * b * Real.log γ +
        |C₀| * b * (Real.log (1 + 2 * c) + b)) =
        (9 * κ₀ + n) + (2 + n + |C₀| * Real.log γ + |C₀| * Real.log (1 + 2 * c)) * b +
          (|C₀| + 2) * b ^ 2 := by ring
    have h1 : 9 * κ₀ + n ≤ |9 * κ₀ + n| * b ^ 2 :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hb21)
    have h2 : (2 + n + |C₀| * Real.log γ + |C₀| * Real.log (1 + 2 * c)) * b ≤
        |4 + n + |C₀| * Real.log γ + |C₀| * Real.log (1 + 2 * c)| * b ^ 2 := by
      have h2a : 2 + n + |C₀| * Real.log γ + |C₀| * Real.log (1 + 2 * c) ≤
          |4 + n + |C₀| * Real.log γ + |C₀| * Real.log (1 + 2 * c)| := by
        refine le_trans ?_ (le_abs_self _)
        linarith
      exact (mul_le_mul_of_nonneg_right h2a hb0.le).trans
        (mul_le_mul_of_nonneg_left hb2 (abs_nonneg _))
    have h3 : S * b ^ 2 * 2 ≤ b ^ 8 := by
      have : 2 * S * b ^ 2 ≤ b ^ 6 * b ^ 2 :=
        mul_le_mul_of_nonneg_right (hbS.trans hb6) (by positivity)
      nlinarith
    rw [e]
    nlinarith [abs_nonneg (9 * κ₀ + n),
      abs_nonneg (4 + n + |C₀| * Real.log γ + |C₀| * Real.log (1 + 2 * c)), abs_nonneg C₀]
  refine hstep.trans ?_
  rw [← Real.exp_half]
  calc κ₀ * (9 * Real.exp (2 * b ^ 2 + 2 * b)) * Real.exp (n * (b + 1)) *
        (Real.exp (|C₀| * b * Real.log γ) *
          Real.exp (|C₀| * b * (Real.log (1 + 2 * c) + b)))
      = κ₀ * 9 * Real.exp (2 * b ^ 2 + 2 * b + n * (b + 1) + |C₀| * b * Real.log γ +
          |C₀| * b * (Real.log (1 + 2 * c) + b)) := by
        simp only [Real.exp_add]
        ring
    _ ≤ Real.exp (9 * κ₀) * Real.exp (2 * b ^ 2 + 2 * b + n * (b + 1) +
          |C₀| * b * Real.log γ + |C₀| * b * (Real.log (1 + 2 * c) + b)) :=
        mul_le_mul_of_nonneg_right hκ9 (Real.exp_pos _).le
    _ = Real.exp (9 * κ₀ + (2 * b ^ 2 + 2 * b + n * (b + 1) + |C₀| * b * Real.log γ +
          |C₀| * b * (Real.log (1 + 2 * c) + b))) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (b ^ 8 / 2) := Real.exp_le_exp.2 hpoly

variable {D : Datum}

open scoped Classical in
theorem support_shapesAfterDeletion {𝒢 : Finset (PrimeIdeal D.F →₀ ZMod D.p)}
    {A : Finset (PrimeIdeal D.F)} {k : ℕ}
    (h𝒢 : ∀ g ∈ 𝒢, g.support ⊆ A ∧ g.support.card ≤ k) :
    ∀ g ∈ shapesAfterDeletion 𝒢, g.support ⊆ A ∧ g.support.card ≤ k := by
  intro g' hg'
  obtain ⟨⟨g, p, q⟩, hx, rfl⟩ := Finset.mem_image.1 hg'
  obtain ⟨hT, -⟩ := Finset.mem_filter.1 hx
  obtain ⟨hg, -⟩ := Finset.mem_sigma.1 hT
  have hs : ((g.erase p).erase q).support ⊆ g.support := by
    rw [Finsupp.support_erase, Finsupp.support_erase]
    exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  exact ⟨hs.trans (h𝒢 g hg).1, (Finset.card_le_card hs).trans (h𝒢 g hg).2⟩

theorem sum_shapesAfterDeletion_le {c : ℝ}
    (hc : ∀ Y : ℝ, 1 ≤ Y → ∀ k : ℕ,
      ∑ U ∈ (primesUpTo D.F Y).powerset with U.card ≤ k, ∏ q ∈ U, (primeNorm q)⁻¹ ≤
        (1 + c * (1 + Real.log Y)) ^ k)
    {H : ℝ} (hH : 1 ≤ H) {k : ℕ} (𝒢 : Finset (PrimeIdeal D.F →₀ ZMod D.p))
    (h𝒢 : ∀ g ∈ 𝒢, g.support ⊆ primesUpTo D.F H ∧ g.support.card ≤ k) {γ : ℝ} (hγ : 1 ≤ γ) :
    ∑ g ∈ 𝒢, γ ^ g.support.card / Arith.setNorm g.support ≤
      ((D.p : ℝ) * γ) ^ k * (1 + c * (1 + Real.log H)) ^ k := by
  classical
  have hp1 : (1 : ℝ) ≤ D.p := by exact_mod_cast (Fact.out : D.p.Prime).one_lt.le
  have hpγ : 1 ≤ (D.p : ℝ) * γ := by nlinarith
  have hF : ∀ U : Finset (PrimeIdeal D.F),
      γ ^ U.card / Arith.setNorm U = γ ^ U.card * ∏ q ∈ U, (primeNorm q)⁻¹ := by
    intro U
    rw [Arith.setNorm, Finset.prod_inv_distrib, div_eq_mul_inv]
  have hprod0 : ∀ U : Finset (PrimeIdeal D.F), 0 ≤ ∏ q ∈ U, (primeNorm q)⁻¹ := fun U =>
    Finset.prod_nonneg fun q _ => inv_nonneg.2 (zero_le_one.trans (B0198.Moment.one_le_primeNorm q))
  have hmaps : ∀ g ∈ 𝒢, g.support ∈ (primesUpTo D.F H).powerset.filter fun U => U.card ≤ k :=
    fun g hg => Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (h𝒢 g hg).1, (h𝒢 g hg).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ∑ U ∈ (primesUpTo D.F H).powerset.filter (fun U => U.card ≤ k),
        ∑ g ∈ 𝒢 with g.support = U, γ ^ g.support.card / Arith.setNorm g.support
      ≤ ∑ U ∈ (primesUpTo D.F H).powerset.filter (fun U => U.card ≤ k),
        ((D.p : ℝ) * γ) ^ k * ∏ q ∈ U, (primeNorm q)⁻¹ := by
        refine Finset.sum_le_sum fun U hU => ?_
        have hUk := (Finset.mem_filter.1 hU).2
        have e : ∑ g ∈ 𝒢 with g.support = U, γ ^ g.support.card / Arith.setNorm g.support =
            ((𝒢.filter fun g => g.support = U).card : ℝ) * (γ ^ U.card / Arith.setNorm U) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun g hg => by rw [(Finset.mem_filter.1 hg).2]
        rw [e, hF]
        have hcard : ((𝒢.filter fun g => g.support = U).card : ℝ) ≤ (D.p : ℝ) ^ U.card := by
          have h := card_filter_support_le 𝒢 U
          have h' : ((D.p - 1) ^ U.card : ℕ) ≤ D.p ^ U.card :=
            Nat.pow_le_pow_left (Nat.sub_le _ _) _
          exact_mod_cast h.trans h'
        calc ((𝒢.filter fun g => g.support = U).card : ℝ) *
              (γ ^ U.card * ∏ q ∈ U, (primeNorm q)⁻¹)
            ≤ (D.p : ℝ) ^ U.card * (γ ^ U.card * ∏ q ∈ U, (primeNorm q)⁻¹) :=
              mul_le_mul_of_nonneg_right hcard
                (mul_nonneg (pow_nonneg (by linarith) _) (hprod0 U))
          _ = ((D.p : ℝ) * γ) ^ U.card * ∏ q ∈ U, (primeNorm q)⁻¹ := by
              rw [mul_pow]
              ring
          _ ≤ ((D.p : ℝ) * γ) ^ k * ∏ q ∈ U, (primeNorm q)⁻¹ :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hpγ hUk) (hprod0 U)
    _ = ((D.p : ℝ) * γ) ^ k * ∑ U ∈ (primesUpTo D.F H).powerset.filter (fun U => U.card ≤ k),
          ∏ q ∈ U, (primeNorm q)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hc H hH k) (pow_nonneg (by linarith) _)

theorem kappa_nonneg (D : Datum) : 0 ≤ kappa D.p D.F D.L := by
  have hp1 : (1 : ℝ) ≤ D.p := by exact_mod_cast (Fact.out : D.p.Prime).one_lt.le
  unfold kappa
  exact div_nonneg (by linarith) (Nat.cast_nonneg _)

theorem div_sq_le_sc (D : Datum) {H : ℝ} (hH : 1 ≤ H) (hL : 1 ≤ Real.log H) :
    H / (1 + Real.log H) ^ 2 ≤ 1 * sc D H * Real.exp (-Real.log (Real.log H)) := by
  have hL0 : 0 < Real.log H := by linarith
  have hH0 : 0 < H := by linarith
  have hr : Real.log H ^ (-1 : ℝ) ≤ Real.log H ^ (kappa D.p D.F D.L - 1) :=
    Real.rpow_le_rpow_of_exponent_le hL (by linarith [kappa_nonneg D])
  rw [Real.rpow_neg_one] at hr
  have he : Real.exp (-Real.log (Real.log H)) = (Real.log H)⁻¹ := by
    rw [Real.exp_neg, Real.exp_log hL0]
  rw [he, one_mul]
  unfold sc scale
  have h1 : H / (1 + Real.log H) ^ 2 ≤ H * (Real.log H)⁻¹ * (Real.log H)⁻¹ := by
    rw [div_le_iff₀ (by positivity)]
    field_simp
    nlinarith
  refine h1.trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hH0.le)
    (inv_nonneg.2 hL0.le)

open scoped Classical in
theorem offMatchingOn_of_cellRectangle (hcount : Arith.CocycleCountP)
    (hbig : Arith.EnlargedSetSpec) (hrect : CellRectangleP) : OffMatchingOnP := by
  intro D d Ks Is C₀ w
  obtain ⟨n, E, K, R, hE, hK, hR, h⟩ := hrect D d Ks Is C₀ w
  obtain ⟨c, hc, hsub⟩ := B0198.Moment.exists_sum_subsets_inv_le (F := D.F)
  have hfin : {z | IsUnramifiedCocycle d z}.Finite := extendedCocycles_finite d hcount hbig
  set Zf := hfin.toFinset with hZfdef
  have hZ : ∀ z, z ∈ Zf ↔ IsUnramifiedCocycle d z := fun z => hfin.mem_toFinset
  set Nr : ℝ := (Fintype.card (Residue D d.lattice 1) : ℝ) with hNrdef
  set Nd : ℝ := (Fintype.card (Residue D d.lattice 1 →+ ZMod D.p) : ℝ) with hNddef
  have hNr : 1 ≤ Nr := Nat.one_le_cast.2 Fintype.card_pos
  have hNd : 1 ≤ Nd := Nat.one_le_cast.2 Fintype.card_pos
  have hp1 : (1 : ℝ) ≤ D.p := by exact_mod_cast (Fact.out : D.p.Prime).one_lt.le
  set κ₀ : ℝ := (D.p : ℝ) ^ 2 * Zf.card * (Nr ^ 2 * Nd ^ 2) * K with hκ₀def
  set γ₀ : ℝ := Nr * Nd * R with hγ₀def
  have hγ₀ : 1 ≤ γ₀ := by
    have := mul_le_mul hNr hNd zero_le_one (by linarith)
    nlinarith
  have hpγ : 1 ≤ (D.p : ℝ) * γ₀ := by nlinarith
  have hκ₀ : 0 ≤ κ₀ := by positivity
  have hD0 : 0 < Real.log (2 * (E + 1)) := Real.log_pos (by linarith)
  refine ⟨Real.log (2 * (E + 1)), 1, ?_⟩
  filter_upwards [eventually_cells_le κ₀ ((D.p : ℝ) * γ₀) c (regConst D).1 (n + 2) hκ₀ hpγ hc,
    tendsto_log_log.eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop 1] with H hcell hb hL1 hH1 a
  set 𝒢 := ((finite_lowShapes D H).subset Set.inter_subset_left).toFinset with h𝒢def
  have h𝒢 : ∀ g, g ∈ 𝒢 ↔ g ∈ lowShapes D H ∩ regularShapes Ks Is C₀ w H :=
    fun g => Set.Finite.mem_toFinset _
  refine (abs_sum_offMatchingOn_le_cells d Ks Is C₀ w (by linarith) hD0 a Zf hZ 𝒢 h𝒢).trans ?_
  have hH0 : 0 ≤ H := by linarith
  have hB : ∀ q ∈ 𝒢.biUnion Finsupp.support, primeNorm q ≤ H := by
    intro q hq
    obtain ⟨g, hg, hqg⟩ := Finset.mem_biUnion.1 hq
    exact (primeNorm_le_setNorm hqg).trans ((h𝒢 g).1 hg).1.2.1
  set k := ⌊(regConst D).1 * Real.log (Real.log H)⌋₊ with hkdef
  have hsupp : ∀ g ∈ 𝒢, g.support ⊆ primesUpTo D.F H ∧ g.support.card ≤ k := by
    intro g hg
    have hg' := ((h𝒢 g).1 hg).1
    refine ⟨fun q hq => (B0198.Arithmetic.mem_primesUpTo hH0 q).2
      ((primeNorm_le_setNorm hq).trans hg'.2.1), Nat.le_floor ?_⟩
    have h1 := hg'.2.2.1.1
    rw [Set.ncard_coe_finset] at h1
    exact h1
  set Zs := Real.sqrt (Real.exp (Real.log (Real.log H) ^ 8)) with hZsdef
  have hZs : 0 < Zs := Real.sqrt_pos.2 (Real.exp_pos _)
  set L := 1 + Real.log H with hLdef
  have hL0 : 0 < L := by linarith
  set C := ((cellSet H).card : ℝ) with hCdef
  have step1 := fun g (_ : g ∈ shapesAfterDeletion 𝒢) =>
    Finset.sum_le_sum fun γ (_ : γ ∈ (Finset.univ : Finset (ZMod D.p × ZMod D.p))) =>
    Finset.sum_le_sum fun zS (_ : zS ∈ Zf) =>
    Finset.sum_le_sum fun t (_ : t ∈ (Finset.univ : Finset ((↥g.support →
      Residue D d.lattice 1) × Residue D d.lattice 1 × Residue D d.lattice 1))) =>
    Finset.sum_le_sum fun t' (_ : t' ∈ (Finset.univ : Finset ((↥g.support →
      (Residue D d.lattice 1 →+ ZMod D.p)) × (Residue D d.lattice 1 →+ ZMod D.p) ×
      (Residue D d.lattice 1 →+ ZMod D.p)))) =>
    Finset.sum_le_sum fun c₁ (_ : c₁ ∈ cellSet H) =>
    Finset.sum_le_sum fun c₂ (_ : c₂ ∈ cellSet H) =>
      h H _ le_rfl hb hH1 a g zS t t' γ (𝒢.biUnion Finsupp.support) c₁ c₂ hB
  refine (Finset.sum_le_sum step1).trans ?_
  have step2 : ∀ g ∈ shapesAfterDeletion 𝒢,
      ∑ γ : ZMod D.p × ZMod D.p, ∑ zS ∈ Zf,
        ∑ t : (↥g.support → Residue D d.lattice 1) × Residue D d.lattice 1 ×
          Residue D d.lattice 1,
        ∑ t' : (↥g.support → (Residue D d.lattice 1 →+ ZMod D.p)) ×
            (Residue D d.lattice 1 →+ ZMod D.p) × (Residue D d.lattice 1 →+ ZMod D.p),
          ∑ c₁ ∈ cellSet H, ∑ c₂ ∈ cellSet H,
            K * R ^ g.support.card * (H / Arith.setNorm g.support) * L ^ n / Zs =
      κ₀ * C ^ 2 * H * L ^ n / Zs * (γ₀ ^ g.support.card / Arith.setNorm g.support) := by
    intro g _
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_coe, ZMod.card]
    push_cast
    rw [hκ₀def, hγ₀def, hNrdef, hNddef, mul_pow, mul_pow]
    ring
  rw [Finset.sum_congr rfl step2, ← Finset.mul_sum]
  have hsum := sum_shapesAfterDeletion_le hsub hH1 (shapesAfterDeletion 𝒢)
      (support_shapesAfterDeletion hsupp) hγ₀
  have hfac : 0 ≤ κ₀ * C ^ 2 * H * L ^ n / Zs := by positivity
  refine (mul_le_mul_of_nonneg_left hsum hfac).trans ?_
  refine le_trans ?_ (div_sq_le_sc D hH1 hL1)
  have hcell' : κ₀ * C ^ 2 * L ^ (n + 2) * (((D.p : ℝ) * γ₀) ^ k *
      (1 + c * (1 + Real.log H)) ^ k) ≤ Zs := hcell
  rw [le_div_iff₀ (by positivity)]
  calc κ₀ * C ^ 2 * H * L ^ n / Zs * (((D.p : ℝ) * γ₀) ^ k * (1 + c * (1 + Real.log H)) ^ k) *
        L ^ 2
      = (κ₀ * C ^ 2 * L ^ (n + 2) * (((D.p : ℝ) * γ₀) ^ k *
          (1 + c * (1 + Real.log H)) ^ k)) * H / Zs := by
        rw [pow_add]
        ring
    _ ≤ Zs * H / Zs := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcell' hH0) hZs.le
    _ = H := by field_simp

end B0199.Moment.Main
