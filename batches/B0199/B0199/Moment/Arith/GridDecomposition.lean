module

public import B0199.Moment.Arith.GridShapes
public import B0199.Moment.Arith.CharacterFibres
public import B0199.Moment.Arith.WindowWeights
public import B0198.Moment.Arith.GridCells
public import B0198.Moment.Arith.Supports

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField Filter Topology
open B0198.Moment.Arith (listsUpTo mem_listsUpTo sum_listsUpTo_le sum_range_pow_le
  list_eq_of_pairwise_lt injOn_of_pairwise_lt nodup_of_pairwise_lt exists_list_pairwise_lt
  forall₂_iff_map ncard_union_mem ncard_union_filter ncard_setOf_mem finprod_setOf_mem
  one_le_prod le_prod_of_mem prod_map_le_prod_map prod_map_const_mul prod_map_const
  half_le_log_one_add cell_bounds one_le_zpow_succ cell_le_of_le card_primes_le)
open scoped Classical

theorem exp_bound_of_le {b A C₀ G : ℝ} {Lb : ℕ} (hb : 1 ≤ b) (hC₀ : 0 < C₀) (hA : 0 ≤ A)
    (hL : (Lb : ℝ) ≤ C₀ * b) (hG0 : 0 ≤ G) (hG : G ≤ Real.exp (A * b ^ 2)) :
    ((Lb : ℝ) + 1) * G ^ Lb ≤ Real.exp (C₀ * (1 + A) * b ^ 3) := by
  have hb2 : 1 ≤ b ^ 2 := by nlinarith
  have hb3 : b ≤ b ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left hb2 (by linarith : (0 : ℝ) ≤ b)]
  have h1 : (Lb : ℝ) + 1 ≤ Real.exp (C₀ * b ^ 3) := by
    have := Real.add_one_le_exp (C₀ * b)
    have h' : Real.exp (C₀ * b) ≤ Real.exp (C₀ * b ^ 3) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb3 hC₀.le)
    linarith
  have h2 : G ^ Lb ≤ Real.exp (A * C₀ * b ^ 3) := by
    calc G ^ Lb ≤ Real.exp (A * b ^ 2) ^ Lb := pow_le_pow_left₀ hG0 hG _
      _ = Real.exp (Lb * (A * b ^ 2)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (A * C₀ * b ^ 3) := by
        apply Real.exp_le_exp.mpr
        have hc : 0 ≤ A * b ^ 2 := mul_nonneg hA (sq_nonneg b)
        have e : A * C₀ * b ^ 3 = (C₀ * b) * (A * b ^ 2) := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_right hL hc
  calc ((Lb : ℝ) + 1) * G ^ Lb ≤ Real.exp (C₀ * b ^ 3) * Real.exp (A * C₀ * b ^ 3) :=
        mul_le_mul h1 h2 (pow_nonneg hG0 _) (Real.exp_pos _).le
    _ = Real.exp (C₀ * (1 + A) * b ^ 3) := by
        rw [← Real.exp_add]
        ring_nf

theorem rpow_le_exp_cube {b κ D : ℝ} (hb : 1 ≤ b) (hκ : 0 ≤ κ) (hD : 0 ≤ D) :
    D * b ^ κ ≤ Real.exp ((κ + D) * b ^ 3) := by
  have hb0 : 0 < b := by linarith
  have hb2 : 1 ≤ b ^ 2 := by nlinarith
  have hb3 : b ≤ b ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left hb2 hb0.le]
  have hb31 : 1 ≤ b ^ 3 := by linarith
  have hlog : Real.log b ≤ b ^ 3 := by
    have := Real.log_le_sub_one_of_pos hb0
    linarith
  have h1 : b ^ κ ≤ Real.exp (κ * b ^ 3) := by
    rw [Real.rpow_def_of_pos hb0]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hlog hκ])
  have h2 : D ≤ Real.exp (D * b ^ 3) := by
    have := Real.add_one_le_exp (D * b ^ 3)
    nlinarith [mul_le_mul_of_nonneg_left hb31 hD]
  calc D * b ^ κ ≤ Real.exp (D * b ^ 3) * Real.exp (κ * b ^ 3) :=
        mul_le_mul h2 h1 (Real.rpow_nonneg hb0.le κ) (Real.exp_pos _).le
    _ = Real.exp ((κ + D) * b ^ 3) := by
        rw [← Real.exp_add]
        ring_nf

set_option maxHeartbeats 3200000 in
theorem gridDecomposition : GridDecompositionP := by
  intro p _ F L _ _ _ _ _ S hS Ks _ Is δ _ _ C₀ w hC₀ hw ζ τ hζ hτ
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨E, -, -, -, hsupp, hτc, -, -⟩ := characterFibres p F L S hS
  obtain ⟨hnt, hfib⟩ := hτc ζ τ hζ hτ
  obtain ⟨C9, -, hprod⟩ := prod_allowed_le p L S hS
  have hn1 : 1 ≤ Module.finrank ℚ F := Module.finrank_pos
  obtain ⟨n, hn⟩ : ∃ n : ℝ, (Module.finrank ℚ F : ℝ) = n := ⟨_, rfl⟩
  have hn1' : (1 : ℝ) ≤ n := by
    rw [← hn]
    exact_mod_cast hn1
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hk0 : (0 : ℝ) ≤ Ks.length := Nat.cast_nonneg _
  have hκ0 : 0 ≤ kappa p F L := le_trans zero_le_one (one_le_kappa p F L)
  obtain ⟨D9, hD9⟩ : ∃ D9 : ℝ, D9 = Real.exp (((p : ℝ) - 1) * C9) := ⟨_, rfl⟩
  have hD90 : 0 ≤ D9 := by
    rw [hD9]
    exact (Real.exp_pos _).le
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 4 * n + Ks.length + p + 5 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]
    linarith
  have hC80 : 0 ≤ C₀ * (1 + A) := mul_nonneg hC₀.le (by linarith)
  refine ⟨C₀ * (1 + A) + 8 * kappa p F L + D9, E, ?_⟩
  have hbt : Tendsto (fun H : ℝ => Real.log (Real.log H)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  refine ((hbt.eventually_ge_atTop 2).and (eventually_ge_atTop (3 : ℝ))).mono fun H hH => ?_
  obtain ⟨hb2, hH3⟩ := hH
  intro b Z θ cell ll split level size cand valid tuples fibre RegShape
  have hb : 2 ≤ b := hb2
  have hlogH : 0 < Real.log H := Real.log_pos (by linarith)
  have hexpb : Real.exp b = Real.log H := Real.exp_log hlogH
  obtain ⟨hZe, hθ1', -⟩ := cell_parameters hb
  have hZ0 : 0 < Z := Real.exp_pos _
  have hZ3 : (3 : ℝ) ≤ Z := le_trans (by linarith [Real.add_one_le_exp (2 : ℝ)]) hZe
  have hZ1 : 1 ≤ Z := by linarith
  have hθ1 : 1 < θ := hθ1'
  have hθ0 : 0 < θ := by linarith
  have hy0 : 0 < Real.exp (-b ^ 2) := Real.exp_pos _
  have hy1 : Real.exp (-b ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg b))
  have hlogθ : Real.exp (-b ^ 2) / 2 ≤ Real.log θ := half_le_log_one_add hy0.le hy1
  have hlogZ : Real.log Z = b ^ 8 := Real.log_exp _
  have hcell : ∀ q : PrimeIdeal F, Z < primeNorm q →
      0 ≤ cell q ∧ Z * θ ^ cell q ≤ primeNorm q ∧ primeNorm q < Z * θ ^ (cell q + 1) :=
    fun q hq => cell_bounds hZ0 hθ1 hq
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = ⌊2 * Real.exp (b ^ 2 + b)⌋₊ := ⟨_, rfl⟩
  have hcellM : ∀ c : ℤ, 0 ≤ c → Z * θ ^ (c + 1) ≤ H → c ≤ M := by
    intro c hc h
    have hcr : (0 : ℝ) ≤ c := by exact_mod_cast hc
    have h1 := cell_le_of_le hZ1 hθ1 h
    rw [← hexpb] at h1
    have h2 : ((c : ℝ) + 1) * (Real.exp (-b ^ 2) / 2) ≤ Real.exp b :=
      le_trans (mul_le_mul_of_nonneg_left hlogθ (by linarith)) h1
    have e1 : Real.exp (-b ^ 2) * Real.exp (b ^ 2) = 1 := by
      rw [← Real.exp_add]
      simp
    have h3 : (c : ℝ) + 1 ≤ 2 * Real.exp (b ^ 2 + b) := by
      have h4 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 * Real.exp (b ^ 2))
      have e2 : ((c : ℝ) + 1) * (Real.exp (-b ^ 2) / 2) * (2 * Real.exp (b ^ 2)) =
          (c : ℝ) + 1 := by
        calc _ = ((c : ℝ) + 1) * (Real.exp (-b ^ 2) * Real.exp (b ^ 2)) := by ring
          _ = _ := by rw [e1, mul_one]
      have e3 : Real.exp (b ^ 2 + b) = Real.exp (b ^ 2) * Real.exp b := Real.exp_add _ _
      rw [e2] at h4
      rw [e3]
      linarith
    have h5 : ((c.toNat : ℕ) : ℝ) ≤ 2 * Real.exp (b ^ 2 + b) := by
      have e4 : ((c.toNat : ℕ) : ℝ) = (c : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hc
      rw [e4]
      linarith
    have h6 : c.toNat ≤ M := hMdef ▸ Nat.le_floor h5
    omega
  let rec' : PrimeIdeal F → Fin Ks.length → Bool := fun q m => decide (split (Ks.get m) q)
  let coord : PChar p F L → PrimeIdeal F → ZMod p := fun χ q => Multiplicative.toAdd (χ.1 (τ q))
  let φ : PChar p F L → PrimeIdeal F → ℤ × (Fin Ks.length → Bool) × ZMod p :=
    fun χ q => (cell q, rec' q, coord χ q)
  have hcand : ∀ χ q e, (q ∈ cand e ∧ coord χ q = e.2.2) ↔
      (q ∉ S ∧ Ideal.absNorm q.asIdeal ≡ 1 [MOD p] ∧ Z < primeNorm q) ∧ e = φ χ q := by
    intro χ q e
    show ((q ∉ S ∧ Ideal.absNorm q.asIdeal ≡ 1 [MOD p] ∧ Z < primeNorm q ∧ cell q = e.1 ∧
      ∀ m, (split (Ks.get m) q ↔ e.2.1 m = true)) ∧ coord χ q = e.2.2) ↔ _
    constructor
    · rintro ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩
      refine ⟨⟨h1, h2, h3⟩, Prod.ext h4.symm (Prod.ext (funext fun m => ?_) h6.symm)⟩
      exact Bool.eq_iff_iff.mpr ((h5 m).symm.trans decide_eq_true_iff.symm)
    · rintro ⟨⟨h1, h2, h3⟩, rfl⟩
      exact ⟨⟨h1, h2, h3, rfl, fun m => decide_eq_true_iff.symm⟩, rfl⟩
  have hparts : ∀ σ x χ, x ∈ tuples σ → χ ∈ fibre σ x →
      x.Pairwise (fun a c => cell a < cell c) ∧ x.Nodup ∧ σ.2 = x.map (φ χ) ∧
      (∀ q ∈ x, q ∉ S ∧ Ideal.absNorm q.asIdeal ≡ 1 [MOD p] ∧ Z < primeNorm q) ∧
      (∀ q ∈ σ.1.support, q ∉ S ∧ Ideal.absNorm q.asIdeal ≡ 1 [MOD p] ∧ primeNorm q ≤ Z) ∧
      (∀ e ∈ σ.2, 0 ≤ e.1 ∧ e.2.2 ≠ 0) ∧
      supportSet p L S χ = ↑σ.1.support ∪ {q | q ∈ x} ∧
      (∀ q ∈ σ.1.support, coord χ q = σ.1 q) ∧ (∀ q ∈ x, q ∉ σ.1.support) ∧
      {q ∈ supportSet p L S χ | primeNorm q ≤ Z} = ↑σ.1.support ∧
      {q ∈ supportSet p L S χ | Z < primeNorm q} = {q | q ∈ x} := by
    intro σ x χ hx hχ
    obtain ⟨⟨hpw, hc0, ht⟩, hf⟩ : valid σ ∧ List.Forall₂ (fun q e => q ∈ cand e) x σ.2 := hx
    obtain ⟨-, hsχ, hgχ, hfχ⟩ : χ.1 ≠ 1 ∧ supportSet p L S χ = ↑σ.1.support ∪ {q | q ∈ x} ∧
        (∀ q ∈ σ.1.support, coord χ q = σ.1 q) ∧
        List.Forall₂ (fun q e => coord χ q = e.2.2) x σ.2 := hχ
    obtain ⟨he, hpq⟩ := (forall₂_iff_map (R := fun q e => q ∈ cand e ∧ coord χ q = e.2.2)
      (fun q => q ∉ S ∧ Ideal.absNorm q.asIdeal ≡ 1 [MOD p] ∧ Z < primeNorm q) (φ χ)
      (hcand χ)).mp (forall₂_and hf hfχ)
    have hpw' : x.Pairwise fun a c => cell a < cell c := by
      rw [he] at hpw
      exact (List.pairwise_map (f := φ χ) (R := fun a c => a.1 < c.1)).mp hpw
    have hdisj : ∀ q ∈ x, q ∉ σ.1.support := fun q hq hq' =>
      absurd (ht q hq').2.2 (not_le.mpr (hpq q hq).2.2)
    refine ⟨hpw', nodup_of_pairwise_lt cell hpw', he, hpq, ht, hc0, hsχ, hgχ, hdisj, ?_, ?_⟩
    · rw [hsχ]
      ext q
      constructor
      · rintro ⟨h | h, h'⟩
        · exact h
        · exact absurd h' (not_le.mpr (hpq q h).2.2)
      · intro h
        exact ⟨Or.inl h, (ht q h).2.2⟩
    · rw [hsχ]
      ext q
      constructor
      · rintro ⟨h | h, h'⟩
        · exact absurd (ht q h).2.2 (not_le.mpr h')
        · exact h
      · intro h
        exact ⟨Or.inr h, (hpq q h).2.2⟩
  have hreg : ∀ χ, RegularP p S Ks Is C₀ w H χ ↔
      (((supportSet p L S χ).ncard : ℝ) ≤ C₀ * b ∧
      (({q ∈ supportSet p L S χ | primeNorm q ≤ Z}.ncard : ℕ) : ℝ) ≤ b ^ (1 / 10 : ℝ) ∧
      (∀ t : ℝ, (({q ∈ supportSet p L S χ | t ≤ ll q ∧ ll q ≤ t + w}.ncard : ℕ) : ℝ) ≤
        b ^ (1 / 5 : ℝ)) ∧
      (∀ q ∈ {q ∈ supportSet p L S χ | Z < primeNorm q},
        ∀ q' ∈ {q ∈ supportSet p L S χ | Z < primeNorm q}, q ≠ q' → cell q ≠ cell q') ∧
      (∏ᶠ q ∈ {q ∈ supportSet p L S χ | Z < primeNorm q}, Z * θ ^ (cell q + 1)) *
        (∏ᶠ q ∈ {q ∈ supportSet p L S χ | primeNorm q ≤ Z}, primeNorm q) ≤ H ∧
      ∀ K ∈ Ks, ∀ I ∈ Is, (({q ∈ {q ∈ supportSet p L S χ | Z < primeNorm q} |
        (I b).1 ≤ ll q ∧ ll q < (I b).2 ∧ split K q}.ncard : ℕ) : ℝ) ≥
          ((I b).2 - (I b).1) / (8 * Module.finrank F K)) := fun χ => Iff.rfl
  clear_value b Z θ
  have hI : ∀ σ x χ, x ∈ tuples σ → χ ∈ fibre σ x →
      (RegularP p S Ks Is C₀ w H χ ↔ RegShape σ) ∧
        (RegShape σ → supportNorm p L S χ ≤ H) := by
    intro σ x χ hx hχ
    obtain ⟨hpw, hnd, he, hpq, -, -, hsχ, -, hdisj, hsmall, hlarge⟩ := hparts σ x χ hx hχ
    have hv : valid σ := hx.1
    have hll : ∀ q ∈ x, ll q = level (cell q) := fun q hq =>
      ite_eq_right (not_le.mpr (hpq q hq).2.2)
    have h1 : (supportSet p L S χ).ncard = σ.1.support.card + σ.2.length := by
      rw [hsχ, ncard_union_mem _ hnd hdisj, he, List.length_map]
    have h2 : {q ∈ supportSet p L S χ | primeNorm q ≤ Z}.ncard = σ.1.support.card := by
      rw [hsmall, Set.ncard_coe_finset]
    have h3 : ∀ t : ℝ, {q ∈ supportSet p L S χ | t ≤ ll q ∧ ll q ≤ t + w}.ncard =
        (σ.1.support.filter fun q => t ≤ ll q ∧ ll q ≤ t + w).card +
          σ.2.countP (fun e => t ≤ level e.1 ∧ level e.1 ≤ t + w) := by
      intro t
      rw [hsχ, ncard_union_filter _ hnd hdisj, he, List.countP_map]
      congr 1
      exact List.countP_congr fun q hq => by simp [φ, hll q hq]
    have h4 : (∏ᶠ q ∈ {q ∈ supportSet p L S χ | Z < primeNorm q}, Z * θ ^ (cell q + 1)) =
        (σ.2.map fun e => Z * θ ^ (e.1 + 1)).prod := by
      rw [hlarge, finprod_setOf_mem hnd, he, List.map_map]
      rfl
    have h5 : (∏ᶠ q ∈ {q ∈ supportSet p L S χ | primeNorm q ≤ Z}, primeNorm q) =
        setNorm σ.1.support := by
      rw [hsmall, finprod_mem_coe_finset]
      rfl
    have h7 : ∀ (m : Fin Ks.length) (I : ℝ → ℝ × ℝ),
        {q ∈ {q ∈ supportSet p L S χ | Z < primeNorm q} |
          (I b).1 ≤ ll q ∧ ll q < (I b).2 ∧ split (Ks.get m) q}.ncard =
        σ.2.countP (fun e => (I b).1 ≤ level e.1 ∧ level e.1 < (I b).2 ∧ e.2.1 m = true) := by
      intro m I
      rw [hlarge, he, List.countP_map]
      rw [show {q ∈ {q | q ∈ x} | (I b).1 ≤ ll q ∧ ll q < (I b).2 ∧ split (Ks.get m) q} =
        {q | q ∈ x ∧ ((I b).1 ≤ ll q ∧ ll q < (I b).2 ∧ split (Ks.get m) q)} from rfl,
        ncard_setOf_mem hnd]
      exact List.countP_congr fun q hq => by simp [φ, rec', hll q hq]
    have hR4a : ∀ q ∈ {q ∈ supportSet p L S χ | Z < primeNorm q},
        ∀ q' ∈ {q ∈ supportSet p L S χ | Z < primeNorm q}, q ≠ q' → cell q ≠ cell q' := by
      rw [hlarge]
      intro q hq q' hq' hne hc
      exact hne (injOn_of_pairwise_lt cell hpw q hq q' hq' hc)
    refine ⟨?_, ?_⟩
    · rw [hreg χ]
      constructor
      · rintro ⟨r1, r2, r3, -, r4, r5⟩
        refine ⟨hv, ?_, ?_, fun t => ?_, ?_, fun m I hI => ?_⟩
        · rw [h1] at r1
          exact r1
        · rw [h2] at r2
          exact r2
        · have r := r3 t
          rw [h3 t] at r
          exact r
        · rw [h4, h5] at r4
          exact r4
        · have r := r5 _ (List.get_mem Ks m) I hI
          rw [h7 m I] at r
          exact r
      · rintro ⟨-, r1, r2, r3, r4, r5⟩
        refine ⟨?_, ?_, fun t => ?_, hR4a, ?_, fun K hK I hI => ?_⟩
        · rw [h1]
          exact r1
        · rw [h2]
          exact r2
        · rw [h3 t]
          exact r3 t
        · rw [h4, h5]
          exact r4
        · obtain ⟨m, rfl⟩ := List.mem_iff_get.mp hK
          rw [h7 m I]
          exact r5 m I hI
    · intro hrs
      obtain ⟨-, -, -, -, r4, -⟩ := hrs
      have hsplit : supportNorm p L S χ = setNorm σ.1.support * (x.map primeNorm).prod := by
        show ∏ᶠ q ∈ supportSet p L S χ, primeNorm q = _
        rw [hsχ, finprod_mem_union (Set.disjoint_left.mpr fun q hq hq' => hdisj q hq' hq)
          (Finset.finite_toSet _) (List.finite_toSet x), finprod_mem_coe_finset,
          finprod_setOf_mem hnd]
        rfl
      have hle : (x.map primeNorm).prod ≤ (σ.2.map fun e => Z * θ ^ (e.1 + 1)).prod := by
        rw [he, List.map_map]
        exact prod_map_le_prod_map _ _ x fun q hq =>
          ⟨(primeNorm_pos q).le, (hcell q (hpq q hq).2.2).2.2.le⟩
      have ht0 : 0 ≤ setNorm σ.1.support := (setNorm_pos _).le
      rw [hsplit]
      calc setNorm σ.1.support * (x.map primeNorm).prod
          ≤ setNorm σ.1.support * (σ.2.map fun e => Z * θ ^ (e.1 + 1)).prod :=
            mul_le_mul_of_nonneg_left hle ht0
        _ = (σ.2.map fun e => Z * θ ^ (e.1 + 1)).prod * setNorm σ.1.support := mul_comm _ _
        _ ≤ H := r4
  have hcellX : ∀ σ, RegShape σ → ∀ e ∈ σ.2, Z * θ ^ (e.1 + 1) ≤ H := by
    intro σ hrs e he
    obtain ⟨⟨-, hc0, -⟩, -, -, -, r4, -⟩ := hrs
    have hge : ∀ y ∈ σ.2.map (fun e => Z * θ ^ (e.1 + 1)), 1 ≤ y := by
      intro y hy
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
      exact one_le_zpow_succ hZ1 hθ1.le (hc0 e he).1
    have h1 := le_prod_of_mem _ hge _ (List.mem_map.mpr ⟨e, he, rfl⟩)
    have h2 := one_le_setNorm σ.1.support
    have h0 : 0 ≤ (σ.2.map fun e => Z * θ ^ (e.1 + 1)).prod := by
      linarith [one_le_prod _ hge]
    exact h1.trans (le_trans (le_mul_of_one_le_right h0 h2) r4)
  obtain ⟨Lb, hLdef⟩ : ∃ Lb : ℕ, Lb = ⌊C₀ * b⌋₊ := ⟨_, rfl⟩
  let Ent : Finset (ℤ × (Fin Ks.length → Bool) × ZMod p) :=
    Finset.Icc (0 : ℤ) M ×ˢ ((Finset.univ : Finset (Fin Ks.length → Bool)) ×ˢ
      (Finset.univ : Finset (ZMod p)))
  obtain ⟨G, hGmem, hGsum⟩ := sum_inv_setNorm_support p ((primesUpTo F Z).filter (IsAllowed p S))
  let Sup := G ×ˢ listsUpTo Ent Lb
  have hsup : ∀ σ, RegShape σ → σ ∈ Sup := by
    intro σ hrs
    have hX' := hcellX σ hrs
    obtain ⟨⟨-, hc0, ht⟩, r1, -, -, -, -⟩ := hrs
    refine Finset.mem_product.mpr ⟨hGmem _ fun q hq => ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨(mem_primesUpTo hZ0.le q).mpr (ht q hq).2.2,
        And.intro (ht q hq).1 (ht q hq).2.1⟩
    · refine mem_listsUpTo Ent Lb _ ?_ fun e he => ?_
      · rw [hLdef]
        apply Nat.le_floor
        push_cast at r1
        have : (0 : ℝ) ≤ σ.1.support.card := Nat.cast_nonneg _
        linarith
      · exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨(hc0 e he).1,
          hcellM e.1 (hc0 e he).1 (hX' e he)⟩,
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
  have hRegFin : {σ | RegShape σ}.Finite := (Sup.finite_toSet).subset fun σ h => hsup σ h
  have htupFin : ∀ σ, RegShape σ → (tuples σ).Finite := by
    intro σ hrs
    refine (listsUpTo (primesUpTo F H) σ.2.length).finite_toSet.subset fun x hx => ?_
    obtain ⟨-, hf⟩ : valid σ ∧ List.Forall₂ (fun q e => q ∈ cand e) x σ.2 := hx
    refine mem_listsUpTo _ _ x hf.length_eq.le fun q hq => ?_
    obtain ⟨e, he, hqe⟩ := forall₂_exists_mem hf q hq
    obtain ⟨-, -, hZq, hce, -⟩ := hqe
    refine (mem_primesUpTo (by linarith) q).mpr ?_
    have h := (hcell q hZq).2.2
    rw [hce] at h
    exact (h.trans_le (hcellX σ hrs e he)).le
  have hfibE : ∀ σ x, (fibre σ x).encard ≤ E := by
    intro σ x
    rcases (fibre σ x).eq_empty_or_nonempty with h0 | ⟨χ₀, hχ₀⟩
    · rw [h0, Set.encard_empty]
      exact zero_le
    · obtain ⟨-, -, hg₀, hf₀⟩ : χ₀.1 ≠ 1 ∧
          supportSet p L S χ₀ = ↑σ.1.support ∪ {q | q ∈ x} ∧
          (∀ q ∈ σ.1.support, coord χ₀ q = σ.1 q) ∧
          List.Forall₂ (fun q e => coord χ₀ q = e.2.2) x σ.2 := hχ₀
      refine le_trans (Set.encard_le_encard fun χ hχ => ?_)
        (hfib (σ.1.support ∪ x.toFinset) (coord χ₀))
      obtain ⟨-, hs, hg, hf⟩ : χ.1 ≠ 1 ∧
          supportSet p L S χ = ↑σ.1.support ∪ {q | q ∈ x} ∧
          (∀ q ∈ σ.1.support, coord χ q = σ.1 q) ∧
          List.Forall₂ (fun q e => coord χ q = e.2.2) x σ.2 := hχ
      refine ⟨?_, fun q hq => ?_⟩
      · rw [hs, Finset.coe_union, List.coe_toFinset]
      · rcases Finset.mem_union.mp hq with hq | hq
        · show coord χ q = coord χ₀ q
          rw [hg q hq, hg₀ q hq]
        · have hm := (map_eq_of_forall₂ (f := coord χ)
            (g := fun e : ℤ × (Fin Ks.length → Bool) × ZMod p => e.2.2) hf).trans
            (map_eq_of_forall₂ (f := coord χ₀)
              (g := fun e : ℤ × (Fin Ks.length → Bool) × ZMod p => e.2.2) hf₀).symm
          exact List.map_inj_left.mp hm q (List.mem_toFinset.mp hq)
  have hfibFin : ∀ σ x, (fibre σ x).Finite := fun σ x => Set.finite_of_encard_le_coe (hfibE σ x)
  have huniq : ∀ σ σ' x x' χ, x ∈ tuples σ → x' ∈ tuples σ' → χ ∈ fibre σ x →
      χ ∈ fibre σ' x' → σ = σ' ∧ x = x' := by
    intro σ σ' x x' χ hx hx' hχ hχ'
    obtain ⟨hpw, -, he, -, -, -, -, hg, -, hsmall, hlarge⟩ := hparts σ x χ hx hχ
    obtain ⟨hpw', -, he', -, -, -, -, hg', -, hsmall', hlarge'⟩ := hparts σ' x' χ hx' hχ'
    have hxx : x = x' := list_eq_of_pairwise_lt cell hpw hpw' fun q =>
      Set.ext_iff.mp (hlarge.symm.trans hlarge') q
    have hss : σ.1.support = σ'.1.support := Finset.coe_injective (hsmall.symm.trans hsmall')
    have hgg : σ.1 = σ'.1 := by
      ext q
      by_cases hq : q ∈ σ.1.support
      · rw [← hg q hq, ← hg' q (hss ▸ hq)]
      · have hq' : q ∉ σ'.1.support := hss ▸ hq
        rw [Finsupp.notMem_support_iff.mp hq, Finsupp.notMem_support_iff.mp hq']
    exact ⟨Prod.ext hgg (by rw [he, he', hxx]), hxx⟩
  have hexist : ∀ χ, χ ∈ charSample p L S H → RegularP p S Ks Is C₀ w H χ →
      ∃ σ x, x ∈ tuples σ ∧ χ ∈ fibre σ x := by
    intro χ hχs hra
    obtain ⟨hfin, hall⟩ := hsupp χ
    have hAfin : {q ∈ supportSet p L S χ | Z < primeNorm q}.Finite :=
      hfin.subset fun q hq => hq.1
    have hTfin : {q ∈ supportSet p L S χ | primeNorm q ≤ Z}.Finite :=
      hfin.subset fun q hq => hq.1
    have hinj : Set.InjOn cell ↑hAfin.toFinset := by
      intro q hq q' hq' hc
      rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hq hq'
      by_contra hne
      exact ((hreg χ).mp hra).2.2.2.1 q hq q' hq' hne hc
    obtain ⟨x, hxm, hxw⟩ := exists_list_pairwise_lt cell hAfin.toFinset hinj
    have hxm' : ∀ q, q ∈ x ↔ q ∈ supportSet p L S χ ∧ Z < primeNorm q := fun q =>
      (hxm q).trans hAfin.mem_toFinset
    have hcoord : ∀ q ∈ supportSet p L S χ, coord χ q ≠ 0 := fun q hq h =>
      hnt χ q hq (toAdd_eq_zero.mp h)
    let g : PrimeIdeal F →₀ ZMod p := Finsupp.onFinset hTfin.toFinset
      (fun q => if q ∈ hTfin.toFinset then coord χ q else 0) (fun q hq => by
        by_contra h
        exact hq (ite_eq_right h))
    have hgv : ∀ q ∈ hTfin.toFinset, g q = coord χ q := fun q hq => ite_eq_left hq
    have hgs : g.support = hTfin.toFinset := by
      ext q
      constructor
      · intro hq
        by_contra h
        exact Finsupp.mem_support_iff.mp hq (ite_eq_right h)
      · intro hq
        rw [Finsupp.mem_support_iff, hgv q hq]
        exact hcoord q (hTfin.mem_toFinset.mp hq).1
    have hb := (forall₂_iff_map (R := fun q e => q ∈ cand e ∧ coord χ q = e.2.2)
      (fun q => q ∉ S ∧ Ideal.absNorm q.asIdeal ≡ 1 [MOD p] ∧ Z < primeNorm q) (φ χ)
      (hcand χ)).mpr ⟨rfl, fun q hq => ⟨((hxm' q).mp hq).1.1,
        (hall q ((hxm' q).mp hq).1).2, ((hxm' q).mp hq).2⟩⟩
    refine ⟨(g, x.map (φ χ)), x, ⟨⟨?_, ?_, ?_⟩, hb.imp fun _ _ h => h.1⟩,
      ⟨hχs.1, ?_, ?_, hb.imp fun _ _ h => h.2⟩⟩
    · exact (List.pairwise_map (f := φ χ) (R := fun a c => a.1 < c.1)).mpr hxw
    · intro e he
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
      exact ⟨(hcell q ((hxm' q).mp hq).2).1, hcoord q ((hxm' q).mp hq).1⟩
    · intro q hq
      rw [hgs, Set.Finite.mem_toFinset] at hq
      exact ⟨hq.1.1, (hall q hq.1).2, hq.2⟩
    · show supportSet p L S χ = ↑g.support ∪ {q | q ∈ x}
      rw [hgs]
      ext q
      constructor
      · intro hq
        rcases le_or_gt (primeNorm q) Z with h | h
        · exact Or.inl (Finset.mem_coe.mpr (hTfin.mem_toFinset.mpr ⟨hq, h⟩))
        · exact Or.inr ((hxm' q).mpr ⟨hq, h⟩)
      · rintro (hq | hq)
        · exact (hTfin.mem_toFinset.mp (Finset.mem_coe.mp hq)).1
        · exact ((hxm' q).mp hq).1
    · intro q hq
      rw [hgs] at hq
      exact (hgv q hq).symm
  have hRset : {χ | χ ∈ charSample p L S H ∧ RegularP p S Ks Is C₀ w H χ} =
      ⋃ σ ∈ {σ | RegShape σ}, ⋃ x ∈ tuples σ, fibre σ x := by
    ext χ
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨hs, hra⟩
      obtain ⟨σ, x, hx, hχ⟩ := hexist χ hs hra
      exact ⟨σ, (hI σ x χ hx hχ).1.mp hra, x, hx, hχ⟩
    · rintro ⟨σ, hσ, x, hx, hχ⟩
      exact ⟨⟨hχ.1, (hI σ x χ hx hχ).2 hσ⟩, (hI σ x χ hx hχ).1.mpr hσ⟩
  have hdisj1 : Set.PairwiseDisjoint {σ | RegShape σ} fun σ => ⋃ x ∈ tuples σ, fibre σ x := by
    intro σ _ σ' _ hne
    show Disjoint _ _
    refine Set.disjoint_left.mpr fun χ hχ hχ' => hne ?_
    simp only [Set.mem_iUnion] at hχ hχ'
    obtain ⟨x, hx, hχ⟩ := hχ
    obtain ⟨x', hx', hχ'⟩ := hχ'
    exact (huniq σ σ' x x' χ hx hx' hχ hχ').1
  have hdisj2 : ∀ σ, Set.PairwiseDisjoint (tuples σ) (fibre σ) := by
    intro σ x hx x' hx' hne
    show Disjoint _ _
    exact Set.disjoint_left.mpr fun χ hχ hχ' => hne (huniq σ σ x x' χ hx hx' hχ hχ').2
  have hE : ((Ent.card : ℕ) : ℝ) = ((M : ℝ) + 1) * 2 ^ Ks.length * p := by
    have hI0 : (Finset.Icc (0 : ℤ) M).card = M + 1 := by
      rw [Int.card_Icc]
      omega
    have : Ent.card = (M + 1) * (2 ^ Ks.length * p) := by
      simp only [Ent, Finset.card_product, hI0, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, ZMod.card]
    rw [this]
    push_cast
    ring
  have hMb : (M : ℝ) ≤ 2 * Real.exp (b ^ 2 + b) := by
    rw [hMdef]
    exact Nat.floor_le (by positivity)
  have hLb : (Lb : ℝ) ≤ C₀ * b := by
    rw [hLdef]
    exact Nat.floor_le (mul_nonneg hC₀.le (by linarith))
  have hG : ((Ent.card : ℕ) : ℝ) * (4 * n + 2) ≤ Real.exp (A * b ^ 2) := by
    rw [hE]
    have h1 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
    have h2 : (2 : ℝ) ^ Ks.length ≤ Real.exp Ks.length := by
      rw [← Real.exp_one_pow]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
    have h3 : (p : ℝ) ≤ Real.exp p := by linarith [Real.add_one_le_exp (p : ℝ)]
    have h4 : 4 * n + 2 ≤ Real.exp (4 * n + 1) := by linarith [Real.add_one_le_exp (4 * n + 1)]
    have h5 : (M : ℝ) + 1 ≤ Real.exp 2 * Real.exp (b ^ 2 + b) := by
      have := Real.one_le_exp (show (0 : ℝ) ≤ b ^ 2 + b by nlinarith)
      nlinarith
    have hb1 : (1 : ℝ) ≤ b ^ 2 := by nlinarith
    have hbb : b ≤ b ^ 2 := by nlinarith
    have h6 : 0 ≤ (4 * n + Ks.length + p) * (b ^ 2 - 1) :=
      mul_nonneg (by linarith) (by linarith)
    calc ((M : ℝ) + 1) * 2 ^ Ks.length * p * (4 * n + 2)
        ≤ (Real.exp 2 * Real.exp (b ^ 2 + b)) * Real.exp Ks.length * Real.exp p *
            Real.exp (4 * n + 1) := by
          have a1 := mul_le_mul h5 h2 (by positivity) (by positivity)
          have a2 := mul_le_mul a1 h3 (by positivity) (by positivity)
          exact mul_le_mul a2 h4 (by linarith) (by positivity)
      _ = Real.exp (2 + (b ^ 2 + b) + Ks.length + p + (4 * n + 1)) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (A * b ^ 2) := by
          apply Real.exp_le_exp.mpr
          rw [hA]
          nlinarith
  have hEnt1 : (1 : ℝ) ≤ Ent.card := by
    rw [hE]
    have h2k : (1 : ℝ) ≤ 2 ^ Ks.length := one_le_pow₀ (by norm_num)
    have hM1 : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM1 h2k) hp1
  have hb1 : (1 : ℝ) ≤ b := by linarith
  have hlist : ∀ c : ℝ, 1 ≤ c → c ≤ 4 * n + 2 →
      ∑ e ∈ listsUpTo Ent Lb, c ^ e.length ≤ Real.exp (C₀ * (1 + A) * b ^ 3) := by
    intro c hc1 hc
    calc ∑ e ∈ listsUpTo Ent Lb, c ^ e.length
        = ∑ e ∈ listsUpTo Ent Lb, (e.map fun _ => c).prod := by
          simp only [prod_map_const]
      _ ≤ ∑ i ∈ Finset.range (Lb + 1), (∑ _x ∈ Ent, c) ^ i :=
          sum_listsUpTo_le Ent _ (fun _ => by linarith) Lb
      _ ≤ ((Lb : ℝ) + 1) * (∑ _x ∈ Ent, c) ^ Lb := by
          refine sum_range_pow_le ?_ Lb
          rw [Finset.sum_const, nsmul_eq_mul]
          nlinarith
      _ ≤ _ := by
          refine exp_bound_of_le hb1 hC₀ hA0 hLb ?_ ?_
          · rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
          · rw [Finset.sum_const, nsmul_eq_mul]
            exact le_trans (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)) hG
  have hsmallsum : ∑ g ∈ G, (setNorm g.support)⁻¹ ≤ D9 * b ^ (8 * kappa p F L) := by
    rw [hGsum]
    have e : ∏ q ∈ (primesUpTo F Z).filter (IsAllowed p S), (1 + ((p : ℝ) - 1) / primeNorm q) =
        ∏ q ∈ primesUpTo F Z, (1 + allowedWeight p S q / primeNorm q) := by
      rw [Finset.prod_filter]
      refine Finset.prod_congr rfl fun q _ => ?_
      unfold allowedWeight
      split_ifs <;> simp
    have h8 : b ^ (8 * kappa p F L) = (b ^ 8) ^ kappa p F L := by
      rw [Real.rpow_mul (by linarith), show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    rw [e, h8, hD9, ← hlogZ]
    exact hprod Z hZ3
  have hcount : ∀ σ, RegShape σ → (σ.2.map fun e => (size e.1 : ℝ)).prod ≤
      (2 * n + 1) ^ σ.2.length * (H / setNorm σ.1.support) := by
    intro σ hrs
    obtain ⟨⟨-, hc0, -⟩, -, -, -, r4, -⟩ := hrs
    have hsz : ∀ e ∈ σ.2, 0 ≤ (size e.1 : ℝ) ∧
        (size e.1 : ℝ) ≤ (2 * n + 1) * (Z * θ ^ (e.1 + 1)) := by
      intro e he
      have h1 := one_le_zpow_succ hZ1 hθ1.le (hc0 e he).1
      have h2 := Int.ceil_lt_add_one (2 * n * Z * θ ^ (e.1 + 1))
      have h3 := Int.le_ceil (2 * n * Z * θ ^ (e.1 + 1))
      have h4 : 0 ≤ 2 * n * Z * θ ^ (e.1 + 1) := by
        have := mul_nonneg hZ0.le (zpow_nonneg hθ0.le (e.1 + 1))
        nlinarith
      have hs : (size e.1 : ℝ) = ((⌈2 * n * Z * θ ^ (e.1 + 1)⌉ : ℤ) : ℝ) := by
        rw [← hn]
      rw [hs]
      refine ⟨h4.trans h3, ?_⟩
      nlinarith
    have hP := prod_map_le_prod_map _ _ σ.2 hsz
    rw [prod_map_const_mul] at hP
    have hT := setNorm_pos σ.1.support
    have hge : ∀ y ∈ σ.2.map (fun e => Z * θ ^ (e.1 + 1)), 1 ≤ y := by
      intro y hy
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
      exact one_le_zpow_succ hZ1 hθ1.le (hc0 e he).1
    have hPT : (σ.2.map fun e => Z * θ ^ (e.1 + 1)).prod ≤ H / setNorm σ.1.support := by
      rw [le_div_iff₀ hT]
      exact r4
    exact hP.trans (mul_le_mul_of_nonneg_left hPT (pow_nonneg (by linarith) _))
  have hH0 : 0 ≤ H := by linarith
  refine ⟨fun σ x hx χ hχ => hI σ x χ hx hχ, hRegFin, fun σ hσ => ⟨htupFin σ hσ,
    fun x _ => hfibFin σ x⟩, fun Φ => ?_, hfibE, fun c => ?_, ?_, fun g => ?_, ?_⟩
  · rw [hRset, finsum_mem_biUnion hdisj1 hRegFin fun σ hσ =>
      (htupFin σ hσ).biUnion fun x _ => hfibFin σ x]
    refine finsum_mem_congr rfl fun σ hσ => ?_
    rw [finsum_mem_biUnion (hdisj2 σ) (htupFin σ hσ) fun x _ => hfibFin σ x]
  · have hY : 0 ≤ Z * θ ^ (c + 1) := mul_nonneg hZ0.le (zpow_nonneg hθ0.le _)
    have hsub : {q | q ∉ S ∧ Z < primeNorm q ∧ cell q = c} ⊆
        {q : PrimeIdeal F | primeNorm q ≤ Z * θ ^ (c + 1)} := by
      rintro q ⟨-, hq, rfl⟩
      exact (hcell q hq).2.2.le
    have hfin : {q : PrimeIdeal F | primeNorm q ≤ Z * θ ^ (c + 1)}.Finite := by
      rw [show {q : PrimeIdeal F | primeNorm q ≤ Z * θ ^ (c + 1)} =
        ↑(primesUpTo F (Z * θ ^ (c + 1))) from Set.ext fun q => (mem_primesUpTo hY q).symm]
      exact Finset.finite_toSet _
    have h1 := Set.ncard_le_ncard hsub hfin
    have h2 := card_primes_le (F := F) _ hY
    have h3 : ((({q | q ∉ S ∧ Z < primeNorm q ∧ cell q = c} : Set (PrimeIdeal F)).ncard : ℤ) :
        ℝ) ≤ 2 * (Module.finrank ℚ F : ℝ) * Z * θ ^ (c + 1) := by
      have h1' : (({q | q ∉ S ∧ Z < primeNorm q ∧ cell q = c} : Set (PrimeIdeal F)).ncard :
          ℝ) ≤ (({q : PrimeIdeal F | primeNorm q ≤ Z * θ ^ (c + 1)}.ncard : ℕ) : ℝ) := by
        exact_mod_cast h1
      push_cast
      linarith
    exact Int.cast_le.mp (h3.trans (Int.le_ceil _))
  · have hg0 : ∀ σ : (PrimeIdeal F →₀ ZMod p) × List (ℤ × (Fin Ks.length → Bool) × ZMod p),
        0 ≤ (2 * n + 1) ^ σ.2.length * (H / setNorm σ.1.support) := by
      intro σ
      exact mul_nonneg (pow_nonneg (by linarith) _) (div_nonneg hH0 (setNorm_pos _).le)
    rw [finsum_mem_eq_finite_toFinset_sum _ hRegFin]
    have hs0 : 0 ≤ ∑ g ∈ G, (setNorm g.support)⁻¹ :=
      Finset.sum_nonneg fun g _ => inv_nonneg.mpr (setNorm_pos _).le
    have hfin9 := rpow_le_exp_cube (κ := 8 * kappa p F L) hb1 (by linarith) hD90
    have hbk : 0 ≤ b ^ (8 * kappa p F L) := Real.rpow_nonneg (by linarith) _
    have hl0 : 0 ≤ ∑ e ∈ listsUpTo Ent Lb, (2 * n + 1) ^ e.length :=
      Finset.sum_nonneg fun e _ => pow_nonneg (by linarith) _
    calc ∑ σ ∈ hRegFin.toFinset, (σ.2.map fun x => (size x.1 : ℝ)).prod
        ≤ ∑ σ ∈ hRegFin.toFinset, (2 * n + 1) ^ σ.2.length * (H / setNorm σ.1.support) :=
          Finset.sum_le_sum fun σ hσ => hcount σ (hRegFin.mem_toFinset.mp hσ)
      _ ≤ ∑ σ ∈ Sup, (2 * n + 1) ^ σ.2.length * (H / setNorm σ.1.support) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun σ hσ => hsup σ (hRegFin.mem_toFinset.mp hσ)) fun σ _ _ => hg0 σ
      _ = H * ((∑ g ∈ G, (setNorm g.support)⁻¹) *
            ∑ e ∈ listsUpTo Ent Lb, (2 * n + 1) ^ e.length) := by
          rw [Finset.sum_product, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [div_eq_mul_inv]
          ring
      _ ≤ H * ((D9 * b ^ (8 * kappa p F L)) * Real.exp (C₀ * (1 + A) * b ^ 3)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hsmallsum (hlist _ (by linarith) (by linarith))
            hl0 (mul_nonneg hD90 hbk)) hH0
      _ ≤ H * (Real.exp ((8 * kappa p F L + D9) * b ^ 3) *
            Real.exp (C₀ * (1 + A) * b ^ 3)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfin9 (Real.exp_pos _).le) hH0
      _ = H * Real.exp ((C₀ * (1 + A) + 8 * kappa p F L + D9) * b ^ 3) := by
          rw [← Real.exp_add]
          ring_nf
  · have hsubA : {σ : (PrimeIdeal F →₀ ZMod p) × List (ℤ × (Fin Ks.length → Bool) × ZMod p) |
        σ.1 = g ∧ RegShape σ} ⊆ ↑((listsUpTo Ent Lb).image fun e => (g, e)) := by
      rintro σ ⟨h1, hrs⟩
      have hm := hsup σ hrs
      rw [Finset.mem_product] at hm
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨σ.2, hm.2, by rw [← h1]⟩)
    have hAfin := (Finset.finite_toSet _).subset hsubA
    rw [finsum_mem_eq_finite_toFinset_sum _ hAfin]
    have hT := setNorm_pos g.support
    have hHT : 0 ≤ H / setNorm g.support := div_nonneg hH0 hT.le
    calc ∑ σ ∈ hAfin.toFinset, (2 : ℝ) ^ σ.2.length * (σ.2.map fun x => (size x.1 : ℝ)).prod
        ≤ ∑ σ ∈ hAfin.toFinset, (4 * n + 2) ^ σ.2.length * (H / setNorm g.support) := by
          refine Finset.sum_le_sum fun σ hσ => ?_
          obtain ⟨h1, hrs⟩ := hAfin.mem_toFinset.mp hσ
          have h := hcount σ hrs
          rw [h1] at h
          have e : (4 * n + 2) ^ σ.2.length * (H / setNorm g.support) =
              (2 : ℝ) ^ σ.2.length * ((2 * n + 1) ^ σ.2.length * (H / setNorm g.support)) := by
            rw [show 4 * n + 2 = 2 * (2 * n + 1) by ring, mul_pow, mul_assoc]
          rw [e]
          exact mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ ∑ σ ∈ (listsUpTo Ent Lb).image (fun e => (g, e)),
            (4 * n + 2) ^ σ.2.length * (H / setNorm g.support) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun σ hσ => Finset.mem_coe.mp (hsubA (hAfin.mem_toFinset.mp hσ)))
            fun _ _ _ => mul_nonneg (pow_nonneg (by linarith) _) hHT
      _ = ∑ e ∈ listsUpTo Ent Lb, (4 * n + 2) ^ e.length * (H / setNorm g.support) :=
          Finset.sum_image fun e _ e' _ h => (Prod.ext_iff.mp h).2
      _ = H / setNorm g.support * ∑ e ∈ listsUpTo Ent Lb, (4 * n + 2) ^ e.length := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun e _ => mul_comm _ _
      _ ≤ H / setNorm g.support * Real.exp (C₀ * (1 + A) * b ^ 3) :=
          mul_le_mul_of_nonneg_left (hlist _ (by linarith) le_rfl) hHT
      _ ≤ H / setNorm g.support * Real.exp ((C₀ * (1 + A) + 8 * kappa p F L + D9) * b ^ 3) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
            (by linarith) (pow_nonneg (by linarith) 3))) hHT
  · have hGs : {g : PrimeIdeal F →₀ ZMod p | ∃ σ, σ.1 = g ∧ RegShape σ} ⊆ ↑G := by
      rintro g ⟨σ, rfl, hrs⟩
      exact (Finset.mem_product.mp (hsup σ hrs)).1
    have hGfin := (Finset.finite_toSet G).subset hGs
    rw [finsum_mem_eq_finite_toFinset_sum _ hGfin]
    have hbk : 0 ≤ b ^ (8 * kappa p F L) := Real.rpow_nonneg (by linarith) _
    calc ∑ g ∈ hGfin.toFinset, (setNorm g.support)⁻¹ ≤ ∑ g ∈ G, (setNorm g.support)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun g hg => Finset.mem_coe.mp (hGs (hGfin.mem_toFinset.mp hg)))
            fun g _ _ => inv_nonneg.mpr (setNorm_pos _).le
      _ ≤ D9 * b ^ (8 * kappa p F L) := hsmallsum
      _ ≤ (C₀ * (1 + A) + 8 * kappa p F L + D9) * b ^ (8 * kappa p F L) := by
          apply mul_le_mul_of_nonneg_right _ hbk
          linarith

end B0199.Moment.Arith
