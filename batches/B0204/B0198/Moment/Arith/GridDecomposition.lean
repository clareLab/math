module

public import B0198.Moment.Arith.Grid

@[expose] public section

namespace B0198.Moment.Arith

open B0198.Arithmetic B0198.Twists NumberField Filter Topology
open scoped nonZeroDivisors Classical

set_option maxHeartbeats 3200000 in
theorem gridDecompositionAll : GridDecompositionAll := by
  intro F L _ _ _ _ _ S hS Ks _ Is δ _ _ C₀ w hC₀ hw
  obtain ⟨Cf, hCf⟩ := oddPrimes_fibre_bound S
  obtain ⟨CM, hCM, hM⟩ := mertens F
  have : Finite (LocalClasses S) := finiteLocalClasses F S
  let : Fintype (LocalClasses S) := Fintype.ofFinite _
  have hnLC : 0 < Fintype.card (LocalClasses S) := Fintype.card_pos_iff.mpr ⟨1⟩
  have hn1 : 1 ≤ Module.finrank ℚ F := Module.finrank_pos
  refine ⟨Real.log (Fintype.card (LocalClasses S)) + CM + 4 +
      C₀ * (2 * Module.finrank ℚ F + Ks.length + 5), Cf, 2 ^ 16, fun X hX => ?_⟩
  intro b Z ρ cell ll split level size cand valid tuples fibre RegShape
  have hb : 2 ≤ b := two_le_loglog hX
  have hX2 : 2 ≤ X := le_trans (by norm_num) hX
  have hexpb : Real.exp b = Real.log X := exp_loglog hX2
  have hb8 : (2 : ℝ) ≤ b ^ 8 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hb 8
    norm_num at this
    linarith
  have hZ1 : 1 ≤ Z := Real.one_le_exp (by positivity)
  have hZ0 : 0 < Z := Real.exp_pos _
  have hZ3 : (3 : ℝ) ≤ Z := by
    have h1 := Real.add_one_le_exp 2
    have h2 : Real.exp 2 ≤ Real.exp (b ^ 8) := Real.exp_le_exp.mpr hb8
    show (3 : ℝ) ≤ Real.exp (b ^ 8)
    linarith
  have hy0 : 0 < Real.exp (-b) := Real.exp_pos _
  have hy1 : Real.exp (-b) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hρ1 : 1 < ρ := by
    show 1 < 1 + Real.exp (-b)
    linarith
  have hρ0 : 0 < ρ := by linarith
  have hlogρ : Real.exp (-b) / 2 ≤ Real.log ρ := half_le_log_one_add hy0.le hy1
  have hcell : ∀ q : PrimeIdeal F, Z < primeNorm q →
      0 ≤ cell q ∧ Z * ρ ^ cell q ≤ primeNorm q ∧ primeNorm q < Z * ρ ^ (cell q + 1) :=
    fun q hq => cell_bounds hZ0 hρ1 hq
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = ⌊2 * Real.exp (2 * b)⌋₊ := ⟨_, rfl⟩
  have hcellM : ∀ c : ℤ, 0 ≤ c → Z * ρ ^ (c + 1) ≤ X → c ≤ M := by
    intro c hc h
    have hcr : (0 : ℝ) ≤ c := by exact_mod_cast hc
    have h1 := cell_le_of_le hZ1 hρ1 h
    rw [← hexpb] at h1
    have hE0 : Real.exp b ≠ 0 := (Real.exp_pos b).ne'
    have h2 : ((c : ℝ) + 1) * (Real.exp (-b) / 2) ≤ Real.exp b :=
      le_trans (mul_le_mul_of_nonneg_left hlogρ (by linarith)) h1
    rw [Real.exp_neg] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * Real.exp b)
    have hi : Real.exp b * (Real.exp b)⁻¹ = 1 := mul_inv_cancel₀ hE0
    have e1 : 2 * Real.exp b * (((c : ℝ) + 1) * ((Real.exp b)⁻¹ / 2)) = (c : ℝ) + 1 := by
      calc 2 * Real.exp b * (((c : ℝ) + 1) * ((Real.exp b)⁻¹ / 2))
          = ((c : ℝ) + 1) * (Real.exp b * (Real.exp b)⁻¹) := by ring
        _ = (c : ℝ) + 1 := by rw [hi, mul_one]
    have e2 : Real.exp (2 * b) = Real.exp b * Real.exp b := by
      rw [← Real.exp_add]
      ring_nf
    rw [e1] at h3
    have h4 : ((c.toNat : ℕ) : ℝ) ≤ 2 * Real.exp (2 * b) := by
      have e3 : ((c.toNat : ℕ) : ℝ) = (c : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hc
      rw [e3, e2]
      linarith
    have h5 : c.toNat ≤ M := hMdef ▸ Nat.le_floor h4
    omega
  let rec' : PrimeIdeal F → Fin Ks.length → Bool := fun q m => decide (split (Ks.get m) q)
  let φ : PrimeIdeal F → ℤ × (Fin Ks.length → Bool) := fun q => (cell q, rec' q)
  have hcand : ∀ q x, q ∈ cand x ↔ (q ∉ S ∧ Z < primeNorm q) ∧ x = φ q := by
    intro q x
    show (q ∉ S ∧ Z < primeNorm q ∧ cell q = x.1 ∧ ∀ m, (split (Ks.get m) q ↔ x.2 m = true)) ↔ _
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨h1, h2⟩, Prod.ext h3.symm (funext fun m => ?_)⟩
      exact Bool.eq_iff_iff.mpr ((h4 m).symm.trans decide_eq_true_iff.symm)
    · rintro ⟨⟨h1, h2⟩, rfl⟩
      exact ⟨h1, h2, rfl, fun m => decide_eq_true_iff.symm⟩
  have htup : ∀ σ p, p ∈ tuples σ ↔
      valid σ ∧ (σ.2.2 = p.map φ ∧ ∀ q ∈ p, q ∉ S ∧ Z < primeNorm q) := by
    intro σ p
    show (valid σ ∧ List.Forall₂ (fun q e => q ∈ cand e) p σ.2.2) ↔ _
    rw [forall₂_iff_map _ φ hcand]
  have hparts : ∀ σ p a, p ∈ tuples σ → a ∈ fibre σ p →
      p.Pairwise (fun x y => cell x < cell y) ∧ p.Nodup ∧ σ.2.2 = p.map φ ∧
      (∀ q ∈ p, q ∉ S ∧ Z < primeNorm q) ∧ (∀ q ∈ σ.2.1, q ∉ S ∧ primeNorm q ≤ Z) ∧
      (∀ x ∈ σ.2.2, 0 ≤ x.1) ∧ oddPrimes S a = ↑σ.2.1 ∪ {q | q ∈ p} ∧
      localize S a = σ.1 ∧ (∀ q ∈ p, q ∉ σ.2.1) ∧
      {q ∈ oddPrimes S a | primeNorm q ≤ Z} = ↑σ.2.1 ∧
      {q ∈ oddPrimes S a | Z < primeNorm q} = {q | q ∈ p} := by
    intro σ p a hp ha
    obtain ⟨⟨hpw, hc0, ht⟩, he, hpq⟩ := (htup σ p).mp hp
    obtain ⟨hodd, hloc⟩ := ha
    have hodd' : oddPrimes S a = ↑σ.2.1 ∪ {q | q ∈ p} := hodd
    have hpw' : p.Pairwise fun x y => cell x < cell y := by
      rw [he] at hpw
      exact (List.pairwise_map (f := φ) (R := fun x y => x.1 < y.1)).mp hpw
    have hdisj : ∀ q ∈ p, q ∉ σ.2.1 := fun q hq hq' =>
      absurd (ht q hq').2 (not_le.mpr (hpq q hq).2)
    refine ⟨hpw', nodup_of_pairwise_lt cell hpw', he, hpq, ht, hc0, hodd', hloc, hdisj, ?_, ?_⟩
    · rw [hodd']
      ext q
      constructor
      · rintro ⟨h | h, h'⟩
        · exact h
        · exact absurd h' (not_le.mpr (hpq q h).2)
      · intro h
        exact ⟨Or.inl h, (ht q h).2⟩
    · rw [hodd']
      ext q
      constructor
      · rintro ⟨h | h, h'⟩
        · exact absurd (ht q h).2 (not_le.mpr h')
        · exact h
      · intro h
        exact ⟨Or.inr h, (hpq q h).2⟩
  have hreg : ∀ a, Regular S Ks Is C₀ w X a ↔
      (((oddPrimes S a).ncard : ℝ) ≤ C₀ * b ∧
      (({q ∈ oddPrimes S a | primeNorm q ≤ Z}.ncard : ℕ) : ℝ) ≤ b ^ (1/10 : ℝ) ∧
      (∀ t : ℝ, (({q ∈ oddPrimes S a | t ≤ ll q ∧ ll q ≤ t + w}.ncard : ℕ) : ℝ) ≤
        b ^ (1/5 : ℝ)) ∧
      (∀ q ∈ {q ∈ oddPrimes S a | Z < primeNorm q},
        ∀ q' ∈ {q ∈ oddPrimes S a | Z < primeNorm q}, q ≠ q' → cell q ≠ cell q') ∧
      (∏ᶠ q ∈ {q ∈ oddPrimes S a | Z < primeNorm q}, Z * ρ ^ (cell q + 1)) *
        (∏ᶠ q ∈ {q ∈ oddPrimes S a | primeNorm q ≤ Z}, primeNorm q) *
        (localWeight S (localize S a))⁻¹ ≤ X ∧
      ∀ K ∈ Ks, ∀ I ∈ Is, (({q ∈ {q ∈ oddPrimes S a | Z < primeNorm q} |
        (I b).1 ≤ ll q ∧ ll q ≤ (I b).2 ∧ split K q}.ncard : ℕ) : ℝ) ≥
          ((I b).2 - (I b).1) / (8 * Module.finrank F K)) := fun a => Iff.rfl
  have hloglogZ : Real.log (Real.log Z) = 8 * Real.log b := by
    show Real.log (Real.log (Real.exp (b ^ 8))) = _
    rw [Real.log_exp, Real.log_pow]
    norm_num
  clear_value b Z ρ
  have hI : ∀ σ p a, p ∈ tuples σ → a ∈ fibre σ p →
      (Regular S Ks Is C₀ w X a ↔ RegShape σ) ∧ (RegShape σ → discriminantNorm a ≤ X) := by
    intro σ p a hp ha
    obtain ⟨hpw, hnd, he, hpq, ht, hc0, hodd, hloc, hdisj, hsmall, hlarge⟩ :=
      hparts σ p a hp ha
    have hv : valid σ := ((htup σ p).mp hp).1
    have hll : ∀ q ∈ p, ll q = level (cell q) := fun q hq =>
      ite_eq_right (not_le.mpr (hpq q hq).2)
    have h1 : (oddPrimes S a).ncard = σ.2.1.card + σ.2.2.length := by
      rw [hodd, ncard_union_mem _ hnd hdisj, he, List.length_map]
    have h2 : {q ∈ oddPrimes S a | primeNorm q ≤ Z}.ncard = σ.2.1.card := by
      rw [hsmall, Set.ncard_coe_finset]
    have h3 : ∀ t : ℝ, {q ∈ oddPrimes S a | t ≤ ll q ∧ ll q ≤ t + w}.ncard =
        (σ.2.1.filter fun q => t ≤ ll q ∧ ll q ≤ t + w).card +
          σ.2.2.countP (fun x => t ≤ level x.1 ∧ level x.1 ≤ t + w) := by
      intro t
      rw [hodd, ncard_union_filter _ hnd hdisj, he, List.countP_map]
      congr 1
      exact List.countP_congr fun q hq => by simp [φ, hll q hq]
    have h4 : (∏ᶠ q ∈ {q ∈ oddPrimes S a | Z < primeNorm q}, Z * ρ ^ (cell q + 1)) =
        (σ.2.2.map fun x => Z * ρ ^ (x.1 + 1)).prod := by
      rw [hlarge, finprod_setOf_mem hnd, he, List.map_map]
      rfl
    have h5 : (∏ᶠ q ∈ {q ∈ oddPrimes S a | primeNorm q ≤ Z}, primeNorm q) =
        ∏ q ∈ σ.2.1, primeNorm q := by
      rw [hsmall, finprod_mem_coe_finset]
    have h7 : ∀ (m : Fin Ks.length) (I : ℝ → ℝ × ℝ),
        {q ∈ {q ∈ oddPrimes S a | Z < primeNorm q} |
          (I b).1 ≤ ll q ∧ ll q ≤ (I b).2 ∧ split (Ks.get m) q}.ncard =
        σ.2.2.countP (fun x => (I b).1 ≤ level x.1 ∧ level x.1 ≤ (I b).2 ∧ x.2 m = true) := by
      intro m I
      rw [hlarge, he, List.countP_map]
      rw [show {q ∈ {q | q ∈ p} | (I b).1 ≤ ll q ∧ ll q ≤ (I b).2 ∧ split (Ks.get m) q} =
        {q | q ∈ p ∧ ((I b).1 ≤ ll q ∧ ll q ≤ (I b).2 ∧ split (Ks.get m) q)} from rfl,
        ncard_setOf_mem hnd]
      exact List.countP_congr fun q hq => by simp [φ, rec', hll q hq]
    have hR4a : ∀ q ∈ {q ∈ oddPrimes S a | Z < primeNorm q},
        ∀ q' ∈ {q ∈ oddPrimes S a | Z < primeNorm q}, q ≠ q' → cell q ≠ cell q' := by
      rw [hlarge]
      intro q hq q' hq' hne hc
      exact hne (injOn_of_pairwise_lt cell hpw q hq q' hq' hc)
    refine ⟨?_, ?_⟩
    · rw [hreg a]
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
        · rw [h4, h5, hloc] at r4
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
        · rw [h4, h5, hloc]
          exact r4
        · obtain ⟨m, rfl⟩ := List.mem_iff_get.mp hK
          rw [h7 m I]
          exact r5 m I hI
    · intro hrs
      obtain ⟨-, -, -, -, r4, -⟩ := hrs
      obtain ⟨-, -, hdisc⟩ := oddPrimes_discriminant S hS a
      have hsplit : ∏ᶠ q ∈ oddPrimes S a, primeNorm q =
          (∏ q ∈ σ.2.1, primeNorm q) * (p.map primeNorm).prod := by
        rw [hodd, finprod_mem_union (Set.disjoint_left.mpr fun q hq hq' => hdisj q hq' hq)
          (Finset.finite_toSet _) (List.finite_toSet p), finprod_mem_coe_finset,
          finprod_setOf_mem hnd]
      have hle : (p.map primeNorm).prod ≤ (σ.2.2.map fun x => Z * ρ ^ (x.1 + 1)).prod := by
        rw [he, List.map_map]
        exact prod_map_le_prod_map _ _ p fun q hq =>
          ⟨(primeNorm_pos q).le, (hcell q (hpq q hq).2).2.2.le⟩
      have hw0 := localWeight_pos S (localize S a)
      have ht0 : 0 ≤ ∏ q ∈ σ.2.1, primeNorm q :=
        Finset.prod_nonneg fun q _ => (primeNorm_pos q).le
      rw [← hloc] at r4
      have e : (discriminantNorm a : ℝ) =
          (∏ᶠ q ∈ oddPrimes S a, primeNorm q) * (localWeight S (localize S a))⁻¹ := by
        rw [← hdisc, mul_assoc, mul_inv_cancel₀ hw0.ne', mul_one]
      have key : (discriminantNorm a : ℝ) ≤ X := by
        rw [e, hsplit]
        calc (∏ q ∈ σ.2.1, primeNorm q) * (p.map primeNorm).prod *
              (localWeight S (localize S a))⁻¹
            ≤ (∏ q ∈ σ.2.1, primeNorm q) * (σ.2.2.map fun x => Z * ρ ^ (x.1 + 1)).prod *
              (localWeight S (localize S a))⁻¹ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle ht0)
                (inv_nonneg.mpr hw0.le)
          _ = (σ.2.2.map fun x => Z * ρ ^ (x.1 + 1)).prod * (∏ q ∈ σ.2.1, primeNorm q) *
              (localWeight S (localize S a))⁻¹ := by ring
          _ ≤ X := r4
      exact_mod_cast key
  have hcellX : ∀ σ, RegShape σ → ∀ x ∈ σ.2.2, Z * ρ ^ (x.1 + 1) ≤ X := by
    intro σ hrs x hx
    obtain ⟨⟨-, hc0, -⟩, -, -, -, r4, -⟩ := hrs
    have hge : ∀ y ∈ σ.2.2.map (fun x => Z * ρ ^ (x.1 + 1)), 1 ≤ y := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact one_le_zpow_succ hZ1 hρ1.le (hc0 x hx)
    have h1 := le_prod_of_mem _ hge _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
    have h2 : 1 ≤ ∏ q ∈ σ.2.1, primeNorm q := by
      calc (1 : ℝ) = ∏ _q ∈ σ.2.1, (1 : ℝ) := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun q _ =>
          le_trans (by norm_num) (primeNorm_two_le q)
    have h3 := one_le_inv_localWeight S σ.1
    have h0 : 0 ≤ (σ.2.2.map fun x => Z * ρ ^ (x.1 + 1)).prod := by
      linarith [one_le_prod _ hge]
    refine h1.trans (le_trans ?_ r4)
    rw [mul_assoc]
    exact le_mul_of_one_le_right h0 (one_le_mul_of_one_le_of_one_le h2 h3)
  obtain ⟨Lb, hLdef⟩ : ∃ Lb : ℕ, Lb = ⌊C₀ * b⌋₊ := ⟨_, rfl⟩
  let Ent : Finset (ℤ × (Fin Ks.length → Bool)) :=
    Finset.Icc (0 : ℤ) M ×ˢ (Finset.univ : Finset (Fin Ks.length → Bool))
  let Sup := (Finset.univ : Finset (LocalClasses S)) ×ˢ
    ((primesUpTo F Z).powerset ×ˢ listsUpTo Ent Lb)
  have hsup : ∀ σ, RegShape σ → σ ∈ Sup := by
    intro σ hrs
    have hX' := hcellX σ hrs
    obtain ⟨⟨-, hc0, ht⟩, r1, -, -, -, -⟩ := hrs
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_powerset.mpr fun q hq => (mem_primesUpTo hZ0.le q).mpr (ht q hq).2
    · refine mem_listsUpTo Ent Lb _ ?_ fun x hx => ?_
      · rw [hLdef]
        apply Nat.le_floor
        push_cast at r1
        have : (0 : ℝ) ≤ σ.2.1.card := Nat.cast_nonneg _
        linarith
      · exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hc0 x hx, hcellM x.1 (hc0 x hx)
          (hX' x hx)⟩, Finset.mem_univ _⟩
  have hRegFin : {σ | RegShape σ}.Finite := (Sup.finite_toSet).subset fun σ h => hsup σ h
  have htupFin : ∀ σ, RegShape σ → (tuples σ).Finite := by
    intro σ hrs
    refine (listsUpTo (primesUpTo F X) σ.2.2.length).finite_toSet.subset fun p hp => ?_
    obtain ⟨-, he, hpq⟩ := (htup σ p).mp hp
    refine mem_listsUpTo _ _ p (by rw [he, List.length_map]) fun q hq => ?_
    refine (mem_primesUpTo (by positivity) q).mpr ?_
    have hmem : φ q ∈ σ.2.2 := by
      rw [he]
      exact List.mem_map.mpr ⟨q, hq, rfl⟩
    exact ((hcell q (hpq q hq).2).2.2.trans_le (hcellX σ hrs _ hmem)).le
  have hfibFin : ∀ σ p, (fibre σ p).Finite := fun σ p =>
    (hCf (↑σ.2.1 ∪ {q | q ∈ p})).1.subset fun a ha => ha.1
  have huniq : ∀ σ σ' p p' a, p ∈ tuples σ → p' ∈ tuples σ' → a ∈ fibre σ p →
      a ∈ fibre σ' p' → σ = σ' ∧ p = p' := by
    intro σ σ' p p' a hp hp' ha ha'
    obtain ⟨hpw, -, he, -, -, -, -, hloc, -, hsmall, hlarge⟩ := hparts σ p a hp ha
    obtain ⟨hpw', -, he', -, -, -, -, hloc', -, hsmall', hlarge'⟩ := hparts σ' p' a hp' ha'
    have hpp : p = p' := list_eq_of_pairwise_lt cell hpw hpw' fun x =>
      Set.ext_iff.mp (hlarge.symm.trans hlarge') x
    have htt : σ.2.1 = σ'.2.1 := Finset.coe_injective (hsmall.symm.trans hsmall')
    exact ⟨Prod.ext (hloc.symm.trans hloc') (Prod.ext htt (by rw [he, he', hpp])), hpp⟩
  have hexist : ∀ a, Regular S Ks Is C₀ w X a → ∃ σ p, p ∈ tuples σ ∧ a ∈ fibre σ p := by
    intro a hra
    obtain ⟨-, hfin, -⟩ := oddPrimes_discriminant S hS a
    have hAfin : {q ∈ oddPrimes S a | Z < primeNorm q}.Finite := hfin.subset fun q hq => hq.1
    have hTfin : {q ∈ oddPrimes S a | primeNorm q ≤ Z}.Finite := hfin.subset fun q hq => hq.1
    have hinj : Set.InjOn cell ↑hAfin.toFinset := by
      intro q hq q' hq' hc
      rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hq hq'
      by_contra hne
      exact ((hreg a).mp hra).2.2.2.1 q hq q' hq' hne hc
    obtain ⟨p, hpm, hpw⟩ := exists_list_pairwise_lt cell hAfin.toFinset hinj
    have hpm' : ∀ q, q ∈ p ↔ q ∈ oddPrimes S a ∧ Z < primeNorm q := fun q =>
      (hpm q).trans hAfin.mem_toFinset
    refine ⟨(localize S a, hTfin.toFinset, p.map φ), p,
      (htup _ p).mpr ⟨⟨?_, ?_, ?_⟩, rfl, ?_⟩, ?_, rfl⟩
    · exact (List.pairwise_map (f := φ) (R := fun x y => x.1 < y.1)).mpr hpw
    · intro x hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      exact (hcell q ((hpm' q).mp hq).2).1
    · intro q hq
      rw [Set.Finite.mem_toFinset] at hq
      exact ⟨hq.1.1, hq.2⟩
    · intro q hq
      exact ⟨((hpm' q).mp hq).1.1, ((hpm' q).mp hq).2⟩
    · show oddPrimes S a = _
      ext q
      constructor
      · intro hq
        rcases le_or_gt (primeNorm q) Z with h | h
        · exact Or.inl (Finset.mem_coe.mpr (hTfin.mem_toFinset.mpr ⟨hq, h⟩))
        · exact Or.inr ((hpm' q).mpr ⟨hq, h⟩)
      · rintro (hq | hq)
        · exact (hTfin.mem_toFinset.mp (Finset.mem_coe.mp hq)).1
        · exact ((hpm' q).mp hq).1
  have hRset : {a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧ Regular S Ks Is C₀ w X a} =
      ⋃ σ ∈ {σ | RegShape σ}, ⋃ p ∈ tuples σ, fibre σ p := by
    ext a
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨-, hra⟩
      obtain ⟨σ, p, hp, ha⟩ := hexist a hra
      exact ⟨σ, (hI σ p a hp ha).1.mp hra, p, hp, ha⟩
    · rintro ⟨σ, hσ, p, hp, ha⟩
      exact ⟨⟨Set.mem_univ a, (hI σ p a hp ha).2 hσ⟩, (hI σ p a hp ha).1.mpr hσ⟩
  have hdisj1 : Set.PairwiseDisjoint {σ | RegShape σ} fun σ => ⋃ p ∈ tuples σ, fibre σ p := by
    intro σ _ σ' _ hne
    show Disjoint _ _
    refine Set.disjoint_left.mpr fun a ha ha' => hne ?_
    simp only [Set.mem_iUnion] at ha ha'
    obtain ⟨p, hp, ha⟩ := ha
    obtain ⟨p', hp', ha'⟩ := ha'
    exact (huniq σ σ' p p' a hp hp' ha ha').1
  have hdisj2 : ∀ σ, Set.PairwiseDisjoint (tuples σ) (fibre σ) := by
    intro σ p hp p' hp' hne
    show Disjoint _ _
    exact Set.disjoint_left.mpr fun a ha ha' => hne (huniq σ σ p p' a hp hp' ha ha').2
  have hE : ((Ent.card : ℕ) : ℝ) = ((M : ℝ) + 1) * 2 ^ Ks.length := by
    have : Ent.card = (M + 1) * 2 ^ Ks.length := by
      simp only [Ent, Finset.card_product, Int.card_Icc, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
      congr 1
    rw [this]
    push_cast
    ring
  have hMb : (M : ℝ) ≤ 2 * Real.exp (2 * b) := by
    rw [hMdef]
    exact Nat.floor_le (by positivity)
  have hLb : (Lb : ℝ) ≤ C₀ * b := by
    rw [hLdef]
    exact Nat.floor_le (by positivity)
  obtain ⟨n, hn⟩ : ∃ n : ℝ, (Module.finrank ℚ F : ℝ) = n := ⟨_, rfl⟩
  have hn1' : (1 : ℝ) ≤ n := by
    rw [← hn]
    exact_mod_cast hn1
  have hk0 : (0 : ℝ) ≤ Ks.length := Nat.cast_nonneg _
  have hG : ((Ent.card : ℕ) : ℝ) * (2 * n + 1) ≤
      Real.exp ((2 * n + Ks.length + 4) * b) := by
    rw [hE]
    have h1 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
    have h2 : (2 : ℝ) ^ Ks.length ≤ Real.exp Ks.length := by
      rw [← Real.exp_one_pow]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
    have h3 : 2 * n + 1 ≤ Real.exp (2 * n) := by linarith [Real.add_one_le_exp (2 * n)]
    have h4 : (M : ℝ) + 1 ≤ 3 * Real.exp (2 * b) := by
      have := Real.one_le_exp (show (0 : ℝ) ≤ 2 * b by linarith)
      linarith
    have h5 : (2 + Ks.length + 2 * n + 2 * b : ℝ) ≤ (2 * n + Ks.length + 4) * b := by
      nlinarith
    calc ((M : ℝ) + 1) * 2 ^ Ks.length * (2 * n + 1)
        ≤ (Real.exp 2 * Real.exp (2 * b)) * Real.exp Ks.length * Real.exp (2 * n) := by
          gcongr
          nlinarith [Real.exp_pos (2 * b)]
      _ = Real.exp (2 + Ks.length + 2 * n + 2 * b) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          ring_nf
      _ ≤ Real.exp ((2 * n + Ks.length + 4) * b) := Real.exp_le_exp.mpr h5
  have hbound : ∀ G' : ℝ, 0 ≤ G' → G' ≤ ((Ent.card : ℕ) : ℝ) * (2 * n + 1) →
      ((Lb : ℝ) + 1) * G' ^ Lb ≤ Real.exp ((C₀ + (2 * n + Ks.length + 4) * C₀) * b ^ 2) := by
    intro G' hG0 hG'
    have hb2 : b ≤ b ^ 2 := by nlinarith
    have h1 : (Lb : ℝ) + 1 ≤ Real.exp (C₀ * b ^ 2) := by
      have := Real.add_one_le_exp (C₀ * b)
      have h' : Real.exp (C₀ * b) ≤ Real.exp (C₀ * b ^ 2) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb2 hC₀.le)
      linarith
    have h2 : G' ^ Lb ≤ Real.exp ((2 * n + Ks.length + 4) * C₀ * b ^ 2) := by
      calc G' ^ Lb ≤ Real.exp ((2 * n + Ks.length + 4) * b) ^ Lb :=
            pow_le_pow_left₀ hG0 (hG'.trans hG) _
        _ = Real.exp (Lb * ((2 * n + Ks.length + 4) * b)) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp ((2 * n + Ks.length + 4) * C₀ * b ^ 2) := by
          apply Real.exp_le_exp.mpr
          have hc : 0 ≤ (2 * n + Ks.length + 4) * b := by positivity
          nlinarith
    calc ((Lb : ℝ) + 1) * G' ^ Lb
        ≤ Real.exp (C₀ * b ^ 2) * Real.exp ((2 * n + Ks.length + 4) * C₀ * b ^ 2) :=
          mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
      _ = Real.exp ((C₀ + (2 * n + Ks.length + 4) * C₀) * b ^ 2) := by
          rw [← Real.exp_add]
          ring_nf
  have hEnt1 : (1 : ℝ) ≤ Ent.card := by
    rw [hE]
    have : (1 : ℝ) ≤ 2 ^ Ks.length := one_le_pow₀ (by norm_num)
    have : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    nlinarith
  have hlogc : 0 ≤ Real.log (Fintype.card (LocalClasses S)) :=
    Real.log_nonneg (by exact_mod_cast hnLC)
  have hb1 : (1 : ℝ) ≤ b ^ 2 := by nlinarith
  refine ⟨fun σ p hp a ha => hI σ p a hp ha, hRegFin, fun σ hσ => ⟨htupFin σ hσ,
    fun p _ => hfibFin σ p⟩, fun Φ => ?_, fun σ p => ?_, fun c => ?_, ?_, fun ξ t => ?_⟩
  · rw [hRset, finsum_mem_biUnion hdisj1 hRegFin fun σ hσ =>
      (htupFin σ hσ).biUnion fun p _ => hfibFin σ p]
    refine finsum_mem_congr rfl fun σ hσ => ?_
    rw [finsum_mem_biUnion (hdisj2 σ) (htupFin σ hσ) fun p _ => hfibFin σ p]
  · have h := Set.ncard_le_ncard (fun a (ha : a ∈ fibre σ p) => (ha.1 : oddPrimes S a = _))
      (hCf (↑σ.2.1 ∪ {q | q ∈ p})).1
    exact_mod_cast h.trans (hCf _).2
  · have hY : 0 ≤ Z * ρ ^ (c + 1) := mul_nonneg hZ0.le (zpow_nonneg hρ0.le _)
    have hsub : {p | p ∉ S ∧ Z < primeNorm p ∧ cell p = c} ⊆
        {p : PrimeIdeal F | primeNorm p ≤ Z * ρ ^ (c + 1)} := by
      rintro q ⟨-, hq, rfl⟩
      exact (hcell q hq).2.2.le
    have hfin : {p : PrimeIdeal F | primeNorm p ≤ Z * ρ ^ (c + 1)}.Finite := by
      rw [show {p : PrimeIdeal F | primeNorm p ≤ Z * ρ ^ (c + 1)} =
        ↑(primesUpTo F (Z * ρ ^ (c + 1))) from Set.ext fun p => (mem_primesUpTo hY p).symm]
      exact Finset.finite_toSet _
    have h1 := Set.ncard_le_ncard hsub hfin
    have h2 := card_primes_le (F := F) _ hY
    have h3 : ((({p | p ∉ S ∧ Z < primeNorm p ∧ cell p = c} : Set (PrimeIdeal F)).ncard : ℤ) :
        ℝ) ≤ 2 * (Module.finrank ℚ F : ℝ) * Z * ρ ^ (c + 1) := by
      have h1' : (({p | p ∉ S ∧ Z < primeNorm p ∧ cell p = c} : Set (PrimeIdeal F)).ncard :
          ℝ) ≤ (({p : PrimeIdeal F | primeNorm p ≤ Z * ρ ^ (c + 1)}.ncard : ℕ) : ℝ) := by
        exact_mod_cast h1
      push_cast
      linarith
    exact Int.cast_le.mp (h3.trans (Int.le_ceil _))
  · rw [hn]
    have hg0 : ∀ σ : LocalClasses S × Finset (PrimeIdeal F) × List (ℤ × (Fin Ks.length → Bool)),
        0 ≤ (2 * n + 1) ^ σ.2.2.length * ((X : ℝ) * ∏ q ∈ σ.2.1, (primeNorm q)⁻¹) := by
      intro σ
      have : 0 ≤ ∏ q ∈ σ.2.1, (primeNorm q)⁻¹ :=
        Finset.prod_nonneg fun q _ => inv_nonneg.mpr (primeNorm_pos q).le
      positivity
    have hcount : ∀ σ, RegShape σ → (σ.2.2.map fun x => (size x.1 : ℝ)).prod ≤
        (2 * n + 1) ^ σ.2.2.length * ((X : ℝ) * ∏ q ∈ σ.2.1, (primeNorm q)⁻¹) := by
      intro σ hrs
      obtain ⟨⟨-, hc0, -⟩, -, -, -, r4, -⟩ := hrs
      have hsz : ∀ x ∈ σ.2.2, 0 ≤ (size x.1 : ℝ) ∧
          (size x.1 : ℝ) ≤ (2 * n + 1) * (Z * ρ ^ (x.1 + 1)) := by
        intro x hx
        have h1 := one_le_zpow_succ hZ1 hρ1.le (hc0 x hx)
        have h2 := Int.ceil_lt_add_one (2 * n * Z * ρ ^ (x.1 + 1))
        have h3 := Int.le_ceil (2 * n * Z * ρ ^ (x.1 + 1))
        have h4 : 0 ≤ 2 * n * Z * ρ ^ (x.1 + 1) := by
          have := mul_nonneg hZ0.le (zpow_nonneg hρ0.le (x.1 + 1))
          nlinarith
        have e : 2 * n * Z * ρ ^ (x.1 + 1) = 2 * n * (Z * ρ ^ (x.1 + 1)) := by ring
        have hs : (size x.1 : ℝ) = ((⌈2 * n * Z * ρ ^ (x.1 + 1)⌉ : ℤ) : ℝ) := by
          rw [← hn]
        rw [hs]
        refine ⟨h4.trans h3, ?_⟩
        nlinarith
      have hP := prod_map_le_prod_map _ _ σ.2.2 hsz
      rw [prod_map_const_mul] at hP
      have hT : 0 < ∏ q ∈ σ.2.1, primeNorm q := Finset.prod_pos fun q _ => primeNorm_pos q
      have hge : ∀ y ∈ σ.2.2.map (fun x => Z * ρ ^ (x.1 + 1)), 1 ≤ y := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        exact one_le_zpow_succ hZ1 hρ1.le (hc0 x hx)
      have hP0 : 0 ≤ (σ.2.2.map fun x => Z * ρ ^ (x.1 + 1)).prod := by
        linarith [one_le_prod _ hge]
      have hPT : (σ.2.2.map fun x => Z * ρ ^ (x.1 + 1)).prod ≤
          (X : ℝ) * ∏ q ∈ σ.2.1, (primeNorm q)⁻¹ := by
        rw [Finset.prod_inv_distrib, ← div_eq_mul_inv, le_div_iff₀ hT]
        refine le_trans ?_ r4
        exact le_mul_of_one_le_right (mul_nonneg hP0 hT.le) (one_le_inv_localWeight S σ.1)
      exact hP.trans (mul_le_mul_of_nonneg_left hPT (by positivity))
    rw [finsum_mem_eq_finite_toFinset_sum _ hRegFin]
    have hlist : ∑ e ∈ listsUpTo Ent Lb, (2 * n + 1) ^ e.length ≤
        Real.exp ((C₀ + (2 * n + Ks.length + 4) * C₀) * b ^ 2) := by
      calc ∑ e ∈ listsUpTo Ent Lb, (2 * n + 1) ^ e.length
          = ∑ e ∈ listsUpTo Ent Lb, (e.map fun _ => 2 * n + 1).prod := by
            simp only [prod_map_const]
        _ ≤ ∑ i ∈ Finset.range (Lb + 1), (∑ _x ∈ Ent, (2 * n + 1)) ^ i :=
            sum_listsUpTo_le Ent _ (fun _ => by linarith) Lb
        _ ≤ ((Lb : ℝ) + 1) * (∑ _x ∈ Ent, (2 * n + 1)) ^ Lb := by
            refine sum_range_pow_le ?_ Lb
            rw [Finset.sum_const, nsmul_eq_mul]
            nlinarith
        _ ≤ _ := by
            refine hbound _ ?_ ?_
            · rw [Finset.sum_const, nsmul_eq_mul]
              positivity
            · rw [Finset.sum_const, nsmul_eq_mul]
    have hsmallsum := sum_powerset_inv_le (hM Z hZ3)
    have hlogb : 8 * Real.log b ≤ 4 * b ^ 2 := by
      have := Real.log_le_sub_one_of_pos (show 0 < b by linarith)
      nlinarith
    calc ∑ σ ∈ hRegFin.toFinset, (σ.2.2.map fun x => (size x.1 : ℝ)).prod
        ≤ ∑ σ ∈ hRegFin.toFinset,
            (2 * n + 1) ^ σ.2.2.length * ((X : ℝ) * ∏ q ∈ σ.2.1, (primeNorm q)⁻¹) :=
          Finset.sum_le_sum fun σ hσ => hcount σ (hRegFin.mem_toFinset.mp hσ)
      _ ≤ ∑ σ ∈ Sup,
            (2 * n + 1) ^ σ.2.2.length * ((X : ℝ) * ∏ q ∈ σ.2.1, (primeNorm q)⁻¹) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun σ hσ => hsup σ (hRegFin.mem_toFinset.mp hσ))
            fun σ _ _ => hg0 σ
      _ = (Fintype.card (LocalClasses S) : ℝ) * ((X : ℝ) *
            ((∑ t ∈ (primesUpTo F Z).powerset, ∏ q ∈ t, (primeNorm q)⁻¹) *
              ∑ e ∈ listsUpTo Ent Lb, (2 * n + 1) ^ e.length)) := by
          rw [Finset.sum_product]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          congr 1
          rw [Finset.sum_product, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun e _ => by ring
      _ ≤ Real.exp (Real.log (Fintype.card (LocalClasses S))) * ((X : ℝ) *
            (Real.exp (4 * b ^ 2 + CM) *
              Real.exp ((C₀ + (2 * n + Ks.length + 4) * C₀) * b ^ 2))) := by
          rw [Real.exp_log (by exact_mod_cast hnLC)]
          have hs0 : 0 ≤ ∑ t ∈ (primesUpTo F Z).powerset, ∏ q ∈ t, (primeNorm q)⁻¹ :=
            Finset.sum_nonneg fun t _ =>
              Finset.prod_nonneg fun q _ => inv_nonneg.mpr (primeNorm_pos q).le
          have hs1 : ∑ t ∈ (primesUpTo F Z).powerset, ∏ q ∈ t, (primeNorm q)⁻¹ ≤
              Real.exp (4 * b ^ 2 + CM) := by
            refine hsmallsum.trans (Real.exp_le_exp.mpr ?_)
            rw [hloglogZ]
            linarith
          gcongr
      _ = (X : ℝ) * Real.exp (Real.log (Fintype.card (LocalClasses S)) + (4 * b ^ 2 + CM) +
            (C₀ + (2 * n + Ks.length + 4) * C₀) * b ^ 2) := by
          simp only [Real.exp_add]
          ring
      _ ≤ (X : ℝ) * Real.exp ((Real.log (Fintype.card (LocalClasses S)) + CM + 4 +
            C₀ * (2 * n + Ks.length + 5)) * b ^ 2) := by
          gcongr
          nlinarith
  · rw [hn]
    have hsubA : {σ : LocalClasses S × Finset (PrimeIdeal F) × List (ℤ × (Fin Ks.length → Bool))
        | σ.1 = ξ ∧ σ.2.1 = t ∧ RegShape σ} ⊆
        ↑((listsUpTo Ent Lb).image fun e => (ξ, t, e)) := by
      rintro σ ⟨h1, h2, hrs⟩
      have hm := hsup σ hrs
      rw [Finset.mem_product, Finset.mem_product] at hm
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨σ.2.2, hm.2.2, by rw [← h1, ← h2]⟩)
    have hAfin := (Finset.finite_toSet _).subset hsubA
    rw [finsum_mem_eq_finite_toFinset_sum _ hAfin]
    have h2E : ((Ent.card : ℕ) : ℝ) * 2 ≤ ((Ent.card : ℕ) : ℝ) * (2 * n + 1) := by
      nlinarith
    calc ∑ σ ∈ hAfin.toFinset, (2 : ℝ) ^ σ.2.2.length
        ≤ ∑ σ ∈ (listsUpTo Ent Lb).image (fun e => (ξ, t, e)), (2 : ℝ) ^ σ.2.2.length :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun σ hσ => Finset.mem_coe.mp (hsubA (hAfin.mem_toFinset.mp hσ)))
            fun _ _ _ => by positivity
      _ = ∑ e ∈ listsUpTo Ent Lb, (2 : ℝ) ^ e.length :=
          Finset.sum_image fun e _ e' _ h => (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2
      _ = ∑ e ∈ listsUpTo Ent Lb, (e.map fun _ => (2 : ℝ)).prod := by
          simp only [prod_map_const]
      _ ≤ ∑ i ∈ Finset.range (Lb + 1), (∑ _x ∈ Ent, (2 : ℝ)) ^ i :=
          sum_listsUpTo_le Ent _ (fun _ => by norm_num) Lb
      _ ≤ ((Lb : ℝ) + 1) * (∑ _x ∈ Ent, (2 : ℝ)) ^ Lb := by
          refine sum_range_pow_le ?_ Lb
          rw [Finset.sum_const, nsmul_eq_mul]
          nlinarith
      _ ≤ Real.exp ((C₀ + (2 * n + Ks.length + 4) * C₀) * b ^ 2) := by
          refine hbound _ ?_ ?_
          · rw [Finset.sum_const, nsmul_eq_mul]
            positivity
          · rw [Finset.sum_const, nsmul_eq_mul]
            exact h2E
      _ ≤ Real.exp ((Real.log (Fintype.card (LocalClasses S)) + CM + 4 +
            C₀ * (2 * n + Ks.length + 5)) * b ^ 2) := by
          apply Real.exp_le_exp.mpr
          nlinarith

theorem gridDecomposition : GridDecomposition := by
  intro F L _ _ _ _ _ S hS _
  exact gridDecompositionAll F L S hS

end B0198.Moment.Arith
