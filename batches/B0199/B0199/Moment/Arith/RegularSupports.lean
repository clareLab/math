module

public import B0199.Moment.Arith.SplitWeights

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField Filter Topology
open B0198.Moment.Arith (cellIndex cellIndex_bounds loglogLevel)
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F] {L : Type} [Field L]
  [Algebra F L] [IsAlgClosure F L]

theorem rapidlyDecreasing_exists_support {S : Finset (PrimeIdeal F)}
    (hS : ∀ q : PrimeIdeal F, (p : 𝓞 F) ∈ q.asIdeal → q ∈ S)
    (R : ℝ → Finset (PrimeIdeal F) → Prop)
    (hR : ∀ M : ℕ, ∃ A : ℝ, ∀ᶠ H : ℝ in atTop,
      (∑ᶠ h ∈ {h : Finset (PrimeIdeal F) | setNorm h ≤ H ∧ R H h}, supportWeight p S h) *
        Real.log (Real.log H) ^ M ≤ A * scale p F L H) :
    RapidlyDecreasing p L S fun H χ =>
      ∃ h : Finset (PrimeIdeal F), (↑h : Set (PrimeIdeal F)) = supportSet p L S χ ∧ R H h :=
  rapidlyDecreasing_of_weights hS _ R (Eventually.of_forall fun H χ _ h hh hq => by
    obtain ⟨h', hh', hr⟩ := hq
    rw [← hh', Finset.coe_inj] at hh
    rw [hh]
    exact hr) hR

theorem cell_product_le {Z θ : ℝ} (hZ : 0 < Z) (hθ : 1 < θ) (h : Finset (PrimeIdeal F)) :
    (∏ q ∈ h.filter (fun q => Z < primeNorm q), Z * θ ^ (cellIndex Z θ q + 1)) *
      ∏ q ∈ h.filter (fun q => primeNorm q ≤ Z), primeNorm q ≤ θ ^ h.card * setNorm h := by
  have hθ0 : 0 < θ := by linarith
  have h1 : ∏ q ∈ h.filter (fun q => Z < primeNorm q), Z * θ ^ (cellIndex Z θ q + 1) ≤
      ∏ q ∈ h.filter (fun q => Z < primeNorm q), (θ * primeNorm q) := by
    refine Finset.prod_le_prod₀ (fun q _ => by positivity) fun q hq => ?_
    obtain ⟨-, hlo, -⟩ := cellIndex_bounds hZ hθ (Finset.mem_filter.mp hq).2
    rw [zpow_add_one₀ hθ0.ne']
    nlinarith
  have h2 : ∏ q ∈ h.filter (fun q => Z < primeNorm q), (θ * primeNorm q) =
      θ ^ (h.filter (fun q => Z < primeNorm q)).card *
        ∏ q ∈ h.filter (fun q => Z < primeNorm q), primeNorm q := by
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  have h3 : (∏ q ∈ h.filter (fun q => Z < primeNorm q), primeNorm q) *
      ∏ q ∈ h.filter (fun q => primeNorm q ≤ Z), primeNorm q = setNorm h := by
    have e : h.filter (fun q => primeNorm q ≤ Z) = h.filter (fun q => ¬ Z < primeNorm q) :=
      Finset.filter_congr fun q _ => not_lt.symm
    rw [e, Finset.prod_filter_mul_prod_filter_not]
    rfl
  have h4 : θ ^ (h.filter (fun q => Z < primeNorm q)).card ≤ θ ^ h.card :=
    pow_le_pow_right₀ hθ.le (Finset.card_filter_le _ _)
  have h5 : 0 ≤ ∏ q ∈ h.filter (fun q => primeNorm q ≤ Z), primeNorm q :=
    Finset.prod_nonneg fun q _ => (primeNorm_pos q).le
  calc _ ≤ (∏ q ∈ h.filter (fun q => Z < primeNorm q), (θ * primeNorm q)) *
        ∏ q ∈ h.filter (fun q => primeNorm q ≤ Z), primeNorm q :=
        mul_le_mul_of_nonneg_right h1 h5
    _ = θ ^ (h.filter (fun q => Z < primeNorm q)).card * setNorm h := by
        rw [h2, mul_assoc, h3]
    _ ≤ θ ^ h.card * setNorm h := mul_le_mul_of_nonneg_right h4 (setNorm_pos h).le

omit [IsAlgClosure F L] in
theorem regularP_of (S : Finset (PrimeIdeal F)) (Ks : List (IntermediateField F L))
    (Is : List (ℝ → ℝ × ℝ)) (H : ℝ) (χ : PChar p F L) (h : Finset (PrimeIdeal F))
    (hs : (↑h : Set (PrimeIdeal F)) = supportSet p L S χ) (hb2 : 2 ≤ Real.log (Real.log H))
    (n1 : ¬ 12 * (p : ℝ) * Real.log (Real.log H) < h.card)
    (n2 : ¬ Real.log (Real.log H) ^ (1 / 10 : ℝ) < (h.filter fun q =>
      primeNorm q ≤ Real.exp (Real.log (Real.log H) ^ 8)).card)
    (n3 : ¬ ∃ t : ℝ, Real.log (Real.log H) ^ (1 / 5 : ℝ) < ((h.filter fun q =>
      t ≤ loglogLevel (Real.exp (Real.log (Real.log H) ^ 8))
        (1 + Real.exp (-Real.log (Real.log H) ^ 2)) q ∧
      loglogLevel (Real.exp (Real.log (Real.log H) ^ 8))
        (1 + Real.exp (-Real.log (Real.log H) ^ 2)) q ≤ t + 1).card : ℝ))
    (n4 : ¬ ∃ q ∈ h, ∃ q' ∈ h, q ≠ q' ∧
      Real.exp (Real.log (Real.log H) ^ 8) < primeNorm q ∧
      Real.exp (Real.log (Real.log H) ^ 8) < primeNorm q' ∧
      cellIndex (Real.exp (Real.log (Real.log H) ^ 8))
          (1 + Real.exp (-Real.log (Real.log H) ^ 2)) q =
        cellIndex (Real.exp (Real.log (Real.log H) ^ 8))
          (1 + Real.exp (-Real.log (Real.log H) ^ 2)) q')
    (n5 : ¬ ((h.card : ℝ) ≤ 12 * (p : ℝ) * Real.log (Real.log H) ∧
      H < (1 + Real.exp (-Real.log (Real.log H) ^ 2)) ^ h.card * setNorm h))
    (n6 : ∀ K ∈ Ks, ∀ I ∈ Is, ¬ (((h.filter fun q =>
        Real.exp (Real.log (Real.log H) ^ 8) < primeNorm q ∧
        (I (Real.log (Real.log H))).1 ≤ loglogLevel
          (Real.exp (Real.log (Real.log H) ^ 8))
          (1 + Real.exp (-Real.log (Real.log H) ^ 2)) q ∧
        loglogLevel (Real.exp (Real.log (Real.log H) ^ 8))
          (1 + Real.exp (-Real.log (Real.log H) ^ 2)) q < (I (Real.log (Real.log H))).2 ∧
        ∀ g ∈ decomposition L (.inl q), g ∈ K.fixingSubgroup).card : ℝ) <
      ((I (Real.log (Real.log H))).2 - (I (Real.log (Real.log H))).1) /
        (8 * Module.finrank F K))) :
    RegularP p S Ks Is (12 * p) 1 H χ := by
  unfold RegularP
  rw [← hs]
  intro b Z θ s large small cell ll split
  have hsep : ∀ P : PrimeIdeal F → Prop, {q ∈ (↑h : Set (PrimeIdeal F)) | P q} = ↑(h.filter P) :=
    fun P => (Finset.coe_filter P h).symm
  obtain ⟨-, hθ1, -⟩ := cell_parameters hb2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (((↑h : Set (PrimeIdeal F)).ncard : ℕ) : ℝ) ≤ 12 * p * b
    rw [Set.ncard_coe_finset]
    exact not_lt.mp n1
  · show (({q ∈ (↑h : Set (PrimeIdeal F)) | primeNorm q ≤ Z}.ncard : ℕ) : ℝ) ≤ b ^ (1 / 10 : ℝ)
    rw [hsep, Set.ncard_coe_finset]
    exact not_lt.mp n2
  · intro t
    show (({q ∈ (↑h : Set (PrimeIdeal F)) | t ≤ loglogLevel Z θ q ∧
      loglogLevel Z θ q ≤ t + 1}.ncard : ℕ) : ℝ) ≤ b ^ (1 / 5 : ℝ)
    rw [hsep, Set.ncard_coe_finset]
    exact not_lt.mp fun hlt => n3 ⟨t, by convert hlt⟩
  · intro q hq q' hq' hne heq
    exact n4 ⟨q, Finset.mem_coe.mp hq.1, q', Finset.mem_coe.mp hq'.1, hne, hq.2, hq'.2, heq⟩
  · show (∏ᶠ q ∈ {q ∈ (↑h : Set (PrimeIdeal F)) | Z < primeNorm q},
        Z * θ ^ (cellIndex Z θ q + 1)) *
      (∏ᶠ q ∈ {q ∈ (↑h : Set (PrimeIdeal F)) | primeNorm q ≤ Z}, primeNorm q) ≤ H
    rw [hsep, hsep, finprod_mem_coe_finset, finprod_mem_coe_finset]
    exact (cell_product_le (Real.exp_pos _) hθ1 h).trans
      (not_lt.mp fun hlt => n5 ⟨not_lt.mp n1, hlt⟩)
  · intro K hK I hI
    have e : {q ∈ large | (I b).1 ≤ ll q ∧ ll q < (I b).2 ∧ split K q} =
        ↑(h.filter fun q => Z < primeNorm q ∧ (I b).1 ≤ loglogLevel Z θ q ∧
          loglogLevel Z θ q < (I b).2 ∧ ∀ g ∈ decomposition L (.inl q), g ∈ K.fixingSubgroup) := by
      ext q
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, large, s, Finset.mem_coe]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, h2⟩, h3⟩
    rw [e, Set.ncard_coe_finset]
    exact not_lt.mp (n6 K hK I hI)

theorem supportMoments : SupportMomentsP := by
  intro p _ F L _ _ _ _ _ S hS Ks hKs Is δ hδ hI
  have hp0 := (Fact.out : p.Prime).pos
  refine ⟨12 * p, 1, by positivity, one_pos, fun M => ?_, supportMoments_second p F L S hS⟩
  have h1 := rapidlyDecreasing_exists_support hS _ (weight_many_primes p L S hS)
  have h2 := rapidlyDecreasing_exists_support hS _ (weight_many_small_primes p L S hS)
  have h3 := rapidlyDecreasing_exists_support hS _ (weight_window (L := L) S hS)
  have h4 := rapidlyDecreasing_exists_support hS _ (weight_same_cell L S hS)
  have h5 := rapidlyDecreasing_exists_support hS _ (weight_boundary p L S hS)
  have h6 := RapidlyDecreasing.exists_mem hS Ks fun K hK => RapidlyDecreasing.exists_mem hS Is
    fun I hI' => rapidlyDecreasing_exists_support hS _
      (weight_split p L S hS K (hKs K hK) I hδ (hI I hI'))
  have hb : Tendsto (fun H : ℝ => Real.log (Real.log H)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hR := (((((h1.or h2).or h3).or h4).or h5).or h6).mono hS
    (Q' := fun H χ => ¬ RegularP p S Ks Is (12 * p) 1 H χ) (by
      filter_upwards [hb.eventually_ge_atTop 2] with H hb2 χ hχ hnr
      obtain ⟨hfin, -⟩ := supportSet_spec S hS χ
      set h := hfin.toFinset with hhdef
      have hs : (↑h : Set (PrimeIdeal F)) = supportSet p L S χ := hfin.coe_toFinset
      by_contra hcon
      apply hnr
      refine regularP_of S Ks Is H χ h hs hb2
        (fun hr => hcon (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨h, hs, hr⟩))))))
        (fun hr => hcon (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨h, hs, hr⟩))))))
        (fun hr => hcon (Or.inl (Or.inl (Or.inl (Or.inr ⟨h, hs, hr⟩)))))
        (fun hr => hcon (Or.inl (Or.inl (Or.inr ⟨h, hs, hr⟩))))
        (fun hr => hcon (Or.inl (Or.inr ⟨h, hs, hr⟩)))
        (fun K hK I hI' hr => hcon (Or.inr ⟨K, hK, I, hI', h, hs, hr⟩)))
  exact hR M

end B0199.Moment.Arith
