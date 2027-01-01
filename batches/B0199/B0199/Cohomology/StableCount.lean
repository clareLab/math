module

public import B0199.Cohomology.StableLimit

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology Matrix IntegralRepresentation

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [Field L] [Algebra F L] {m : ℕ}
  {σ : IntegralRepresentation p Gal(L/F) m}

theorem exists_integral_basis_global [CompactSpace Gal(L/F)]
    (W : Submodule ℚ_[p] (H1P p σ.toFun)) [FiniteDimensional ℚ_[p] W] :
    ∃ (a : ℕ) (u : Fin (Module.finrank ℚ_[p] W) → cocyclesP p σ.toFun),
      (∀ k g, (u k).1 g ∈ integralCube p m) ∧
      (∀ k, Submodule.Quotient.mk (u k) =
        ((p : ℚ_[p]) ^ a) • ((Module.finBasis ℚ_[p] W k : W) : H1P p σ.toFun)) ∧
      ∀ μ : Fin (Module.finrank ℚ_[p] W) → ℚ_[p],
        (∃ y, ∀ g, ∑ k, μ k • (u k).1 g = σ.toFun g y - y) → μ = 0 := by
  let B := Module.finBasis ℚ_[p] W
  have hrep : ∀ k, ∃ u : cocyclesP p σ.toFun,
      Submodule.Quotient.mk u = ((B k : W) : H1P p σ.toFun) :=
    fun k => Submodule.Quotient.mk_surjective _ _
  choose u₀ hu₀ using hrep
  have hbd : ∀ k, ∃ C, ∀ g, ‖(u₀ k).1 g‖ ≤ C := fun k => by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (u₀ k).2.1.continuousOn
    exact ⟨C, fun g => hC g trivial⟩
  choose C₀ hC₀ using hbd
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt (∑ k, |C₀ k|) hp1
  have hpa : ((p : ℚ_[p]) ^ a) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  refine ⟨a, fun k => ((p : ℚ_[p]) ^ a) • u₀ k, fun k g i => ?_, fun k => ?_, ?_⟩
  · change ‖(p : ℚ_[p]) ^ a * (u₀ k).1 g i‖ ≤ 1
    rw [norm_mul, norm_p_pow]
    have h1 : ‖(u₀ k).1 g i‖ ≤ ∑ k, |C₀ k| :=
      (norm_le_pi_norm _ i).trans ((hC₀ k g).trans ((le_abs_self _).trans
        (Finset.single_le_sum (fun j _ => abs_nonneg (C₀ j)) (Finset.mem_univ k))))
    have h2 : ((p : ℝ)⁻¹) ^ a * (p : ℝ) ^ a = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (by positivity), one_pow]
    calc ((p : ℝ)⁻¹) ^ a * ‖(u₀ k).1 g i‖ ≤ ((p : ℝ)⁻¹) ^ a * (p : ℝ) ^ a :=
          mul_le_mul_of_nonneg_left (h1.trans ha.le) (by positivity)
      _ = 1 := h2
  · rw [Submodule.Quotient.mk_smul, hu₀]
  · rintro μ ⟨y, hy⟩
    have hcob : Submodule.Quotient.mk (∑ k, μ k • ((p : ℚ_[p]) ^ a) • u₀ k) =
        (0 : H1P p σ.toFun) := by
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨y, fun g => ?_⟩
      rw [← hy g]
      simp
    have hlin : ∑ k, (μ k * (p : ℚ_[p]) ^ a) • B k = 0 := by
      apply Subtype.val_injective
      rw [Submodule.coe_sum, Submodule.coe_zero, ← hcob]
      change _ = Submodule.mkQ _ _
      simp only [map_sum, map_smul, Submodule.mkQ_apply, hu₀, Submodule.coe_smul, mul_smul]
    have hz := Fintype.linearIndependent_iff.mp B.linearIndependent _ hlin
    funext k
    exact (mul_eq_zero.mp (hz k)).resolve_right hpa

theorem norm_sub_le_of_reductionP_eq {n : ℕ} {a b : ℚ_[p]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (h : reductionP p n a = reductionP p n b) : ‖a - b‖ ≤ ((p : ℝ)⁻¹) ^ n := by
  have hc := CongruentMod.of_reduce_eq (m := 1) (n := n) (x := fun _ => a) (y := fun _ => b)
    (fun _ => ha) (fun _ => hb) (funext fun _ => h)
  have := (hc.norm_le)
  calc ‖a - b‖ = ‖(fun _ : Fin 1 => a) - fun _ => b‖ := by
        have e : ((fun _ : Fin 1 => a) - fun _ => b) = fun _ => a - b := rfl
        rw [e, pi_norm_const]
    _ ≤ _ := this

variable (hσ : ContinuousIntegral σ) [NumberField F] {S : Finset (PrimeIdeal F)}
  {R : ∀ v : Place F, Submodule ℚ_[p] (H1P p (σ.restrictTo (decomposition L v)))}

theorem exists_card_stableImage_le [CompactSpace Gal(L/F)]
    (hinv : ∀ x, (∀ g, σ.toFun g x = x) → x = 0)
    (hun : ∀ q ∉ S, ∀ g ∈ (primeAbove L q).inertia Gal(L/F), σ.toFun g = 1)
    (hinvS : ∀ q ∈ S, ∀ x, (∀ g : decomposition L (.inl q), σ.toFun g x = x) → x = 0)
    (hfdS : ∀ q ∈ S, FiniteDimensional ℚ_[p] (R (.inl q)))
    (hinf : ∀ (v : InfinitePlace F) (z : cocyclesP p (σ.restrictTo (decomposition L (.inr v)))),
      (Submodule.Quotient.mk z : H1P p (σ.restrictTo (decomposition L (.inr v)))) = 0)
    (hfrob : ∀ q ∉ S, ∀ z : cocyclesP p (σ.restrictTo (decomposition L (.inl q))),
      (∀ g : decomposition L (.inl q), g.1 ∈ (primeAbove L q).inertia Gal(L/F) → z.1 g = 0) →
        (Submodule.Quotient.mk z : H1P p (σ.restrictTo (decomposition L (.inl q)))) = 0)
    [∀ v : Place F, CompactSpace (decomposition L v)]
    [FiniteDimensional ℚ_[p] (rationalSelmer σ R)]
    (hfin : ∀ n, (levelSelmer hσ S R n).Finite) :
    ∃ c : ℕ, ∀ N, Nat.card (stableImage hσ S R N) ≤
      p ^ (N * Module.finrank ℚ_[p] (rationalSelmer σ R) + c) := by
  classical
  set s := Module.finrank ℚ_[p] (rationalSelmer σ R) with hs
  let B := Module.finBasis ℚ_[p] (rationalSelmer σ R)
  obtain ⟨a, u, hu, hcl, hind⟩ := exists_integral_basis_global (σ := σ) (rationalSelmer σ R)
  have hubd : ∀ k g, ‖(u k).1 g‖ ≤ 1 := fun k g =>
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr (hu k g)
  obtain ⟨C, hC⟩ := exists_coefficient_bound σ.toFun hinv (fun k => (u k).1) 1 hubd hind
  obtain ⟨Cf, hCf0, hCf⟩ := exists_norm_le_of_fixed σ.toFun hinv
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt C hp1
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (Cf * (1 + s * (p : ℝ) ^ b)) hp1
  have hpa : ((p : ℚ_[p]) ^ a) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  refine ⟨b * s + e * m, fun N => ?_⟩
  have hdata : ∀ c ∈ stableImage hσ S R N, ∃ (U : cocyclesP p σ.toFun) (l : Fin s → ℚ_[p])
      (y : SpaceP p m), (∀ g, U.1 g ∈ integralCube p m) ∧
        (∀ hU : ∀ g, U.1 g ∈ integralCube p m, levelClass hσ N ⊤ (globalRestrict ⊤ U hU) = c) ∧
        ∀ g, U.1 g = ∑ k, l k • (u k).1 g + (σ.toFun g y - y) := by
    intro c hc
    obtain ⟨U, hU, hsel, hcU⟩ := exists_integral_of_mem_stableImage hσ hun hinvS hfdS hinf hfrob
      hfin hc
    let β := B.repr ⟨_, hsel⟩
    have hrepr : (Submodule.Quotient.mk U : H1P p σ.toFun) =
        Submodule.Quotient.mk (∑ k, (β k * ((p : ℚ_[p]) ^ a)⁻¹) • u k) := by
      have e1 : ((∑ k, β k • B k : rationalSelmer σ R) : H1P p σ.toFun) =
          Submodule.Quotient.mk U := congrArg Subtype.val (B.sum_repr _)
      refine e1.symm.trans ?_
      change _ = Submodule.mkQ _ _
      rw [Submodule.coe_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, Submodule.mkQ_apply, hcl, smul_smul, mul_assoc, inv_mul_cancel₀ hpa,
        mul_one, Submodule.coe_smul]
    have hcob : (Submodule.Quotient.mk (U - ∑ k, (β k * ((p : ℚ_[p]) ^ a)⁻¹) • u k) :
        H1P p σ.toFun) = 0 := by
      rw [Submodule.Quotient.mk_sub, hrepr, sub_self]
    rw [Submodule.Quotient.mk_eq_zero] at hcob
    obtain ⟨y, hy⟩ := hcob
    refine ⟨U, fun k => β k * ((p : ℚ_[p]) ^ a)⁻¹, y, hU, fun _ => hcU, fun g => ?_⟩
    have e2 := hy g
    change (U - ∑ k, (β k * ((p : ℚ_[p]) ^ a)⁻¹) • u k).1 g = σ.toFun g y - y at e2
    simp only [Submodule.coe_sub, Pi.sub_apply, Submodule.coe_sum, Finset.sum_apply,
      Submodule.coe_smul, Pi.smul_apply] at e2
    rw [← e2]
    abel
  choose! U l y hU hcU hUe using hdata
  have hU1 : ∀ c ∈ stableImage hσ S R N, ∀ g, ‖(U c).1 g‖ ≤ 1 := fun c hc g =>
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr (hU c hc g)
  have hl : ∀ c ∈ stableImage hσ S R N, ‖l c‖ ≤ (p : ℝ) ^ b := fun c hc =>
    (hC (l c) (U c).1 (-y c) (hU1 c hc) fun g => by rw [hUe c hc g, map_neg]; abel).trans hb.le
  have hy : ∀ c ∈ stableImage hσ S R N, ‖y c‖ ≤ (p : ℝ) ^ e := by
    intro c hc
    refine (hCf (y c) (1 + s * (p : ℝ) ^ b) (by positivity) fun g => ?_).trans ?_
    · have e1 : σ.toFun g (y c) - y c = (U c).1 g - ∑ k, l c k • (u k).1 g := by
        rw [hUe c hc g]
        abel
      rw [e1]
      refine (norm_sub_le _ _).trans (add_le_add (hU1 c hc g) ?_)
      calc ‖∑ k, l c k • (u k).1 g‖ ≤ ∑ k, ‖l c k • (u k).1 g‖ := norm_sum_le _ _
        _ ≤ ∑ _k : Fin s, (p : ℝ) ^ b := Finset.sum_le_sum fun k _ => by
            rw [norm_smul]
            calc ‖l c k‖ * ‖(u k).1 g‖ ≤ (p : ℝ) ^ b * 1 :=
                  mul_le_mul ((norm_le_pi_norm _ k).trans (hl c hc)) (hubd k g)
                    (norm_nonneg _) (by positivity)
              _ = (p : ℝ) ^ b := mul_one _
        _ = s * (p : ℝ) ^ b := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    · exact he.le
  have hpow : ∀ j : ℕ, ‖(p : ℚ_[p]) ^ j‖ * (p : ℝ) ^ j = 1 := fun j => by
    rw [norm_p_pow, ← mul_pow, inv_mul_cancel₀ (by positivity), one_pow]
  have hlint : ∀ c ∈ stableImage hσ S R N, ∀ k, ‖(p : ℚ_[p]) ^ b * l c k‖ ≤ 1 := by
    intro c hc k
    rw [norm_mul, ← hpow b]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ k).trans (hl c hc)) (norm_nonneg _)
  have hyint : ∀ c ∈ stableImage hσ S R N, (p : ℚ_[p]) ^ e • y c ∈ integralCube p m := by
    intro c hc i
    change ‖(p : ℚ_[p]) ^ e * y c i‖ ≤ 1
    rw [norm_mul, ← hpow e]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ i).trans (hy c hc)) (norm_nonneg _)
  let Φ : stableImage hσ S R N → (Fin s → ZMod (p ^ (N + b))) × (Fin m → ZMod (p ^ e)) :=
    fun c => (fun k => reductionP p (N + b) ((p : ℚ_[p]) ^ b * l c.1 k),
      reduce e ((p : ℚ_[p]) ^ e • y c.1))
  have hΦ : Function.Injective Φ := by
    rintro ⟨c, hc⟩ ⟨c', hc'⟩ h
    simp only [Φ, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hdl : ∀ k, ∃ μ : ℚ_[p], ‖μ‖ ≤ 1 ∧ l c' k - l c k = (p : ℚ_[p]) ^ N * μ := by
      intro k
      have hk := norm_sub_le_of_reductionP_eq (hlint c' hc' k) (hlint c hc k)
        (congrFun h1 k).symm
      have hpN : ((p : ℚ_[p]) ^ N) ≠ 0 :=
        pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
      refine ⟨((p : ℚ_[p]) ^ N)⁻¹ * (l c' k - l c k), ?_, by
        rw [← mul_assoc, mul_inv_cancel₀ hpN, one_mul]⟩
      rw [← mul_sub, norm_mul, pow_add] at hk
      rw [norm_mul, norm_inv]
      have hb' : ‖(p : ℚ_[p]) ^ b‖ = ((p : ℝ)⁻¹) ^ b := norm_p_pow p b
      rw [hb', mul_comm (((p : ℝ)⁻¹) ^ N)] at hk
      have hpos : (0 : ℝ) < ((p : ℝ)⁻¹) ^ b := by positivity
      have hk' : ‖l c' k - l c k‖ ≤ ((p : ℝ)⁻¹) ^ N := le_of_mul_le_mul_left hk hpos
      rw [norm_p_pow]
      calc (((p : ℝ)⁻¹) ^ N)⁻¹ * ‖l c' k - l c k‖ ≤ (((p : ℝ)⁻¹) ^ N)⁻¹ * ((p : ℝ)⁻¹) ^ N :=
            mul_le_mul_of_nonneg_left hk' (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    choose μ hμ hμe using hdl
    have hD : y c' - y c ∈ integralCube p m := by
      have hc2 := CongruentMod.of_reduce_eq (hyint c' hc') (hyint c hc) h2.symm
      obtain ⟨t, ht, et⟩ := hc2.div_pow (le_refl e)
      rw [Nat.sub_self, pow_zero, one_smul] at et
      rw [et]
      exact ht
    apply Subtype.ext
    change c = c'
    rw [← hcU c hc (hU c hc), ← hcU c' hc' (hU c' hc')]
    change QuotientAddGroup.mk _ = QuotientAddGroup.mk _
    rw [QuotientAddGroup.eq]
    refine ⟨reduce N (y c' - y c), fun g => ?_⟩
    rw [AddSubgroup.coe_add, AddSubgroup.coe_neg, Pi.add_apply, Pi.neg_apply]
    have hσD := σ.integral g _ hD
    have hcong : CongruentMod N ((U c').1 g - (U c).1 g)
        (σ.toFun g (y c' - y c) - (y c' - y c)) := by
      refine ⟨∑ k, μ k • (u k).1 g, fun i => ?_, ?_⟩
      · rw [Finset.sum_apply]
        exact norm_sum_le_one _ _ fun k _ => norm_mul_le_one p (hμ k) (hu k g i)
      · rw [hUe c' hc' g, hUe c hc g, map_sub]
        have e3 : ∑ k, l c' k • (u k).1 g - ∑ k, l c k • (u k).1 g =
            (p : ℚ_[p]) ^ N • ∑ k, μ k • (u k).1 g := by
          rw [← Finset.sum_sub_distrib, Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← sub_smul, hμe k, mul_smul]
        rw [← e3]
        abel
    have e4 := hcong.reduce_eq (sub_mem_integralCube hσD hD)
    have e5 : @Eq (Fin m → ZMod (p ^ N)) (-reduce N ((U c).1 g) + reduce N ((U c').1 g))
        (σ.levelMatrix N g *ᵥ reduce N (y c' - y c) - reduce N (y c' - y c)) := by
      rw [neg_add_eq_sub, ← reduce_sub (hU c' hc' g) (hU c hc g), e4, reduce_sub hσD hD,
        σ.reduce_apply g hD]
    exact e5
  have : Finite (stableImage hσ S R N) := ((hfin N).subset (stableImage_subset hσ N)).to_subtype
  have hcard := Nat.card_le_card_of_injective Φ hΦ
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_zmod,
    Nat.card_eq_fintype_card (α := Fin s), Nat.card_eq_fintype_card (α := Fin m),
    Fintype.card_fin, Fintype.card_fin,
    ← pow_mul, ← pow_mul, ← pow_add] at hcard
  refine hcard.trans (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (le_of_eq ?_))
  ring

end B0199.Cyclic
