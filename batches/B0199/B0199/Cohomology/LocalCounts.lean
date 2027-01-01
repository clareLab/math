module

public import B0199.Cohomology.SelmerUpperBound

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology Matrix IntegralRepresentation

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [Field L] [Algebra F L] {m : ℕ}
  {σ : IntegralRepresentation p Gal(L/F) m} (hσ : ContinuousIntegral σ)

theorem basis_independent (H : Subgroup Gal(L/F)) (W : Submodule ℚ_[p] (H1P p (σ.restrictTo H)))
    [FiniteDimensional ℚ_[p] W] (a : ℕ)
    (u : Fin (Module.finrank ℚ_[p] W) → cocyclesP p (σ.restrictTo H))
    (hcl : ∀ k, Submodule.Quotient.mk (u k) =
      ((p : ℚ_[p]) ^ a) • ((Module.finBasis ℚ_[p] W k : W) : H1P p (σ.restrictTo H))) :
    ∀ μ : Fin (Module.finrank ℚ_[p] W) → ℚ_[p],
      (∃ y, ∀ g, ∑ k, μ k • (u k).1 g = σ.restrictTo H g y - y) → μ = 0 := by
  let B := Module.finBasis ℚ_[p] W
  have hpa : ((p : ℚ_[p]) ^ a) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rintro μ ⟨y, hy⟩
  have hcob : Submodule.Quotient.mk (∑ k, μ k • u k) = (0 : H1P p (σ.restrictTo H)) := by
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨y, fun g => ?_⟩
    rw [← hy g]
    simp
  have hlin : ∑ k, (μ k * (p : ℚ_[p]) ^ a) • B k = 0 := by
    apply Subtype.val_injective
    rw [Submodule.coe_sum, Submodule.coe_zero, ← hcob]
    change _ = Submodule.mkQ _ _
    simp only [map_sum, map_smul, Submodule.mkQ_apply, hcl, Submodule.coe_smul, mul_smul]
    rfl
  have hz := Fintype.linearIndependent_iff.mp B.linearIndependent _ hlin
  funext k
  exact (mul_eq_zero.mp (hz k)).resolve_right hpa

set_option maxHeartbeats 800000 in
theorem exists_card_propagated_le (H : Subgroup Gal(L/F)) [CompactSpace H]
    (hinv : ∀ x, (∀ g : H, σ.toFun g x = x) → x = 0)
    (W : Submodule ℚ_[p] (H1P p (σ.restrictTo H))) [FiniteDimensional ℚ_[p] W] :
    ∃ c : ℕ, ∀ n, Finite (propagated hσ n H W) ∧
      Nat.card (propagated hσ n H W) ≤ p ^ (n * Module.finrank ℚ_[p] W + c) := by
  classical
  set s := Module.finrank ℚ_[p] W with hs
  let B := Module.finBasis ℚ_[p] W
  obtain ⟨a, u, hu, hcl⟩ := exists_integral_basis H W
  have hind := basis_independent H W a u hcl
  have hubd : ∀ k g, ‖(u k).1 g‖ ≤ 1 := fun k g =>
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr (hu k g)
  obtain ⟨C, hC⟩ := exists_coefficient_bound (σ.restrictTo H) hinv (fun k => (u k).1) 1 hubd hind
  obtain ⟨Cf, hCf0, hCf⟩ := exists_norm_le_of_fixed (σ.restrictTo H) hinv
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt C hp1
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (Cf * (1 + s * (p : ℝ) ^ b)) hp1
  have hpa : ((p : ℚ_[p]) ^ a) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  refine ⟨b * s + e * m, fun N => ?_⟩
  have hdata : ∀ c ∈ propagated hσ N H W, ∃ (z : σ.integralCocycles H) (l : Fin s → ℚ_[p])
      (y : SpaceP p m), levelClass hσ N H z = c ∧
        ∀ g, z.1.1 g = ∑ k, l k • (u k).1 g + (σ.toFun g y - y) := by
    intro c hc
    obtain ⟨z, hz, hzc⟩ := hc
    have hsel : Submodule.Quotient.mk z.1 ∈ W := hz
    let β := B.repr ⟨Submodule.Quotient.mk z.1, hsel⟩
    have hrepr : (Submodule.Quotient.mk z.1 : H1P p (σ.restrictTo H)) =
        Submodule.Quotient.mk (∑ k, (β k * ((p : ℚ_[p]) ^ a)⁻¹) • u k) := by
      have e1 : ((∑ k, β k • B k : W) : H1P p (σ.restrictTo H)) =
          Submodule.Quotient.mk z.1 := congrArg Subtype.val (B.sum_repr _)
      refine e1.symm.trans ?_
      change _ = Submodule.mkQ _ _
      rw [Submodule.coe_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, Submodule.mkQ_apply, hcl, smul_smul, mul_assoc, inv_mul_cancel₀ hpa,
        mul_one, Submodule.coe_smul]
    have hcob : (Submodule.Quotient.mk (z.1 - ∑ k, (β k * ((p : ℚ_[p]) ^ a)⁻¹) • u k) :
        H1P p (σ.restrictTo H)) = 0 := by
      rw [Submodule.Quotient.mk_sub, hrepr, sub_self]
    rw [Submodule.Quotient.mk_eq_zero] at hcob
    obtain ⟨y, hy⟩ := hcob
    refine ⟨z, fun k => β k * ((p : ℚ_[p]) ^ a)⁻¹, y, hzc, fun g => ?_⟩
    have e2 := hy g
    change (z.1 - ∑ k, (β k * ((p : ℚ_[p]) ^ a)⁻¹) • u k).1 g = σ.toFun g y - y at e2
    simp only [Submodule.coe_sub, Pi.sub_apply, Submodule.coe_sum, Finset.sum_apply,
      Submodule.coe_smul, Pi.smul_apply] at e2
    rw [← e2]
    abel
  choose! z l y hzc hze using hdata
  have hz1 : ∀ c ∈ propagated hσ N H W, ∀ g, ‖(z c).1.1 g‖ ≤ 1 := fun c _ g =>
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr ((z c).2 g)
  have hl : ∀ c ∈ propagated hσ N H W, ‖l c‖ ≤ (p : ℝ) ^ b := fun c hc =>
    (hC (l c) (z c).1.1 (-y c) (hz1 c hc) fun g => by
      rw [hze c hc g]
      change _ = _ + (σ.toFun g (-y c) - -y c)
      rw [map_neg]
      abel).trans hb.le
  have hy : ∀ c ∈ propagated hσ N H W, ‖y c‖ ≤ (p : ℝ) ^ e := by
    intro c hc
    refine (hCf (y c) (1 + s * (p : ℝ) ^ b) (by positivity) fun g => ?_).trans he.le
    have e1 : σ.restrictTo H g (y c) - y c = (z c).1.1 g - ∑ k, l c k • (u k).1 g := by
      rw [hze c hc g]
      change σ.toFun g (y c) - y c = _
      abel
    rw [e1]
    refine (norm_sub_le _ _).trans (add_le_add (hz1 c hc g) ?_)
    calc ‖∑ k, l c k • (u k).1 g‖ ≤ ∑ k, ‖l c k • (u k).1 g‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin s, (p : ℝ) ^ b := Finset.sum_le_sum fun k _ => by
          rw [norm_smul]
          calc ‖l c k‖ * ‖(u k).1 g‖ ≤ (p : ℝ) ^ b * 1 :=
                mul_le_mul ((norm_le_pi_norm _ k).trans (hl c hc)) (hubd k g)
                  (norm_nonneg _) (by positivity)
            _ = (p : ℝ) ^ b := mul_one _
      _ = s * (p : ℝ) ^ b := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpow : ∀ j : ℕ, ‖(p : ℚ_[p]) ^ j‖ * (p : ℝ) ^ j = 1 := fun j => by
    rw [norm_p_pow, ← mul_pow, inv_mul_cancel₀ (by positivity), one_pow]
  have hlint : ∀ c ∈ propagated hσ N H W, ∀ k, ‖(p : ℚ_[p]) ^ b * l c k‖ ≤ 1 := by
    intro c hc k
    rw [norm_mul, ← hpow b]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ k).trans (hl c hc)) (norm_nonneg _)
  have hyint : ∀ c ∈ propagated hσ N H W, (p : ℚ_[p]) ^ e • y c ∈ integralCube p m := by
    intro c hc i
    change ‖(p : ℚ_[p]) ^ e * y c i‖ ≤ 1
    rw [norm_mul, ← hpow e]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ i).trans (hy c hc)) (norm_nonneg _)
  let Φ : propagated hσ N H W → (Fin s → ZMod (p ^ (N + b))) × (Fin m → ZMod (p ^ e)) :=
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
    rw [← hzc c hc, ← hzc c' hc']
    change QuotientAddGroup.mk _ = QuotientAddGroup.mk _
    rw [QuotientAddGroup.eq]
    refine ⟨reduce N (y c' - y c), fun g => ?_⟩
    rw [AddSubgroup.coe_add, AddSubgroup.coe_neg, Pi.add_apply, Pi.neg_apply]
    have hσD := σ.integral g _ hD
    have hcong : CongruentMod N ((z c').1.1 g - (z c).1.1 g)
        (σ.toFun g (y c' - y c) - (y c' - y c)) := by
      refine ⟨∑ k, μ k • (u k).1 g, fun i => ?_, ?_⟩
      · rw [Finset.sum_apply]
        exact norm_sum_le_one _ _ fun k _ => norm_mul_le_one p (hμ k) (hu k g i)
      · rw [hze c' hc' g, hze c hc g, map_sub]
        have e3 : ∑ k, l c' k • (u k).1 g - ∑ k, l c k • (u k).1 g =
            (p : ℚ_[p]) ^ N • ∑ k, μ k • (u k).1 g := by
          rw [← Finset.sum_sub_distrib, Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← sub_smul, hμe k, mul_smul]
        rw [← e3]
        abel
    have e4 := hcong.reduce_eq (sub_mem_integralCube hσD hD)
    have e5 : @Eq (Fin m → ZMod (p ^ N)) (-reduce N ((z c).1.1 g) + reduce N ((z c').1.1 g))
        (σ.levelMatrix N g *ᵥ reduce N (y c' - y c) - reduce N (y c' - y c)) := by
      rw [neg_add_eq_sub, ← reduce_sub ((z c').2 g) ((z c).2 g), e4, reduce_sub hσD hD,
        σ.reduce_apply g hD]
    exact e5
  have hfinite : Finite (propagated hσ N H W) := Finite.of_injective Φ hΦ
  refine ⟨hfinite, ?_⟩
  have hcard := Nat.card_le_card_of_injective Φ hΦ
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_zmod,
    Nat.card_eq_fintype_card (α := Fin s), Nat.card_eq_fintype_card (α := Fin m),
    Fintype.card_fin, Fintype.card_fin, ← pow_mul, ← pow_mul, ← pow_add] at hcard
  refine hcard.trans (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (le_of_eq ?_))
  ring

set_option maxHeartbeats 800000 in
theorem exists_card_propagated_ge (H : Subgroup Gal(L/F)) [CompactSpace H]
    (hinv : ∀ x, (∀ g : H, σ.toFun g x = x) → x = 0)
    (W : Submodule ℚ_[p] (H1P p (σ.restrictTo H))) [FiniteDimensional ℚ_[p] W] :
    ∃ b : ℕ, ∀ n, b ≤ n →
      p ^ ((n - b) * Module.finrank ℚ_[p] W) ≤ Nat.card (propagated hσ n H W) := by
  classical
  set s := Module.finrank ℚ_[p] W with hs
  let B := Module.finBasis ℚ_[p] W
  obtain ⟨a, u, hu, hcl⟩ := exists_integral_basis H W
  have hind := basis_independent H W a u hcl
  have hubd : ∀ k g, ‖(u k).1 g‖ ≤ 1 := fun k g =>
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr (hu k g)
  obtain ⟨C, hC⟩ := exists_coefficient_bound (σ.restrictTo H) hinv (fun k => (u k).1) 1 hubd hind
  obtain ⟨c₀, hc₀⟩ := exists_card_propagated_le hσ H hinv W
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt C hp1
  refine ⟨b, fun n hbn => ?_⟩
  have := (hc₀ n).1
  have hcomb : ∀ c : Fin s → ℕ, ∀ g, (∑ k, (c k : ℚ_[p]) • u k).1 g ∈ integralCube p m := by
    intro c g i
    have : (∑ k, (c k : ℚ_[p]) • u k).1 g i = ∑ k, (c k : ℚ_[p]) * (u k).1 g i := by
      simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
        smul_eq_mul]
    rw [this]
    refine norm_sum_le_one _ _ fun k _ => norm_mul_le_one p ?_ (hu k g i)
    exact_mod_cast PadicInt.norm_le_one (c k : ℤ_[p])
  let zc : (Fin s → ℕ) → σ.integralCocycles H := fun c => ⟨∑ k, (c k : ℚ_[p]) • u k, hcomb c⟩
  have hzc : ∀ c, zc c ∈ withClassIn H W := by
    intro c
    change Submodule.mkQ _ (∑ k, (c k : ℚ_[p]) • u k) ∈ W
    rw [map_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    rw [Submodule.mkQ_apply, hcl]
    exact Submodule.smul_mem _ _ (B k).2
  let Ψ : (Fin s → ZMod (p ^ (n - b))) → propagated hσ n H W := fun c =>
    ⟨levelClass hσ n H (zc fun k => (c k).val), ⟨_, hzc _, rfl⟩⟩
  have hΨ : Function.Injective Ψ := by
    intro c c' hcc
    have h1 : levelClass hσ n H (zc fun k => (c k).val) =
        levelClass hσ n H (zc fun k => (c' k).val) := congrArg Subtype.val hcc
    simp only [levelClass, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply] at h1
    rw [QuotientAddGroup.eq] at h1
    obtain ⟨t₀, ht₀⟩ := h1
    set X : H → SpaceP p m := fun g => (zc fun k => (c k).val).1.1 g
    set X' : H → SpaceP p m := fun g => (zc fun k => (c' k).val).1.1 g
    set d : Fin s → ℤ := fun k => ((c' k).val : ℤ) - (c k).val
    have hD : ∀ g, X' g - X g = ∑ k, (d k : ℚ_[p]) • (u k).1 g := by
      intro g
      simp only [X, X', zc, d, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul,
        Pi.smul_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast
      rw [sub_smul]
    have hX : ∀ g, X g ∈ integralCube p m := fun g => hcomb _ g
    have hX' : ∀ g, X' g ∈ integralCube p m := fun g => hcomb _ g
    have ht := lift_mem t₀
    have hw : ∀ g : H, ∃ w ∈ integralCube p m,
        (X' g - X g) - (σ.toFun g (lift t₀) - lift t₀) = (p : ℚ_[p]) ^ n • w := by
      intro g
      have hσt := σ.integral g _ ht
      refine exists_eq_pow_smul_of_reduce (sub_mem_integralCube (sub_mem_integralCube (hX' g)
        (hX g)) (sub_mem_integralCube hσt ht)) ?_
      have e := ht₀ g
      change -reduce n (X g) + reduce n (X' g) =
        σ.levelMatrix n g *ᵥ (show Fin m → ZMod (p ^ n) from t₀) -
          (show Fin m → ZMod (p ^ n) from t₀) at e
      have hrl : reduce n (lift t₀) = (show Fin m → ZMod (p ^ n) from t₀) := reduce_lift _
      rw [reduce_sub (sub_mem_integralCube (hX' g) (hX g)) (sub_mem_integralCube hσt ht),
        reduce_sub (hX' g) (hX g), reduce_sub hσt ht, σ.reduce_apply _ ht, hrl, ← e]
      abel
    choose w hwc hweq using hw
    have hpn : ((p : ℚ_[p]) ^ n) ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    have hcd := hC (fun k => ((p : ℚ_[p]) ^ n)⁻¹ * d k) w (((p : ℚ_[p]) ^ n)⁻¹ • lift t₀)
      (fun g => (pi_norm_le_iff_of_nonneg zero_le_one).mpr (hwc g)) fun g => by
        have e := congrArg (fun y => ((p : ℚ_[p]) ^ n)⁻¹ • y) (hweq g)
        simp only [smul_smul, inv_mul_cancel₀ hpn, one_smul] at e
        change _ = _ + (σ.toFun g _ - _)
        rw [← e, hD g]
        simp only [smul_sub, Finset.smul_sum, smul_smul, map_smul]
        abel
    have hNZ : NeZero (p ^ (n - b)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    funext k
    have hk : ‖(d k : ℚ_[p])‖ ≤ (p : ℝ) ^ (-((n - b : ℕ) : ℤ)) := by
      have h1 : ‖((p : ℚ_[p]) ^ n)⁻¹ * d k‖ ≤ C :=
        (norm_le_pi_norm (fun k => ((p : ℚ_[p]) ^ n)⁻¹ * (d k : ℚ_[p])) k).trans hcd
      rw [norm_mul, norm_inv, norm_p_pow, inv_pow, inv_inv] at h1
      have h2 : ‖(d k : ℚ_[p])‖ ≤ (p : ℝ) ^ b / (p : ℝ) ^ n := by
        rw [le_div_iff₀ (by positivity)]
        calc ‖(d k : ℚ_[p])‖ * (p : ℝ) ^ n = (p : ℝ) ^ n * ‖(d k : ℚ_[p])‖ := mul_comm _ _
          _ ≤ C := h1
          _ ≤ (p : ℝ) ^ b := hb.le
      refine h2.trans (le_of_eq ?_)
      have hpn' : (p : ℝ) ^ n = (p : ℝ) ^ b * (p : ℝ) ^ (n - b) := by
        rw [← pow_add, Nat.add_sub_cancel' hbn]
      rw [_root_.zpow_neg, zpow_natCast, hpn']
      field_simp
    have hdvd := (Padic.norm_int_le_pow_iff_dvd (d k) (n - b)).mp hk
    have hlt : (d k).natAbs < ((p ^ (n - b) : ℕ) : ℤ).natAbs := by
      have h1 := ZMod.val_lt (c k)
      have h2 := ZMod.val_lt (c' k)
      simp only [d, Int.natAbs_natCast]
      omega
    have h0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (by exact_mod_cast hdvd) hlt
    have : (c k).val = (c' k).val := by
      simp only [d, sub_eq_zero] at h0
      exact_mod_cast h0.symm
    exact ZMod.val_injective _ this
  have hcard := Nat.card_le_card_of_injective Ψ hΨ
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin, ← pow_mul] at hcard
  exact hcard

end B0199.Cyclic
