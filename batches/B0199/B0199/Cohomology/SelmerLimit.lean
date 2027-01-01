module

public import B0199.Cohomology.LimitCocycle

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology Matrix IntegralRepresentation

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [Field L] [Algebra F L] {m : ℕ}
  {σ : IntegralRepresentation p Gal(L/F) m} (hσ : ContinuousIntegral σ)

theorem exists_integral_basis (H : Subgroup Gal(L/F)) [CompactSpace H]
    (W : Submodule ℚ_[p] (H1P p (σ.restrictTo H))) [FiniteDimensional ℚ_[p] W] :
    ∃ (a : ℕ) (u : Fin (Module.finrank ℚ_[p] W) → cocyclesP p (σ.restrictTo H)),
      (∀ k h, (u k).1 h ∈ integralCube p m) ∧
      ∀ k, Submodule.Quotient.mk (u k) =
        ((p : ℚ_[p]) ^ a) • ((Module.finBasis ℚ_[p] W k : W) : H1P p (σ.restrictTo H)) := by
  let B := Module.finBasis ℚ_[p] W
  have hrep : ∀ k, ∃ u : cocyclesP p (σ.restrictTo H),
      Submodule.Quotient.mk u = ((B k : W) : H1P p (σ.restrictTo H)) :=
    fun k => Submodule.Quotient.mk_surjective _ _
  choose u₀ hu₀ using hrep
  have hbd : ∀ k, ∃ C, ∀ g, ‖(u₀ k).1 g‖ ≤ C := fun k => by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (u₀ k).2.1.continuousOn
    exact ⟨C, fun g => hC g trivial⟩
  choose C₀ hC₀ using hbd
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt (∑ k, |C₀ k|) hp1
  refine ⟨a, fun k => ((p : ℚ_[p]) ^ a) • u₀ k, fun k g i => ?_, fun k => ?_⟩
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

set_option maxHeartbeats 800000 in
theorem mem_of_forall_propagated (H : Subgroup Gal(L/F)) [CompactSpace H]
    (hinv : ∀ x, (∀ g : H, σ.toFun g x = x) → x = 0)
    (W : Submodule ℚ_[p] (H1P p (σ.restrictTo H))) [FiniteDimensional ℚ_[p] W]
    (z : σ.integralCocycles H) (hz : ∀ n, levelClass hσ n H z ∈ propagated hσ n H W) :
    Submodule.Quotient.mk z.1 ∈ W := by
  classical
  by_contra hzW
  set r := Module.finrank ℚ_[p] W with hr
  obtain ⟨a, u, hu, hcl⟩ := exists_integral_basis H W
  let B := Module.finBasis ℚ_[p] W
  have hpa : ((p : ℚ_[p]) ^ a) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  let v : Fin (r + 1) → H → SpaceP p m := Fin.cons (fun h => z.1.1 h) fun k h => (u k).1 h
  have hv : ∀ i g, ‖v i g‖ ≤ 1 := by
    intro i g
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_
    refine Fin.cases ?_ (fun k => ?_) i
    · exact z.2 g
    · exact hu k g
  have hind : ∀ μ : Fin (r + 1) → ℚ_[p], (∃ y, ∀ g, ∑ i, μ i • v i g = σ.restrictTo H g y - y) →
      μ = 0 := by
    rintro μ ⟨y, hy⟩
    have hcob : μ 0 • (Submodule.Quotient.mk z.1 : H1P p (σ.restrictTo H)) +
        ∑ k, (μ k.succ * (p : ℚ_[p]) ^ a) • ((B k : W) : H1P p (σ.restrictTo H)) = 0 := by
      have e : Submodule.Quotient.mk (μ 0 • z.1 + ∑ k, μ k.succ • u k) =
          (0 : H1P p (σ.restrictTo H)) := by
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨y, fun g => ?_⟩
        rw [← hy g, Fin.sum_univ_succ]
        simp [v]
        rfl
      rw [← e, Submodule.Quotient.mk_add]
      change _ = _ + Submodule.mkQ _ _
      simp only [map_sum, map_smul, Submodule.mkQ_apply, hcl, mul_smul]
      rfl
    have hμ0 : μ 0 = 0 := by
      by_contra h0
      apply hzW
      have : (Submodule.Quotient.mk z.1 : H1P p (σ.restrictTo H)) = -(μ 0)⁻¹ •
          ∑ k, (μ k.succ * (p : ℚ_[p]) ^ a) • ((B k : W) : H1P p (σ.restrictTo H)) := by
        rw [add_eq_zero_iff_eq_neg] at hcob
        have h2 := congrArg (fun x => (μ 0)⁻¹ • x) hcob
        simp only [smul_smul, inv_mul_cancel₀ h0, one_smul] at h2
        rw [h2, smul_neg, neg_smul]
      rw [this]
      exact W.smul_mem _ (W.sum_mem fun k _ => W.smul_mem _ (B k).2)
    rw [hμ0, zero_smul, zero_add] at hcob
    have hlin : ∑ k, (μ k.succ * (p : ℚ_[p]) ^ a) • B k = 0 := by
      apply Subtype.val_injective
      rw [Submodule.coe_sum, Submodule.coe_zero, ← hcob]
      rfl
    have hz := Fintype.linearIndependent_iff.mp B.linearIndependent _ hlin
    funext i
    refine Fin.cases hμ0 (fun k => ?_) i
    exact (mul_eq_zero.mp (hz k)).resolve_right hpa
  obtain ⟨C, hC⟩ := exists_coefficient_bound (σ.restrictTo H) hinv v 1 hv hind
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hp1
  obtain ⟨y, hy, hyz⟩ := hz n
  change QuotientAddGroup.mk _ = QuotientAddGroup.mk _ at hyz
  rw [QuotientAddGroup.eq] at hyz
  obtain ⟨t₀, ht₀⟩ := hyz
  have hyW : Submodule.Quotient.mk y.1 ∈ W := hy
  obtain ⟨β, hβ⟩ : ∃ β : Fin r → ℚ_[p], Submodule.Quotient.mk y.1 =
      ∑ k, (β k * (p : ℚ_[p]) ^ a) • (B k : H1P p (σ.restrictTo H)) := by
    refine ⟨fun k => B.repr ⟨Submodule.Quotient.mk y.1, hyW⟩ k * ((p : ℚ_[p]) ^ a)⁻¹, ?_⟩
    have e : ((∑ k, B.repr ⟨Submodule.Quotient.mk y.1, hyW⟩ k • B k : W) :
        H1P p (σ.restrictTo H)) = Submodule.Quotient.mk y.1 :=
      congrArg Subtype.val (B.sum_repr _)
    refine e.symm.trans ?_
    rw [Submodule.coe_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Submodule.coe_smul, mul_assoc, inv_mul_cancel₀ hpa, mul_one]
  have hβ' : Submodule.Quotient.mk (y.1 - ∑ k, β k • u k) = (0 : H1P p (σ.restrictTo H)) := by
    rw [Submodule.Quotient.mk_sub, hβ]
    change _ - Submodule.mkQ _ _ = _
    simp only [map_sum, map_smul, Submodule.mkQ_apply, hcl, mul_smul]
    exact sub_self _
  rw [Submodule.Quotient.mk_eq_zero] at hβ'
  obtain ⟨y', hy'⟩ := hβ'
  set t := lift t₀
  have hw : ∀ g : H, ∃ w ∈ integralCube p m,
      z.1.1 g - y.1.1 g - (σ.toFun g t - t) = (p : ℚ_[p]) ^ n • w := by
    intro g
    have hσt := σ.integral g _ (lift_mem t₀)
    refine exists_eq_pow_smul_of_reduce (sub_mem_integralCube (sub_mem_integralCube (z.2 g)
      (y.2 g)) (sub_mem_integralCube hσt (lift_mem t₀))) ?_
    have e := ht₀ g
    rw [AddSubgroup.coe_add, AddSubgroup.coe_neg, Pi.add_apply, Pi.neg_apply] at e
    have e' : -reduce n (y.1.1 g) + reduce n (z.1.1 g) =
        σ.levelMatrix n g *ᵥ reduce n t - reduce n t := by
      rw [reduce_lift_level hσ t₀]
      exact e
    rw [reduce_sub (sub_mem_integralCube (z.2 g) (y.2 g)) (sub_mem_integralCube hσt
      (lift_mem t₀)), reduce_sub (z.2 g) (y.2 g), reduce_sub hσt (lift_mem t₀),
      σ.reduce_apply g (lift_mem t₀), ← e']
    abel
  choose w hwc hweq using hw
  have hpn : ((p : ℚ_[p]) ^ n) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  let c : Fin (r + 1) → ℚ_[p] := Fin.cons ((p : ℚ_[p]) ^ n)⁻¹ fun k => -((p : ℚ_[p]) ^ n)⁻¹ * β k
  have hcb := hC c w (((p : ℚ_[p]) ^ n)⁻¹ • (t + y'))
    (fun g => (pi_norm_le_iff_of_nonneg zero_le_one).mpr (hwc g)) fun g => by
      rw [Fin.sum_univ_succ]
      simp only [c, v, Fin.cons_zero, Fin.cons_succ]
      have e1 := hweq g
      have e2 := hy' g
      change (y.1 - ∑ k, β k • u k).1 g = σ.toFun g y' - y' at e2
      simp only [Submodule.coe_sub, Pi.sub_apply, Submodule.coe_sum,
        Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply] at e2
      have e3 : z.1.1 g - ∑ k, β k • (u k).1 g = (p : ℚ_[p]) ^ n • w g +
          (σ.toFun g (t + y') - (t + y')) := by
        rw [← e1, map_add]
        rw [sub_eq_iff_eq_add] at e2
        rw [e2]
        abel
      change ((p : ℚ_[p]) ^ n)⁻¹ • z.1.1 g + ∑ k, (-((p : ℚ_[p]) ^ n)⁻¹ * β k) • (u k).1 g =
        w g + (σ.toFun g (((p : ℚ_[p]) ^ n)⁻¹ • (t + y')) - ((p : ℚ_[p]) ^ n)⁻¹ • (t + y'))
      have e5 : ((p : ℚ_[p]) ^ n)⁻¹ • z.1.1 g + ∑ k, (-((p : ℚ_[p]) ^ n)⁻¹ * β k) • (u k).1 g =
          ((p : ℚ_[p]) ^ n)⁻¹ • (z.1.1 g - ∑ k, β k • (u k).1 g) := by
        rw [smul_sub, Finset.smul_sum]
        simp only [neg_mul, neg_smul, Finset.sum_neg_distrib, mul_smul]
        abel
      rw [e5, e3, smul_add, smul_smul, inv_mul_cancel₀ hpn, one_smul, map_smul, smul_sub]
  have h0 : ‖c 0‖ ≤ C := (norm_le_pi_norm c 0).trans hcb
  simp only [c, Fin.cons_zero, norm_inv, norm_p_pow, inv_pow, inv_inv] at h0
  exact absurd (hn.trans_le h0) (lt_irrefl _)

end B0199.Cyclic
