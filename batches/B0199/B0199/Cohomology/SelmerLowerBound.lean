module

public import B0199.Cohomology.Propagation
public import B0199.Cohomology.Approximation

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology Matrix IntegralRepresentation

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [Field L] [Algebra F L] {m : ℕ}
  {σ : IntegralRepresentation p Gal(L/F) m} (hσ : ContinuousIntegral σ)

def globalRestrict (H : Subgroup Gal(L/F)) (U : cocyclesP p σ.toFun)
    (hU : ∀ g, U.1 g ∈ integralCube p m) : σ.integralCocycles H :=
  ⟨restrictionP p H σ.toFun (σ.restrictTo H) (fun _ => rfl) U, fun h => hU h⟩

theorem restrict_reduce (n : ℕ) (H : Subgroup Gal(L/F)) (U : cocyclesP p σ.toFun)
    (hU : ∀ g, U.1 g ∈ integralCube p m) :
    (levelModule σ hσ n).restrictCocycle le_top (reduceHom hσ n ⊤ (globalRestrict ⊤ U hU)) =
      reduceHom hσ n H (globalRestrict H U hU) := rfl

theorem sub_mem_integralCube {x y : SpaceP p m} (hx : x ∈ integralCube p m)
    (hy : y ∈ integralCube p m) : x - y ∈ integralCube p m := fun i => by
  change ‖x i - y i‖ ≤ 1
  rw [sub_eq_add_neg]
  exact norm_add_le_one p (hx i) (by rw [norm_neg]; exact hy i)

theorem norm_sum_le_one {ι : Type} (s : Finset ι) (c : ι → ℚ_[p]) (hc : ∀ i ∈ s, ‖c i‖ ≤ 1) :
    ‖∑ i ∈ s, c i‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact norm_add_le_one p (hc a (Finset.mem_insert_self a s))
      (ih fun i hi => hc i (Finset.mem_insert_of_mem hi))

variable [NumberField F]

theorem globalRestrict_mem_withClassIn {R : ∀ v : Place F,
    Submodule ℚ_[p] (H1P p (σ.restrictTo (decomposition L v)))} (U : cocyclesP p σ.toFun)
    (hU : ∀ g, U.1 g ∈ integralCube p m)
    (hsel : Submodule.Quotient.mk U ∈ rationalSelmer σ R) (v : Place F) :
    globalRestrict (decomposition L v) U hU ∈ withClassIn (decomposition L v) (R v) := by
  have h := (Submodule.mem_iInf _).mp hsel v
  exact h

theorem reduce_mem_levelSelmer {S : Finset (PrimeIdeal F)} {R : ∀ v : Place F,
    Submodule ℚ_[p] (H1P p (σ.restrictTo (decomposition L v)))}
    (hun : ∀ q ∉ S, ∀ g ∈ (primeAbove L q).inertia Gal(L/F), σ.toFun g = 1)
    (hR : ∀ q ∉ S, R (.inl q) = ⊥) (n : ℕ) (U : cocyclesP p σ.toFun)
    (hU : ∀ g, U.1 g ∈ integralCube p m)
    (hsel : Submodule.Quotient.mk U ∈ rationalSelmer σ R) :
    levelClass hσ n ⊤ (globalRestrict ⊤ U hU) ∈ levelSelmer hσ S R n := by
  classical
  refine (levelModule σ hσ n).mem_finiteSelmer_of_rep _ _ fun v => ?_
  rw [restrict_reduce]
  have hmem := globalRestrict_mem_withClassIn U hU hsel v
  rcases v with q | v
  · by_cases hq : q ∈ S
    · have e : levelConditions hσ S R n (.inl q) = propagated hσ n _ (R (.inl q)) := by
        simp only [levelConditions, hq, ↓reduceIte]
      rw [e]
      exact ⟨_, hmem, rfl⟩
    · have e : levelConditions hσ S R n (.inl q) = (levelModule σ hσ n).unramifiedSubgroup q := by
        simp only [levelConditions, hq, ↓reduceIte]
      rw [e]
      have hzero : ∀ g : decomposition L (.inl q), g.1 ∈ (primeAbove L q).inertia Gal(L/F) →
          U.1 g = 0 := by
        have h0 : Submodule.Quotient.mk (globalRestrict (decomposition L (.inl q)) U hU).1 ∈
            R (.inl q) := hmem
        rw [hR q hq, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero] at h0
        obtain ⟨x, hx⟩ := h0
        intro g hg
        have := hx g
        change U.1 g = σ.toFun g x - x at this
        rw [this, hun q hq g.1 hg, one_apply_eq_self, sub_self]
      intro w hw
      rw [QuotientAddGroup.eq] at hw
      obtain ⟨a, ha⟩ := hw
      refine ⟨-a, fun g hg => ?_⟩
      have hr0 : (reduceHom hσ n _ (globalRestrict (decomposition L (.inl q)) U hU)).1 g = 0 := by
        rw [reduceHom_apply]
        change reduce n (U.1 g) = 0
        rw [hzero g hg]
        exact reduce_zero n
      have e := ha g
      rw [AddSubgroup.coe_add, AddSubgroup.coe_neg, Pi.add_apply, Pi.neg_apply, hr0,
        add_zero, neg_eq_iff_eq_neg] at e
      rw [e, smul_neg]
      abel
  · exact ⟨_, hmem, rfl⟩

variable [CompactSpace Gal(L/F)]

theorem exists_card_levelSelmer_ge_of_le {S : Finset (PrimeIdeal F)} {R : ∀ v : Place F,
    Submodule ℚ_[p] (H1P p (σ.restrictTo (decomposition L v)))}
    (hun : ∀ q ∉ S, ∀ g ∈ (primeAbove L q).inertia Gal(L/F), σ.toFun g = 1)
    (hR : ∀ q ∉ S, R (.inl q) = ⊥) (hinv : ∀ x, (∀ g, σ.toFun g x = x) → x = 0)
    (W : Submodule ℚ_[p] (H1P p σ.toFun)) (hW : W ≤ rationalSelmer σ R)
    [FiniteDimensional ℚ_[p] W]
    (hfin : ∀ n, (levelSelmer hσ S R n).Finite) :
    ∃ b : ℕ, ∀ n, b ≤ n →
      p ^ ((n - b) * Module.finrank ℚ_[p] W) ≤ Nat.card (levelSelmer hσ S R n) := by
  classical
  set s := Module.finrank ℚ_[p] W
  let B := Module.finBasis ℚ_[p] W
  have hrep : ∀ k, ∃ u : cocyclesP p σ.toFun, Submodule.Quotient.mk u = (B k : H1P p σ.toFun) :=
    fun k => Submodule.Quotient.mk_surjective _ _
  choose u₀ hu₀ using hrep
  have hbd : ∀ k, ∃ C, ∀ g, ‖(u₀ k).1 g‖ ≤ C := fun k => by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (u₀ k).2.1.continuousOn
    exact ⟨C, fun g => hC g trivial⟩
  choose C₀ hC₀ using hbd
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt (∑ k, |C₀ k|) hp1
  have hpa : ((p : ℚ_[p]) ^ a) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  let u : Fin s → cocyclesP p σ.toFun := fun k => ((p : ℚ_[p]) ^ a) • u₀ k
  have hu : ∀ k g, (u k).1 g ∈ integralCube p m := by
    intro k g i
    change ‖(p : ℚ_[p]) ^ a * (u₀ k).1 g i‖ ≤ 1
    rw [norm_mul, norm_p_pow]
    have h1 : ‖(u₀ k).1 g i‖ ≤ ∑ k, |C₀ k| :=
      (norm_le_pi_norm _ i).trans ((hC₀ k g).trans ((le_abs_self _).trans
        (Finset.single_le_sum (fun j _ => abs_nonneg (C₀ j)) (Finset.mem_univ k))))
    have h2 : ((p : ℝ)⁻¹) ^ a * (p : ℝ) ^ a = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (by positivity), one_pow]
    calc ((p : ℝ)⁻¹) ^ a * ‖(u₀ k).1 g i‖ ≤ ((p : ℝ)⁻¹) ^ a * (p : ℝ) ^ a :=
          mul_le_mul_of_nonneg_left (h1.trans ha.le) (by positivity)
      _ = 1 := h2
  have hubd : ∀ k g, ‖(u k).1 g‖ ≤ 1 := fun k g =>
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr (hu k g)
  have hind : ∀ μ : Fin s → ℚ_[p], (∃ y, ∀ g, ∑ k, μ k • (u k).1 g = σ.toFun g y - y) →
      μ = 0 := by
    rintro μ ⟨y, hy⟩
    have hcob : Submodule.Quotient.mk (∑ k, μ k • u k) = (0 : H1P p σ.toFun) := by
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨y, fun g => ?_⟩
      rw [← hy g]
      simp
    have hlin : ∑ k, (μ k * (p : ℚ_[p]) ^ a) • B k = 0 := by
      apply Subtype.val_injective
      rw [Submodule.coe_sum, Submodule.coe_zero, ← hcob]
      change _ = Submodule.mkQ _ (∑ k, μ k • u k)
      simp only [map_sum, map_smul, u, Submodule.mkQ_apply, hu₀, Submodule.coe_smul, mul_smul]
    have hz := Fintype.linearIndependent_iff.mp B.linearIndependent _ hlin
    funext k
    exact (mul_eq_zero.mp (hz k)).resolve_right hpa
  obtain ⟨C, hC⟩ := exists_coefficient_bound σ.toFun hinv (fun k => (u k).1) 1 hubd hind
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt C hp1
  refine ⟨b, fun n hbn => ?_⟩
  have := (hfin n).to_subtype
  have hcomb : ∀ c : Fin s → ℕ, ∀ g, (∑ k, (c k : ℚ_[p]) • u k).1 g ∈ integralCube p m := by
    intro c g i
    have : (∑ k, (c k : ℚ_[p]) • u k).1 g i = ∑ k, (c k : ℚ_[p]) * (u k).1 g i := by
      simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
        smul_eq_mul]
    rw [this]
    refine norm_sum_le_one _ _ fun k _ => norm_mul_le_one p ?_ (hu k g i)
    exact_mod_cast PadicInt.norm_le_one (c k : ℤ_[p])
  have hselc : ∀ c : Fin s → ℕ,
      Submodule.Quotient.mk (∑ k, (c k : ℚ_[p]) • u k) ∈ rationalSelmer σ R := by
    intro c
    change Submodule.mkQ _ _ ∈ _
    rw [map_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    change Submodule.Quotient.mk (((p : ℚ_[p]) ^ a) • u₀ k) ∈ _
    rw [Submodule.Quotient.mk_smul, hu₀]
    exact Submodule.smul_mem _ _ (hW (B k).2)
  let Ψ : (Fin s → ZMod (p ^ (n - b))) → levelSelmer hσ S R n := fun c =>
    ⟨levelClass hσ n ⊤ (globalRestrict ⊤ (∑ k, ((c k).val : ℚ_[p]) • u k) (hcomb _)),
      reduce_mem_levelSelmer hσ hun hR n _ _ (hselc _)⟩
  have hΨ : Function.Injective Ψ := by
    intro c c' hcc
    have h1 : levelClass hσ n ⊤ (globalRestrict ⊤ (∑ k, ((c k).val : ℚ_[p]) • u k) (hcomb _)) =
        levelClass hσ n ⊤ (globalRestrict ⊤ (∑ k, ((c' k).val : ℚ_[p]) • u k) (hcomb _)) :=
      congrArg Subtype.val hcc
    simp only [levelClass, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply] at h1
    rw [QuotientAddGroup.eq] at h1
    obtain ⟨t₀, ht₀⟩ := h1
    set X : Gal(L/F) → SpaceP p m := fun g => (∑ k, ((c k).val : ℚ_[p]) • u k).1 g
    set X' : Gal(L/F) → SpaceP p m := fun g => (∑ k, ((c' k).val : ℚ_[p]) • u k).1 g
    set d : Fin s → ℤ := fun k => ((c' k).val : ℤ) - (c k).val
    have hD : ∀ g, X' g - X g = ∑ k, (d k : ℚ_[p]) • (u k).1 g := by
      intro g
      simp only [X, X', d, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul,
        Pi.smul_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast
      rw [sub_smul]
    have hX : ∀ g, X g ∈ integralCube p m := fun g => hcomb _ g
    have hX' : ∀ g, X' g ∈ integralCube p m := fun g => hcomb _ g
    have ht := lift_mem t₀
    have hw : ∀ g : Gal(L/F), ∃ w ∈ integralCube p m,
        (X' g - X g) - (σ.toFun g (lift t₀) - lift t₀) = (p : ℚ_[p]) ^ n • w := by
      intro g
      have hσt := σ.integral g _ ht
      refine exists_eq_pow_smul_of_reduce (sub_mem_integralCube (sub_mem_integralCube (hX' g)
        (hX g)) (sub_mem_integralCube hσt ht)) ?_
      have e := ht₀ ⟨g, trivial⟩
      change -reduce n (X g) + reduce n (X' g) =
        σ.levelMatrix n g *ᵥ (show Fin m → ZMod (p ^ n) from t₀) -
          (show Fin m → ZMod (p ^ n) from t₀) at e
      have hrl : reduce n (lift t₀) = (show Fin m → ZMod (p ^ n) from t₀) := reduce_lift _
      rw [reduce_sub (sub_mem_integralCube (hX' g) (hX g)) (sub_mem_integralCube hσt ht),
        reduce_sub (hX' g) (hX g), reduce_sub hσt ht, σ.reduce_apply g ht, hrl, ← e]
      abel
    choose w hwc hweq using hw
    have hpn : ((p : ℚ_[p]) ^ n) ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    have hcd := hC (fun k => ((p : ℚ_[p]) ^ n)⁻¹ * d k) w (((p : ℚ_[p]) ^ n)⁻¹ • lift t₀)
      (fun g => (pi_norm_le_iff_of_nonneg zero_le_one).mpr (hwc g)) fun g => by
        have e := congrArg (fun y => ((p : ℚ_[p]) ^ n)⁻¹ • y) (hweq g)
        simp only [smul_smul, inv_mul_cancel₀ hpn, one_smul] at e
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

theorem exists_card_levelSelmer_ge {S : Finset (PrimeIdeal F)} {R : ∀ v : Place F,
    Submodule ℚ_[p] (H1P p (σ.restrictTo (decomposition L v)))}
    (hun : ∀ q ∉ S, ∀ g ∈ (primeAbove L q).inertia Gal(L/F), σ.toFun g = 1)
    (hR : ∀ q ∉ S, R (.inl q) = ⊥) (hinv : ∀ x, (∀ g, σ.toFun g x = x) → x = 0)
    [FiniteDimensional ℚ_[p] (rationalSelmer σ R)]
    (hfin : ∀ n, (levelSelmer hσ S R n).Finite) :
    ∃ b : ℕ, ∀ n, b ≤ n →
      p ^ ((n - b) * Module.finrank ℚ_[p] (rationalSelmer σ R)) ≤
        Nat.card (levelSelmer hσ S R n) :=
  exists_card_levelSelmer_ge_of_le hσ hun hR hinv _ le_rfl hfin

end B0199.Cyclic
