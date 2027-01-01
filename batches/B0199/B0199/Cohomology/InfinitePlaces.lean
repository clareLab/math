module

public import B0199.Cohomology.Invariants

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology Matrix IntegralRepresentation

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [Field L] [Algebra F L] {m : ℕ}
  {σ : IntegralRepresentation p Gal(L/F) m} (hσ : ContinuousIntegral σ)

theorem norm_two_inv (hp : p ≠ 2) : ‖(2 : ℚ_[p])⁻¹‖ = 1 := by
  rw [norm_inv]
  have h : ‖((2 : ℕ) : ℚ_[p])‖ = 1 := by
    rw [Padic.norm_natCast_eq_one_iff]
    exact (Nat.coprime_primes (Fact.out : p.Prime) Nat.prime_two).mpr hp
  rw [show (2 : ℚ_[p]) = ((2 : ℕ) : ℚ_[p]) by norm_num, h, inv_one]

theorem rational_coboundary_of_two {H : Subgroup Gal(L/F)} {c : Gal(L/F)}
    (hcH : c ∈ H) (hcc : c * c = 1) (hHc : ∀ g ∈ H, g = 1 ∨ g = c)
    (z : cocyclesP p (σ.restrictTo H)) :
    (Submodule.Quotient.mk z : H1P p (σ.restrictTo H)) = 0 := by
  rw [Submodule.Quotient.mk_eq_zero]
  have h1 : z.1 1 = 0 := cocyclesP_one p (by change σ.toFun 1 = 1; exact σ.map_one) z
  have hcc' : (⟨c, hcH⟩ : H) * ⟨c, hcH⟩ = 1 := Subtype.ext hcc
  have h2 : σ.toFun c (z.1 ⟨c, hcH⟩) = -z.1 ⟨c, hcH⟩ := by
    have e := z.2.2 ⟨c, hcH⟩ ⟨c, hcH⟩
    rw [hcc', h1] at e
    exact (neg_eq_of_add_eq_zero_right e.symm).symm
  have h2ne : (2 : ℚ_[p]) ≠ 0 := two_ne_zero
  refine ⟨-((2 : ℚ_[p])⁻¹ • z.1 ⟨c, hcH⟩), fun g => ?_⟩
  rcases hHc g.1 g.2 with hg | hg
  · have : g = 1 := Subtype.ext hg
    rw [this]
    change z.1 1 = σ.toFun 1 _ - _
    rw [h1, σ.map_one, one_apply_eq_self, sub_self]
  · have : g = ⟨c, hcH⟩ := Subtype.ext hg
    rw [this]
    change z.1 ⟨c, hcH⟩ = σ.toFun c _ - _
    rw [map_neg, map_smul, h2, smul_neg, neg_neg, sub_neg_eq_add, ← add_smul]
    rw [show (2 : ℚ_[p])⁻¹ + 2⁻¹ = 1 by field_simp; norm_num, one_smul]

theorem exists_card_invariants_two (hp : p ≠ 2) {H : Subgroup Gal(L/F)} {c : Gal(L/F)}
    (hcH : c ∈ H) (hcc : c * c = 1) (hHc : ∀ g ∈ H, g = 1 ∨ g = c) :
    ∃ b : ℕ, ∀ n, b ≤ n →
      p ^ ((n - b) * Module.finrank ℚ_[p] (LinearMap.ker (σ.toFun c - LinearMap.id))) ≤
        Nat.card ((levelModule σ hσ n).invariants H) ∧
      Nat.card ((levelModule σ hσ n).invariants H) ≤
        p ^ ((n + b) * Module.finrank ℚ_[p] (LinearMap.ker (σ.toFun c - LinearMap.id))) := by
  classical
  set K := LinearMap.ker (σ.toFun c - LinearMap.id)
  set r := Module.finrank ℚ_[p] K
  let B := Module.finBasis ℚ_[p] K
  have hK : ∀ y, y ∈ K ↔ σ.toFun c y = y := fun y => by
    simp [K, sub_eq_zero]
  have hcc2 : ∀ y, σ.toFun c (σ.toFun c y) = y := fun y => by
    rw [← mul_apply_eq_comp, ← σ.map_mul, hcc, σ.map_one, one_apply_eq_self]
  obtain ⟨e, he⟩ := exists_pow_norm_mul_le p (Finset.univ : Finset (Fin r × Fin m))
    fun ki => (B ki.1 : SpaceP p m) ki.2
  let w : Fin r → SpaceP p m := fun k => ((p : ℚ_[p]) ^ e) • (B k : SpaceP p m)
  have hw : ∀ k, w k ∈ integralCube p m := fun k i => he (k, i) (Finset.mem_univ _)
  have hwK : ∀ k, w k ∈ K := fun k => K.smul_mem _ (B k).2
  have hpe : ((p : ℚ_[p]) ^ e) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  let Λ : (Fin r → ℚ_[p]) →ₗ[ℚ_[p]] SpaceP p m := Fintype.linearCombination ℚ_[p] w
  have hΛ : ∀ l, Λ l = ∑ k, l k • w k := fun l => by
    simp [Λ, Fintype.linearCombination_apply]
  have hΛinj : Function.Injective Λ := by
    refine (injective_iff_map_eq_zero Λ).mpr fun l hl => ?_
    rw [hΛ] at hl
    have hl' : ∑ k, (l k * (p : ℚ_[p]) ^ e) • B k = 0 := by
      apply Subtype.val_injective
      rw [Submodule.coe_sum, Submodule.coe_zero, ← hl]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Submodule.coe_smul, mul_smul]
    have hz := Fintype.linearIndependent_iff.mp B.linearIndependent _ hl'
    funext k
    exact (mul_eq_zero.mp (hz k)).resolve_right hpe
  obtain ⟨A, -, hA⟩ := Λ.injective_iff_antilipschitz.mp hΛinj
  have hAl : ∀ l, ‖l‖ ≤ A * ‖Λ l‖ := fun l => by
    have := hA.le_mul_dist l 0
    rwa [dist_zero_right, map_zero, dist_zero_right] at this
  have hsurj : ∀ y ∈ K, ∃ l, Λ l = y := by
    intro y hy
    refine ⟨fun k => B.repr ⟨y, hy⟩ k * ((p : ℚ_[p]) ^ e)⁻¹, ?_⟩
    rw [hΛ]
    have e1 := congrArg Subtype.val (B.sum_repr ⟨y, hy⟩)
    rw [Submodule.coe_sum] at e1
    conv_rhs => rw [show y = ((⟨y, hy⟩ : K) : SpaceP p m) from rfl, ← e1]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [w, smul_smul, Submodule.coe_smul, mul_assoc, inv_mul_cancel₀ hpe, mul_one]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt (A : ℝ) hp1
  have hpow : ∀ j : ℕ, ‖(p : ℚ_[p]) ^ j‖ * (p : ℝ) ^ j = 1 := fun j => by
    rw [norm_p_pow, ← mul_pow, inv_mul_cancel₀ (by positivity), one_pow]
  have hΛint : ∀ l : Fin r → ℚ_[p], (∀ k, ‖l k‖ ≤ 1) → Λ l ∈ integralCube p m := by
    intro l hl i
    rw [hΛ, Finset.sum_apply]
    exact norm_sum_le_one _ _ fun k _ => norm_mul_le_one p (hl k) (hw k i)
  have hΛK : ∀ l, Λ l ∈ K := fun l => by
    rw [hΛ]
    exact K.sum_mem fun k _ => K.smul_mem _ (hwK k)
  have hfix : ∀ y ∈ K, ∀ g ∈ H, σ.toFun g y = y := by
    intro y hy g hg
    rcases hHc g hg with rfl | rfl
    · rw [σ.map_one, one_apply_eq_self]
    · exact (hK y).mp hy
  refine ⟨b, fun n hbn => ⟨?_, ?_⟩⟩
  · have hNZ : NeZero (p ^ (n - b)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    let lv : (Fin r → ZMod (p ^ (n - b))) → Fin r → ℚ_[p] := fun a k => ((a k).val : ℚ_[p])
    have hlv : ∀ a k, ‖lv a k‖ ≤ 1 := fun a k => by
      exact_mod_cast PadicInt.norm_le_one ((a k).val : ℤ_[p])
    let Ψ : (Fin r → ZMod (p ^ (n - b))) → (levelModule σ hσ n).invariants H := fun a =>
      ⟨reduce n (Λ (lv a)), fun g hg => by
        have e := σ.reduce_apply (n := n) g (hΛint _ (hlv a))
        rw [hfix _ (hΛK _) g hg] at e
        exact e.symm⟩
    have hΨ : Function.Injective Ψ := by
      intro a a' h
      have h1 : reduce n (Λ (lv a)) = reduce n (Λ (lv a')) := congrArg Subtype.val h
      obtain ⟨t, ht, et⟩ := CongruentMod.of_reduce_eq (hΛint _ (hlv a')) (hΛint _ (hlv a)) h1.symm
      have hpn : ((p : ℚ_[p]) ^ n) ≠ 0 :=
        pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
      have e2 : Λ (((p : ℚ_[p]) ^ n)⁻¹ • (lv a' - lv a)) = t := by
        rw [map_smul, map_sub, et, smul_smul, inv_mul_cancel₀ hpn, one_smul]
      have hnorm : ‖((p : ℚ_[p]) ^ n)⁻¹ • (lv a' - lv a)‖ ≤ A := by
        have h5 := hAl (((p : ℚ_[p]) ^ n)⁻¹ • (lv a' - lv a))
        rw [e2] at h5
        have ht1 : ‖t‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr ht
        nlinarith [A.coe_nonneg, norm_nonneg t]
      funext k
      set d : ℤ := ((a' k).val : ℤ) - (a k).val
      have hk : ‖(d : ℚ_[p])‖ ≤ (p : ℝ) ^ (-((n - b : ℕ) : ℤ)) := by
        have h3 : ‖((p : ℚ_[p]) ^ n)⁻¹ * (lv a' k - lv a k)‖ ≤ (p : ℝ) ^ b :=
          (norm_le_pi_norm (((p : ℚ_[p]) ^ n)⁻¹ • (lv a' - lv a)) k).trans (hnorm.trans hb.le)
        have hd : (d : ℚ_[p]) = lv a' k - lv a k := by simp [d, lv]
        rw [norm_mul, norm_inv, norm_p_pow, inv_pow, inv_inv, ← hd] at h3
        have h4 : ‖(d : ℚ_[p])‖ ≤ (p : ℝ) ^ b / (p : ℝ) ^ n := by
          rw [le_div_iff₀ (by positivity), mul_comm]
          exact h3
        refine h4.trans (le_of_eq ?_)
        have hpn' : (p : ℝ) ^ n = (p : ℝ) ^ b * (p : ℝ) ^ (n - b) := by
          rw [← pow_add, Nat.add_sub_cancel' hbn]
        rw [_root_.zpow_neg, zpow_natCast, hpn']
        field_simp
      have hdvd := (Padic.norm_int_le_pow_iff_dvd d (n - b)).mp hk
      have hlt : d.natAbs < ((p ^ (n - b) : ℕ) : ℤ).natAbs := by
        have h1 := ZMod.val_lt (a k)
        have h2 := ZMod.val_lt (a' k)
        simp only [d, Int.natAbs_natCast]
        omega
      have h0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (by exact_mod_cast hdvd) hlt
      have : (a k).val = (a' k).val := by
        simp only [d, sub_eq_zero] at h0
        exact_mod_cast h0.symm
      exact ZMod.val_injective _ this
    have hcard := Nat.card_le_card_of_injective Ψ hΨ
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin,
      ← pow_mul] at hcard
    exact hcard
  · have hhalf := norm_two_inv hp
    let Pr : SpaceP p m → SpaceP p m := fun x => (2 : ℚ_[p])⁻¹ • (x + σ.toFun c x)
    have hPrK : ∀ x, Pr x ∈ K := fun x => by
      rw [hK]
      simp only [Pr, map_smul, map_add, hcc2]
      rw [add_comm]
    have hPrint : ∀ x ∈ integralCube p m, Pr x ∈ integralCube p m := fun x hx i => by
      change ‖(2 : ℚ_[p])⁻¹ * (x i + σ.toFun c x i)‖ ≤ 1
      rw [norm_mul, hhalf, one_mul]
      exact norm_add_le_one p (hx i) (σ.integral c x hx i)
    choose l hl using fun x => hsurj (Pr x) (hPrK x)
    have hlb : ∀ x ∈ integralCube p m, ∀ k, ‖(p : ℚ_[p]) ^ b * l x k‖ ≤ 1 := by
      intro x hx k
      have h1 : ‖l x‖ ≤ A := by
        have := hAl (l x)
        rw [hl] at this
        exact this.trans (by
          have := (pi_norm_le_iff_of_nonneg zero_le_one).mpr (hPrint x hx)
          nlinarith [A.coe_nonneg])
      rw [norm_mul, ← hpow b]
      exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ k).trans (h1.trans hb.le))
        (norm_nonneg _)
    let Φ : (levelModule σ hσ n).invariants H → Fin r → ZMod (p ^ (n + b)) := fun a k =>
      reductionP p (n + b) ((p : ℚ_[p]) ^ b * l (lift a.1) k)
    have hΦ : Function.Injective Φ := by
      rintro ⟨a, ha⟩ ⟨a', ha'⟩ h
      have hkk : ∀ k, ∃ μ : ℚ_[p], ‖μ‖ ≤ 1 ∧
          l (lift a) k - l (lift a') k = (p : ℚ_[p]) ^ n * μ := by
        intro k
        have hk := norm_sub_le_of_reductionP_eq (hlb _ (lift_mem a) k) (hlb _ (lift_mem a') k)
          (congrFun h k)
        have hpN : ((p : ℚ_[p]) ^ n) ≠ 0 :=
          pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
        refine ⟨((p : ℚ_[p]) ^ n)⁻¹ * (l (lift a) k - l (lift a') k), ?_, by
          rw [← mul_assoc, mul_inv_cancel₀ hpN, one_mul]⟩
        rw [← mul_sub, norm_mul, pow_add, norm_p_pow, mul_comm (((p : ℝ)⁻¹) ^ n)] at hk
        have hk' : ‖l (lift a) k - l (lift a') k‖ ≤ ((p : ℝ)⁻¹) ^ n :=
          le_of_mul_le_mul_left hk (by positivity)
        rw [norm_mul, norm_inv, norm_p_pow]
        calc (((p : ℝ)⁻¹) ^ n)⁻¹ * ‖l (lift a) k - l (lift a') k‖ ≤
              (((p : ℝ)⁻¹) ^ n)⁻¹ * ((p : ℝ)⁻¹) ^ n :=
              mul_le_mul_of_nonneg_left hk' (by positivity)
          _ = 1 := inv_mul_cancel₀ (by positivity)
      choose μ hμ hμe using hkk
      have hP : CongruentMod n (Pr (lift a)) (Pr (lift a')) := by
        refine ⟨Λ μ, hΛint μ hμ, ?_⟩
        rw [← hl, ← hl, ← map_sub, ← map_smul]
        congr 1
        funext k
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hμe]
      have hxP : ∀ (y : (levelModule σ hσ n).M), y ∈ (levelModule σ hσ n).invariants H →
          CongruentMod n (lift y) (Pr (lift y)) := by
        intro y hy
        obtain ⟨t, ht, et⟩ := (congruentMod_of_invariant hσ hy ⟨c, hcH⟩).symm
        refine ⟨(2 : ℚ_[p])⁻¹ • t, fun i => ?_, ?_⟩
        · change ‖(2 : ℚ_[p])⁻¹ * t i‖ ≤ 1
          rw [norm_mul, hhalf, one_mul]
          exact ht i
        · have e1 : lift y - Pr (lift y) = (2 : ℚ_[p])⁻¹ • (lift y - σ.toFun c (lift y)) := by
            simp only [Pr]
            module
          rw [e1, et, smul_comm]
      have hx := ((hxP a ha).trans hP).trans (hxP a' ha').symm
      apply Subtype.ext
      have e := hx.reduce_eq (lift_mem a')
      rw [reduce_lift_level hσ a, reduce_lift_level hσ a'] at e
      exact e
    have hcard := Nat.card_le_card_of_injective Φ hΦ
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card (α := Fin r), Fintype.card_fin,
      ← pow_mul] at hcard
    exact hcard

end B0199.Cyclic
