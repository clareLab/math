module

public import B0199.Cohomology.LocalCounts

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology Matrix IntegralRepresentation

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [Field L] [Algebra F L] {m : ℕ}
  {σ : IntegralRepresentation p Gal(L/F) m} (hσ : ContinuousIntegral σ)

theorem card_levelModule (n : ℕ) : Nat.card (levelModule σ hσ n).M = p ^ (n * m) := by
  change Nat.card (Fin m → ZMod (p ^ n)) = _
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin, ← pow_mul]

theorem congruentMod_of_invariant {n : ℕ} {H : Subgroup Gal(L/F)}
    {a : (levelModule σ hσ n).M} (ha : a ∈ (levelModule σ hσ n).invariants H) (g : H) :
    CongruentMod n (σ.toFun g (lift a)) (lift a) := by
  refine CongruentMod.of_reduce_eq (σ.integral _ _ (lift_mem a)) (lift_mem a) ?_
  have e := ha g g.2
  have e' : @Eq (Fin m → ZMod (p ^ n)) (σ.levelMatrix n g *ᵥ a) a := e
  rw [σ.reduce_apply _ (lift_mem a), reduce_lift_level hσ a]
  exact e'

theorem exists_card_invariants_le (H : Subgroup Gal(L/F))
    (hinv : ∀ x, (∀ g : H, σ.toFun g x = x) → x = 0) :
    ∃ c : ℕ, ∀ n, Nat.card ((levelModule σ hσ n).invariants H) ≤ p ^ (c * m) := by
  classical
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_of_fixed (σ.restrictTo H) hinv
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt C hp1
  refine ⟨b, fun n => ?_⟩
  by_cases hnb : n ≤ b
  · calc Nat.card ((levelModule σ hσ n).invariants H) ≤ Nat.card (levelModule σ hσ n).M :=
          Nat.card_le_card_of_injective _ Subtype.val_injective
      _ = p ^ (n * m) := card_levelModule hσ n
      _ ≤ p ^ (b * m) := Nat.pow_le_pow_right (Fact.out : p.Prime).pos
          (Nat.mul_le_mul_right _ hnb)
  push Not at hnb
  have hpnb : ((p : ℚ_[p]) ^ (n - b)) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hy : ∀ a ∈ (levelModule σ hσ n).invariants H,
      ((p : ℚ_[p]) ^ (n - b))⁻¹ • lift a ∈ integralCube p m := by
    intro a ha
    have hx : ‖lift a‖ ≤ C * ((p : ℝ)⁻¹) ^ n := hC _ _ (by positivity) fun g =>
      (congruentMod_of_invariant hσ ha g).norm_le
    intro i
    change ‖((p : ℚ_[p]) ^ (n - b))⁻¹ * lift a i‖ ≤ 1
    rw [norm_mul, norm_inv, norm_p_pow]
    have hi : ‖lift a i‖ ≤ C * ((p : ℝ)⁻¹) ^ n := (norm_le_pi_norm _ i).trans hx
    have hpos : (0 : ℝ) < (p : ℝ) := by positivity
    have e1 : (((p : ℝ)⁻¹) ^ (n - b))⁻¹ * (C * ((p : ℝ)⁻¹) ^ n) = C * ((p : ℝ)⁻¹) ^ b := by
      have : ((p : ℝ)⁻¹) ^ n = ((p : ℝ)⁻¹) ^ (n - b) * ((p : ℝ)⁻¹) ^ b := by
        rw [← pow_add, Nat.sub_add_cancel hnb.le]
      rw [this]
      field_simp
    calc (((p : ℝ)⁻¹) ^ (n - b))⁻¹ * ‖lift a i‖ ≤
          (((p : ℝ)⁻¹) ^ (n - b))⁻¹ * (C * ((p : ℝ)⁻¹) ^ n) :=
          mul_le_mul_of_nonneg_left hi (by positivity)
      _ = C * ((p : ℝ)⁻¹) ^ b := e1
      _ ≤ (p : ℝ) ^ b * ((p : ℝ)⁻¹) ^ b := mul_le_mul_of_nonneg_right hb.le (by positivity)
      _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hpos.ne', one_pow]
  let Φ : (levelModule σ hσ n).invariants H → Fin m → ZMod (p ^ b) := fun a =>
    reduce b (((p : ℚ_[p]) ^ (n - b))⁻¹ • lift a.1)
  have hΦ : Function.Injective Φ := by
    rintro ⟨a, ha⟩ ⟨a', ha'⟩ h
    have hc := (CongruentMod.of_reduce_eq (hy a ha) (hy a' ha') h).smul_pow (n - b)
    rw [smul_smul, smul_smul, mul_inv_cancel₀ hpnb, one_smul, one_smul,
      Nat.sub_add_cancel hnb.le] at hc
    apply Subtype.ext
    have e := hc.reduce_eq (lift_mem a')
    rw [reduce_lift_level hσ a, reduce_lift_level hσ a'] at e
    exact e
  calc Nat.card ((levelModule σ hσ n).invariants H) ≤ Nat.card (Fin m → ZMod (p ^ b)) :=
        Nat.card_le_card_of_injective Φ hΦ
    _ = p ^ (b * m) := by
        rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin, ← pow_mul]

theorem exists_half (n : ℕ) (hp : p ≠ 2) : ∃ t : ZMod (p ^ n), 2 * t = 1 := by
  have hcop : Nat.Coprime 2 (p ^ n) := by
    refine Nat.Coprime.pow_right _ ?_
    rw [Nat.coprime_two_left]
    exact (Fact.out : p.Prime).odd_of_ne_two hp
  exact ⟨((ZMod.unitOfCoprime 2 hcop)⁻¹ : (ZMod (p ^ n))ˣ), by
    have := (ZMod.unitOfCoprime 2 hcop).mul_inv
    rw [ZMod.coe_unitOfCoprime] at this
    exact_mod_cast this⟩

theorem pow_nsmul_level {n : ℕ} (x : (levelModule σ hσ n).M) : p ^ n • x = 0 := by
  funext i
  change (p ^ n) • (x i : ZMod (p ^ n)) = 0
  rw [nsmul_eq_mul, Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

theorem exists_two_mul_eq (n : ℕ) (hp : p ≠ 2) : ∃ T k : ℕ, 2 * T = 1 + k * p ^ n := by
  obtain ⟨t, ht⟩ := exists_half n hp
  have hp1 : 1 < p ^ n ∨ n = 0 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exact Or.inr h
    · exact Or.inl (Nat.one_lt_pow h.ne' (Fact.out : p.Prime).one_lt)
  rcases hp1 with hp1 | hn
  · refine ⟨t.val, 2 * t.val / p ^ n, ?_⟩
    have h1 : ((2 * t.val : ℕ) : ZMod (p ^ n)) = ((1 : ℕ) : ZMod (p ^ n)) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      exact ht
    rw [ZMod.natCast_eq_natCast_iff'] at h1
    rw [Nat.one_mod_eq_one.mpr hp1.ne'] at h1
    have := Nat.div_add_mod (2 * t.val) (p ^ n)
    rw [h1] at this
    linarith
  · subst hn
    exact ⟨1, 1, by simp⟩

theorem cocycle_mem_coboundaries_of_two {n : ℕ} (hp : p ≠ 2) {H : Subgroup Gal(L/F)}
    {c : Gal(L/F)} (hcH : c ∈ H) (hcc : c * c = 1) (hHc : ∀ g ∈ H, g = 1 ∨ g = c)
    (u : (levelModule σ hσ n).cocycles H) : u ∈ (levelModule σ hσ n).coboundaries H := by
  obtain ⟨T, k, hT⟩ := exists_two_mul_eq n hp
  have h1 : u.1 1 = 0 := by
    have e := u.2.2 1 1
    rw [mul_one] at e
    change u.1 1 = u.1 1 + (1 : Gal(L/F)) • u.1 1 at e
    rw [one_smul] at e
    exact (add_eq_left.mp e.symm)
  have hcc' : (⟨c, hcH⟩ : H) * ⟨c, hcH⟩ = 1 := Subtype.ext hcc
  have h2 : c • u.1 ⟨c, hcH⟩ = -u.1 ⟨c, hcH⟩ := by
    have e := u.2.2 ⟨c, hcH⟩ ⟨c, hcH⟩
    rw [hcc', h1] at e
    exact (neg_eq_of_add_eq_zero_right e.symm).symm
  refine ⟨-(T • u.1 ⟨c, hcH⟩), fun g => ?_⟩
  have hsmul' : ∀ (N : ℕ) (x : Gal(L/F)) (y : (levelModule σ hσ n).M),
      x • (N • y) = N • (x • y) := by
    intro N x y
    induction N with
    | zero => simp
    | succ k ih => rw [succ_nsmul, smul_add, ih, succ_nsmul]
  have hsmul := hsmul' T
  rcases hHc g.1 g.2 with hg | hg
  · have : g = 1 := Subtype.ext hg
    rw [this, h1, OneMemClass.coe_one, one_smul, sub_self]
  · have : g = ⟨c, hcH⟩ := Subtype.ext hg
    rw [this]
    change u.1 ⟨c, hcH⟩ = c • -(T • u.1 ⟨c, hcH⟩) - -(T • u.1 ⟨c, hcH⟩)
    rw [smul_neg, hsmul, h2, smul_neg, neg_neg, sub_neg_eq_add, ← two_nsmul, smul_smul, hT,
      add_nsmul, one_nsmul, mul_nsmul, pow_nsmul_level hσ, add_zero]

end B0199.Cyclic
