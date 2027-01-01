module

public import B0199.Cohomology.StableImage

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology Matrix IntegralRepresentation

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem CongruentMod.norm_le {n : ℕ} {x y : SpaceP p m} (h : CongruentMod n x y) :
    ‖x - y‖ ≤ ((p : ℝ)⁻¹) ^ n := by
  obtain ⟨t, ht, e⟩ := h
  rw [e, norm_smul, norm_p_pow]
  have : ‖t‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr ht
  calc ((p : ℝ)⁻¹) ^ n * ‖t‖ ≤ ((p : ℝ)⁻¹) ^ n * 1 :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = ((p : ℝ)⁻¹) ^ n := mul_one _

theorem CongruentMod.of_norm_le {n : ℕ} {x y : SpaceP p m} (h : ‖x - y‖ ≤ ((p : ℝ)⁻¹) ^ n) :
    CongruentMod n x y := by
  have hpn : ((p : ℚ_[p]) ^ n) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  refine ⟨((p : ℚ_[p]) ^ n)⁻¹ • (x - y), fun i => ?_, by
    rw [smul_smul, mul_inv_cancel₀ hpn, one_smul]⟩
  change ‖((p : ℚ_[p]) ^ n)⁻¹ * (x - y) i‖ ≤ 1
  rw [norm_mul, norm_inv, norm_p_pow]
  have hi : ‖(x - y) i‖ ≤ ((p : ℝ)⁻¹) ^ n := (norm_le_pi_norm _ i).trans h
  have hpos : (0 : ℝ) < ((p : ℝ)⁻¹) ^ n :=
    pow_pos (inv_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)) n
  calc (((p : ℝ)⁻¹) ^ n)⁻¹ * ‖(x - y) i‖ ≤ (((p : ℝ)⁻¹) ^ n)⁻¹ * ((p : ℝ)⁻¹) ^ n :=
        mul_le_mul_of_nonneg_left hi (by positivity)
    _ = 1 := inv_mul_cancel₀ hpos.ne'

theorem eq_of_forall_congruentMod {x y : SpaceP p m} (h : ∀ n, CongruentMod n x y) : x = y := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp)
  rw [zero_add]
  exact ((h n).norm_le).trans hn.le

theorem exists_limit_congruent {G : Type} (N : ℕ) (x : ℕ → G → SpaceP p m)
    (hx : ∀ k g, CongruentMod (N + k) (x (k + 1) g) (x k g)) :
    ∃ U : G → SpaceP p m, ∀ k g, CongruentMod (N + k) (U g) (x k g) := by
  have hmono : ∀ k i g, CongruentMod (N + k) (x (k + i) g) (x k g) := by
    intro k i g
    induction i with
    | zero => exact CongruentMod.refl _ _
    | succ i ih => exact ((hx (k + i) g).mono (by omega)).trans ih
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hcauchy : ∀ g, CauchySeq fun k => x k g := by
    intro g
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp)
    refine ⟨K, fun j hj => ?_⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [dist_eq_norm]
    calc ‖x (K + i) g - x K g‖ ≤ ((p : ℝ)⁻¹) ^ (N + K) := (hmono K i g).norm_le
      _ ≤ ((p : ℝ)⁻¹) ^ K := pow_le_pow_of_le_one (by positivity)
          (inv_le_one_of_one_le₀ hp.le) (by omega)
      _ < ε := hK
  choose U hU using fun g => cauchySeq_tendsto_of_complete (hcauchy g)
  refine ⟨U, fun k g => CongruentMod.of_norm_le ?_⟩
  have hlim : Tendsto (fun j => ‖x j g - x k g‖) atTop (𝓝 ‖U g - x k g‖) :=
    ((hU g).sub tendsto_const_nhds).norm
  refine le_of_tendsto hlim (eventually_atTop.mpr ⟨k, fun j hj => ?_⟩)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  exact (hmono k i g).norm_le

theorem continuous_of_congruent {G : Type} [TopologicalSpace G] (N : ℕ) (x : ℕ → G → SpaceP p m)
    (hx : ∀ k, Continuous (x k)) (U : G → SpaceP p m)
    (hU : ∀ k g, CongruentMod (N + k) (U g) (x k g)) : Continuous U := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hunif : ∀ ε > 0, ∀ᶠ k in atTop, ∀ g, dist (U g) (x k g) < ε := by
    intro ε hε
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp)
    refine eventually_atTop.mpr ⟨K, fun k hk g => ?_⟩
    rw [dist_eq_norm]
    calc ‖U g - x k g‖ ≤ ((p : ℝ)⁻¹) ^ (N + k) := (hU k g).norm_le
      _ ≤ ((p : ℝ)⁻¹) ^ K := pow_le_pow_of_le_one (by positivity)
          (inv_le_one_of_one_le₀ hp.le) (by omega)
      _ < ε := hK
  have hT : TendstoUniformly x U atTop := by
    rw [Metric.tendstoUniformly_iff]
    exact hunif
  exact hT.continuous (Filter.Frequently.of_forall hx)

variable {F L : Type} [Field F] [Field L] [Algebra F L]
  {σ : IntegralRepresentation p Gal(L/F) m} (hσ : ContinuousIntegral σ)

theorem exists_compatible_step {n : ℕ} (w : (levelModule σ hσ n).cocycles ⊤)
    (s : (levelModule σ hσ (n + 1)).H1 ⊤)
    (hs : castH1 hσ (Nat.le_succ n) ⊤ s = QuotientAddGroup.mk w) :
    ∃ w' : (levelModule σ hσ (n + 1)).cocycles ⊤, QuotientAddGroup.mk w' = s ∧
      FiniteGaloisModule.mapCocycles (castLevel hσ (Nat.le_succ n))
        (castLevel_smul hσ (Nat.le_succ n)) ⊤ w' = w := by
  obtain ⟨w₀, rfl⟩ := QuotientAddGroup.mk_surjective s
  have hs' : (QuotientAddGroup.mk (FiniteGaloisModule.mapCocycles (castLevel hσ (Nat.le_succ n))
      (castLevel_smul hσ (Nat.le_succ n)) ⊤ w₀) : (levelModule σ hσ n).H1 ⊤) =
      QuotientAddGroup.mk w := hs
  rw [QuotientAddGroup.eq] at hs'
  obtain ⟨a, ha⟩ := hs'
  let b : (levelModule σ hσ (n + 1)).M := reduce (n + 1) (lift a)
  have hb : castLevel hσ (Nat.le_succ n) b = a := by
    change castVec (Nat.le_succ n) (reduce (n + 1) (lift a)) = a
    rw [castVec_apply_reduce _ (lift_mem a)]
    exact reduce_lift_level hσ a
  refine ⟨w₀ + (levelModule σ hσ (n + 1)).coboundaryCocycle ⊤ b,
    FiniteGaloisModule.mk_add_coboundary _ _ _ _, Subtype.ext (funext fun g => ?_)⟩
  have e := ha g
  rw [AddSubgroup.coe_add, AddSubgroup.coe_neg, Pi.add_apply, Pi.neg_apply,
    neg_add_eq_iff_eq_add] at e
  rw [FiniteGaloisModule.mapCocycles_apply, AddSubgroup.coe_add, Pi.add_apply, map_add, e]
  change castLevel hσ (Nat.le_succ n) (w₀.1 g) +
    castLevel hσ (Nat.le_succ n) ((g : Gal(L/F)) • b - b) =
      castLevel hσ (Nat.le_succ n) (w₀.1 g) + ((g : Gal(L/F)) • a - a)
  rw [map_sub, castLevel_smul, hb]

end B0199.Cyclic
