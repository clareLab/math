module

public import B0199.Statements.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.NumberTheory.Padics.ProperSpace

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open Filter Topology

variable {p : ℕ} [Fact p.Prime] {G : Type} {m : ℕ}

theorem exists_finset_fixed (σ : G → SpaceP p m →ₗ[ℚ_[p]] SpaceP p m)
    (hσ : ∀ x, (∀ g, σ g x = x) → x = 0) :
    ∃ s : Finset G, ∀ x, (∀ g ∈ s, σ g x = x) → x = 0 := by
  classical
  let K : Finset G → Submodule ℚ_[p] (SpaceP p m) := fun s =>
    ⨅ g ∈ s, LinearMap.ker (σ g - LinearMap.id)
  have hK : ∀ s x, x ∈ K s ↔ ∀ g ∈ s, σ g x = x := by
    intro s x
    simp only [K, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
      sub_eq_zero]
  have hex : ∃ n, ∃ s, Module.finrank ℚ_[p] (K s) = n := ⟨_, ∅, rfl⟩
  obtain ⟨s, hs⟩ := Nat.find_spec hex
  refine ⟨s, fun x hx => ?_⟩
  by_contra hx0
  have hne : ¬ ∀ g, σ g x = x := fun h => hx0 (hσ x h)
  push Not at hne
  obtain ⟨g, hg⟩ := hne
  have hlt : K (insert g s) < K s := by
    refine lt_of_le_of_ne (fun y hy => ?_) fun heq => ?_
    · rw [hK] at hy ⊢
      exact fun h hh => hy h (Finset.mem_insert_of_mem hh)
    · have hxs : x ∈ K (insert g s) := heq ▸ (hK s x).mpr hx
      rw [hK] at hxs
      exact hg (hxs g (Finset.mem_insert_self g s))
  exact Nat.find_min hex ((Submodule.finrank_lt_finrank_of_lt hlt).trans_eq hs) ⟨insert g s, rfl⟩

theorem exists_norm_le_of_fixed (σ : G → SpaceP p m →ₗ[ℚ_[p]] SpaceP p m)
    (hσ : ∀ x, (∀ g, σ g x = x) → x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : SpaceP p m) (B : ℝ), 0 ≤ B → (∀ g, ‖σ g x - x‖ ≤ B) →
      ‖x‖ ≤ C * B := by
  obtain ⟨s, hs⟩ := exists_finset_fixed σ hσ
  let f : SpaceP p m →ₗ[ℚ_[p]] (s → SpaceP p m) :=
    LinearMap.pi fun g => σ g.1 - LinearMap.id
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr fun x hx => hs x fun g hg => ?_
    have h := congrFun hx ⟨g, hg⟩
    simp only [f, LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.id_apply,
      Pi.zero_apply] at h
    exact sub_eq_zero.mp h
  obtain ⟨K, -, hK⟩ := f.injective_iff_antilipschitz.mp hf
  refine ⟨K, K.coe_nonneg, fun x B hB hx => ?_⟩
  have h1 := hK.le_mul_dist x 0
  rw [dist_zero_right, map_zero, dist_zero_right] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun g => ?_
  simpa [f] using hx g.1

theorem exists_coboundary_of_approx (σ : G → SpaceP p m →ₗ[ℚ_[p]] SpaceP p m)
    (hσ : ∀ x, (∀ g, σ g x = x) → x = 0) (v : G → SpaceP p m) (B : ℝ) (hv : ∀ g, ‖v g‖ ≤ B)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (e : G → SpaceP p m) (y : SpaceP p m),
      (∀ g, ‖e g‖ ≤ ε) ∧ ∀ g, v g = e g + (σ g y - y)) :
    ∃ y, ∀ g, v g = σ g y - y := by
  obtain ⟨C, hC, hCb⟩ := exists_norm_le_of_fixed σ hσ
  choose e y he hey using fun n : ℕ => happrox (1 / ((n : ℝ) + 1)) (by positivity)
  have hy : ∀ n, y n ∈ Metric.closedBall (0 : SpaceP p m) (C * (max B 0 + 1)) := by
    intro n
    rw [mem_closedBall_zero_iff]
    refine hCb _ _ (by positivity) fun g => ?_
    have h : σ g (y n) - y n = v g - e n g := by
      rw [hey n g]
      abel
    have he1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    rw [h]
    calc ‖v g - e n g‖ ≤ ‖v g‖ + ‖e n g‖ := norm_sub_le _ _
      _ ≤ max B 0 + 1 := add_le_add ((hv g).trans (le_max_left _ _)) ((he n g).trans he1)
  obtain ⟨z, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hy
  refine ⟨z, fun g => ?_⟩
  have h1 : Tendsto (fun n => σ g (y (φ n)) - y (φ n)) atTop (𝓝 (σ g z - z)) :=
    (((σ g).continuous_of_finiteDimensional.tendsto z).comp hlim).sub hlim
  have h2 : Tendsto (fun n => e (φ n) g) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => he (φ n) g) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have h3 := h2.add h1
  rw [zero_add] at h3
  have h4 : (fun n => e (φ n) g + (σ g (y (φ n)) - y (φ n))) = fun _ => v g := by
    funext n
    exact (hey (φ n) g).symm
  rw [h4] at h3
  exact tendsto_nhds_unique tendsto_const_nhds h3

theorem exists_coefficient_bound (σ : G → SpaceP p m →ₗ[ℚ_[p]] SpaceP p m)
    (hσ : ∀ x, (∀ g, σ g x = x) → x = 0) {s : ℕ} (u : Fin s → G → SpaceP p m) (Bu : ℝ)
    (hu : ∀ k g, ‖u k g‖ ≤ Bu)
    (hind : ∀ μ : Fin s → ℚ_[p], (∃ y, ∀ g, ∑ k, μ k • u k g = σ g y - y) → μ = 0) :
    ∃ C : ℝ, ∀ (c : Fin s → ℚ_[p]) (w : G → SpaceP p m) (x : SpaceP p m),
      (∀ g, ‖w g‖ ≤ 1) → (∀ g, ∑ k, c k • u k g = w g + (σ g x - x)) → ‖c‖ ≤ C := by
  by_contra hcon
  push Not at hcon
  choose c w x hw hcx hc using fun n : ℕ => hcon ((n : ℝ) + 1)
  have hpos : ∀ n, 0 < ‖c n‖ := fun n => lt_of_le_of_lt (by positivity) (hc n)
  have hs : Nonempty (Fin s) := by
    by_contra hs
    rw [not_nonempty_iff] at hs
    have h0 : c 0 = 0 := Subsingleton.elim _ _
    exact (hpos 0).ne' (by rw [h0, norm_zero])
  choose k hk using fun n => Finite.exists_max fun j => ‖c n j‖
  let a : ℕ → ℚ_[p] := fun n => c n (k n)
  have ha : ∀ n, ‖a n‖ = ‖c n‖ := fun n =>
    le_antisymm (norm_le_pi_norm (c n) (k n))
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => hk n j)
  have ha0 : ∀ n, a n ≠ 0 := fun n h => (hpos n).ne' (by rw [← ha n, h, norm_zero])
  let μ : ℕ → Fin s → ℚ_[p] := fun n => (a n)⁻¹ • c n
  have hμ : ∀ n, ‖μ n‖ = 1 := by
    intro n
    simp only [μ, norm_smul, norm_inv, ha n]
    exact inv_mul_cancel₀ (hpos n).ne'
  have hμb : ∀ n, μ n ∈ Metric.closedBall (0 : Fin s → ℚ_[p]) 1 := fun n => by
    rw [mem_closedBall_zero_iff, hμ n]
  obtain ⟨μ₀, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hμb
  have hμ₀ : ‖μ₀‖ = 1 := by
    have h := (continuous_norm.tendsto μ₀).comp hlim
    have h' : (fun n => ‖μ (φ n)‖) = fun _ => (1 : ℝ) := funext fun n => hμ (φ n)
    exact tendsto_nhds_unique h (by simp [Function.comp_def, h'])
  set B₀ := max Bu 0
  have hB₀ : 0 ≤ B₀ := le_max_right _ _
  have hsum : ∀ (d : Fin s → ℚ_[p]) g, ‖∑ j, d j • u j g‖ ≤ s * ‖d‖ * B₀ := by
    intro d g
    calc ‖∑ j, d j • u j g‖ ≤ ∑ j, ‖d j • u j g‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin s, ‖d‖ * B₀ := Finset.sum_le_sum fun j _ => by
          rw [norm_smul]
          exact mul_le_mul (norm_le_pi_norm d j) ((hu j g).trans (le_max_left _ _))
            (norm_nonneg _) (norm_nonneg _)
      _ = s * ‖d‖ * B₀ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  obtain ⟨y, hy⟩ := exists_coboundary_of_approx σ hσ (fun g => ∑ j, μ₀ j • u j g) (s * 1 * B₀)
    (fun g => hμ₀ ▸ hsum μ₀ g) fun ε hε => by
    have hδ : 0 < ε / (2 * (s * B₀ + 1)) := by positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim _ hδ
    obtain ⟨N', hN'⟩ := exists_nat_gt (2 / ε)
    set n := max N N'
    have hdist : ‖μ₀ - μ (φ n)‖ < ε / (2 * (s * B₀ + 1)) := by
      rw [← dist_eq_norm, dist_comm]
      exact hN n (le_max_left _ _)
    have hφn : (N' : ℝ) ≤ φ n := by
      exact_mod_cast (le_max_right N N').trans (hφ.id_le n)
    have han : 2 / ε < ‖a (φ n)‖ := by
      rw [ha]
      calc 2 / ε < N' := hN'
        _ ≤ φ n := hφn
        _ < (φ n : ℝ) + 1 := lt_add_one _
        _ < ‖c (φ n)‖ := hc (φ n)
    refine ⟨fun g => ∑ j, (μ₀ - μ (φ n)) j • u j g + (a (φ n))⁻¹ • w (φ n) g,
      (a (φ n))⁻¹ • x (φ n), fun g => ?_, fun g => ?_⟩
    · have h1 : ‖∑ j, (μ₀ - μ (φ n)) j • u j g‖ ≤ ε / 2 := by
        refine (hsum _ g).trans ?_
        have hle : ‖μ₀ - μ (φ n)‖ ≤ ε / (2 * (s * B₀ + 1)) := hdist.le
        calc (s : ℝ) * ‖μ₀ - μ (φ n)‖ * B₀ = ‖μ₀ - μ (φ n)‖ * (s * B₀) := by ring
          _ ≤ ε / (2 * (s * B₀ + 1)) * (s * B₀ + 1) :=
            mul_le_mul hle (by linarith) (by positivity) (by positivity)
          _ = ε / 2 := by field_simp
      have h2 : ‖(a (φ n))⁻¹ • w (φ n) g‖ ≤ ε / 2 := by
        rw [norm_smul, norm_inv]
        have hapos : 0 < ‖a (φ n)‖ := lt_of_le_of_lt (by positivity) han
        calc ‖a (φ n)‖⁻¹ * ‖w (φ n) g‖ ≤ ‖a (φ n)‖⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left (hw (φ n) g) (by positivity)
          _ ≤ ε / 2 := by
              rw [mul_one]
              rw [inv_le_comm₀ hapos (by positivity), inv_div]
              exact han.le
      calc _ ≤ ‖∑ j, (μ₀ - μ (φ n)) j • u j g‖ + ‖(a (φ n))⁻¹ • w (φ n) g‖ := norm_add_le _ _
        _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
        _ = ε := by ring
    · have h := hcx (φ n) g
      have hμn : ∑ j, μ (φ n) j • u j g =
          (a (φ n))⁻¹ • w (φ n) g + (σ g ((a (φ n))⁻¹ • x (φ n)) - (a (φ n))⁻¹ • x (φ n)) := by
        simp only [μ, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, h, map_smul,
          smul_add, smul_sub]
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
      rw [add_assoc (_ - _), ← hμn]
      abel
  have h0 := hind μ₀ ⟨y, hy⟩
  rw [h0, norm_zero] at hμ₀
  exact zero_ne_one hμ₀

end B0199.Cyclic
