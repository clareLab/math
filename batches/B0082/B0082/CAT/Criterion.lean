module

public import B0082.Cone.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

@[expose] public section

namespace B0082

variable {X : Type*} {d : X → X → ℝ}

theorem dist_nonneg_of_pseudometric (hd0 : ∀ x, d x x = 0) (hds : ∀ x y, d x y = d y x)
    (hdt : ∀ x y z, d x z ≤ d x y + d y z) (x y : X) : 0 ≤ d x y := by
  have := hdt x y x
  rw [hd0, hds y x] at this
  linarith

theorem sq_dist_le_of_midpoint (hd0 : ∀ x, d x x = 0) (hds : ∀ x y, d x y = d y x)
    (hdt : ∀ x y z, d x z ≤ d x y + d y z) {y z m m' : X}
    (hm : ∀ x, d x m ^ 2 ≤ d x y ^ 2 / 2 + d x z ^ 2 / 2 - d y z ^ 2 / 4)
    (h1 : d y m' ≤ d y z / 2) (h2 : d m' z ≤ d y z / 2) (x : X) :
    d x m' ^ 2 ≤ d x y ^ 2 / 2 + d x z ^ 2 / 2 - d y z ^ 2 / 4 := by
  have hnn := dist_nonneg_of_pseudometric hd0 hds hdt
  have h0 : d m' m = 0 := by
    have h := hm m'
    rw [hds m' y] at h
    have a1 : d y m' ^ 2 ≤ (d y z / 2) ^ 2 := pow_le_pow_left₀ (hnn _ _) h1 2
    have a2 : d m' z ^ 2 ≤ (d y z / 2) ^ 2 := pow_le_pow_left₀ (hnn _ _) h2 2
    have : d m' m ^ 2 ≤ 0 := by nlinarith
    nlinarith [hnn m' m]
  have e1 := hdt x m m'
  have e2 := hdt x m' m
  rw [hds m m', h0] at e1
  rw [h0] at e2
  have : d x m' = d x m := le_antisymm (by linarith) (by linarith)
  rw [this]
  exact hm x

theorem sq_dist_geodesic_le (hd0 : ∀ x, d x x = 0) (hds : ∀ x y, d x y = d y x)
    (hdt : ∀ x y z, d x z ≤ d x y + d y z)
    (hM : ∀ y z, ∃ m, ∀ x, d x m ^ 2 ≤ d x y ^ 2 / 2 + d x z ^ 2 / 2 - d y z ^ 2 / 4)
    {y z : X} {γ : ℝ → X} (hγ : IsGeodesicPath d y z γ) (x : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    d x (γ t) ^ 2 ≤ (1 - t) * d x y ^ 2 + t * d x z ^ 2 - t * (1 - t) * d y z ^ 2 := by
  obtain ⟨hγ0, hγ1, hγd⟩ := hγ
  have hnn := dist_nonneg_of_pseudometric hd0 hds hdt
  set D := d y z
  let g : ℝ → ℝ := fun s =>
    d x (γ s) ^ 2 - ((1 - s) * d x y ^ 2 + s * d x z ^ 2 - s * (1 - s) * D ^ 2)
  have hg0 : g 0 = 0 := by simp [g, hγ0]
  have hg1 : g 1 = 0 := by simp [g, hγ1]
  have hstep : ∀ c h, 0 ≤ h → 0 ≤ c - h → c + h ≤ 1 →
      g c ≤ (g (c - h) + g (c + h)) / 2 := by
    intro c h hh hc1 hc2
    have m1 : c - h ∈ Set.Icc (0 : ℝ) 1 := ⟨hc1, by linarith⟩
    have m2 : c + h ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, hc2⟩
    have m3 : c ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    obtain ⟨m, hm⟩ := hM (γ (c - h)) (γ (c + h))
    have e12 := hγd (c - h) m1 c m3
    have e23 := hγd c m3 (c + h) m2
    have e13 := hγd (c - h) m1 (c + h) m2
    rw [show c - h - c = -h by ring, abs_neg, abs_of_nonneg hh] at e12
    rw [show c - (c + h) = -h by ring, abs_neg, abs_of_nonneg hh] at e23
    rw [show c - h - (c + h) = -(2 * h) by ring, abs_neg, abs_of_nonneg (by linarith)] at e13
    have key := sq_dist_le_of_midpoint hd0 hds hdt (m' := γ c) hm (by rw [e12, e13]; linarith)
      (by rw [e23, e13]; linarith) x
    rw [e13] at key
    simp only [g]
    nlinarith [key]
  have hcont : ContinuousOn g (Set.Icc 0 1) := by
    have hf : ContinuousOn (fun s => d x (γ s)) (Set.Icc 0 1) := by
      refine (LipschitzOnWith.of_dist_le_mul (K := D.toNNReal) fun a ha b hb => ?_).continuousOn
      have hD0 : 0 ≤ D := hnn y z
      rw [Real.coe_toNNReal _ hD0, Real.dist_eq, Real.dist_eq, mul_comm, ← hγd a ha b hb]
      rw [abs_le]
      constructor
      · linarith [hdt x (γ b) (γ a), hds (γ b) (γ a), hdt x (γ a) (γ b)]
      · linarith [hdt x (γ b) (γ a), hds (γ b) (γ a), hdt x (γ a) (γ b)]
    exact (hf.pow 2).sub (Continuous.continuousOn (by fun_prop))
  by_contra hcon
  push Not at hcon
  have hgt : 0 < g t := by simp only [g]; linarith
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t, ht⟩ hcont
  set M := g t₀
  have hMpos : 0 < M := lt_of_lt_of_le hgt (hmax ht)
  let T := Set.Icc (0 : ℝ) 1 ∩ g ⁻¹' {M}
  have hTc : IsCompact T :=
    isCompact_Icc.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton) Set.inter_subset_left
  have hTne : T.Nonempty := ⟨t₀, ht₀, rfl⟩
  have ht₁ := hTc.sSup_mem hTne
  set t₁ := sSup T
  obtain ⟨⟨h0, h1⟩, hgt₁⟩ := ht₁
  have hgt₁' : g t₁ = M := hgt₁
  have hne0 : t₁ ≠ 0 := by
    rintro h
    rw [h, hg0] at hgt₁'
    linarith
  have hne1 : t₁ ≠ 1 := by
    rintro h
    rw [h, hg1] at hgt₁'
    linarith
  have hpos : 0 < min t₁ (1 - t₁) := lt_min (lt_of_le_of_ne h0 (Ne.symm hne0))
    (by have := lt_of_le_of_ne h1 hne1; linarith)
  set h := min t₁ (1 - t₁)
  have hs := hstep t₁ h hpos.le (by linarith [min_le_left t₁ (1 - t₁)])
    (by linarith [min_le_right t₁ (1 - t₁)])
  have hle1 : g (t₁ - h) ≤ M :=
    hmax ⟨by linarith [min_le_left t₁ (1 - t₁)], by linarith⟩
  have hle2 : g (t₁ + h) ≤ M :=
    hmax ⟨by linarith, by linarith [min_le_right t₁ (1 - t₁)]⟩
  have hmem : t₁ + h ∈ T :=
    ⟨⟨by linarith, by linarith [min_le_right t₁ (1 - t₁)]⟩, by
      show g (t₁ + h) = M
      linarith⟩
  have := le_csSup hTc.bddAbove hmem
  linarith

theorem isCATZero_of_midpoint (hd0 : ∀ x, d x x = 0) (hds : ∀ x y, d x y = d y x)
    (hdt : ∀ x y z, d x z ≤ d x y + d y z) (hgeo : ∀ x y, ∃ γ, IsGeodesicPath d x y γ)
    (hM : ∀ y z, ∃ m, ∀ x, d x m ^ 2 ≤ d x y ^ 2 / 2 + d x z ^ 2 / 2 - d y z ^ 2 / 4) :
    IsCATZero d := by
  refine ⟨hd0, hds, hdt, hgeo, ?_⟩
  intro x y z γ η hγ hη s hs t ht
  have h1 := sq_dist_geodesic_le hd0 hds hdt hM hη (γ s) ht
  have h2 := sq_dist_geodesic_le hd0 hds hdt hM hγ z hs
  have h3 : d (γ s) x = s * d x y := by
    have := hγ.2.2 s hs 0 ⟨le_rfl, zero_le_one⟩
    rwa [hγ.1, sub_zero, abs_of_nonneg hs.1] at this
  rw [h3, hds (γ s) z] at h1
  rw [hds z x, hds z y] at h2
  have h4 := mul_le_mul_of_nonneg_left h2 ht.1
  nlinarith [h1, h4]

end B0082
