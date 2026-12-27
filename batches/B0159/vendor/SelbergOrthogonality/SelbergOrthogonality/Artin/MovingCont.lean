module

public import SelbergDefinitions.Artin.MovingCont
public import SelbergOrthogonality.Artin.MovingBounds
public import SelbergOrthogonality.Artin.MovingFix

@[expose] public section

noncomputable section

open Complex Filter Topology Set

namespace Selberg.Reflection.Data

lemma clampY_abs (y : Nat.Primes → ℝ) (p : Nat.Primes) : |clampY y p| ≤ 1 := by
  unfold clampY
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma clampY_continuous (p : Nat.Primes) : Continuous fun y : Nat.Primes → ℝ => clampY y p := by
  unfold clampY
  fun_prop

lemma clampY_of_abs {y : Nat.Primes → ℝ} {p : Nat.Primes} (hy : |y p| ≤ 1) : clampY y p = y p := by
  unfold clampY
  have := abs_le.mp hy
  rw [min_eq_right this.2, max_eq_right this.1]

lemma uY_abs {ε : ℝ} (hε : 0 ≤ ε) (y : Nat.Primes → ℝ) (p : Nat.Primes) :
    |uY ε y p| ≤ ε / p := by
  unfold uY
  have hp : (0 : ℝ) < p := by exact_mod_cast p.prop.pos
  rw [abs_div, abs_mul, abs_of_nonneg hε, abs_of_pos hp]
  gcongr
  calc ε * |clampY y p| ≤ ε * 1 := by gcongr; exact clampY_abs y p
    _ = ε := mul_one ε

lemma uY_continuous (ε : ℝ) (p : Nat.Primes) : Continuous fun y => uY ε y p := by
  unfold uY
  have := clampY_continuous p
  fun_prop

variable {ι : Type*} [DecidableEq ι] (A : Data ι)

lemma uY_le {ε : ℝ} (hε : 0 ≤ ε) (hεκ : ε ≤ A.κ) (y : Nat.Primes → ℝ) (p : Nat.Primes) :
    |uY ε y p| ≤ A.κ / p :=
  (uY_abs hε y p).trans (by gcongr)

def solY (hS : A.Small) {ε : ℝ} (hε : 0 ≤ ε) (hεκ : ε ≤ A.κ) (y : Nat.Primes → ℝ) : Sol A.Γ :=
  ((A.atY hε hεκ y).fixF (A.small_withU hS _)).toSol (A.small_withU hS _)

lemma uY_sub_le {ε : ℝ} (hε : 0 ≤ ε) (y y' : Nat.Primes → ℝ) (p : Nat.Primes) :
    |uY ε y p - uY ε y' p| ≤ 2 * ε / p := by
  have h1 := uY_abs hε y p
  have h2 := uY_abs hε y' p
  have := abs_sub (uY ε y p) (uY ε y' p)
  have e : 2 * ε / (p : ℝ) = ε / p + ε / p := by ring
  linarith

lemma uY_far {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 < η) {N : ℕ}
    (hN : 2 * ε ≤ η * Real.log 2 * Real.sqrt N) (y y' : Nat.Primes → ℝ) (p : Nat.Primes)
    (hp : N ≤ (p : ℕ)) : |uY ε y p - uY ε y' p| ≤ η * A.τ p := by
  refine (uY_sub_le hε y y' p).trans ?_
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast p.prop.one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  have hθ := A.P.θ_pos
  have hl : Real.log 2 ≤ Real.log p :=
    Real.log_le_log (by norm_num) (by exact_mod_cast p.prop.two_le)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs : Real.sqrt N ≤ (p : ℝ) ^ (A.P.θ - 1 / 2) * p := by
    have e : (p : ℝ) ^ (A.P.θ - 1 / 2) * p = (p : ℝ) ^ (A.P.θ + 1 / 2) := by
      rw [show A.P.θ + 1 / 2 = (A.P.θ - 1 / 2) + 1 by ring, Real.rpow_add hp0, Real.rpow_one]
    rw [e]
    calc Real.sqrt N ≤ Real.sqrt p := Real.sqrt_le_sqrt (by exact_mod_cast hp)
      _ = (p : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  unfold τ
  rw [div_le_iff₀ hp0]
  have hpw : 0 ≤ (p : ℝ) ^ (A.P.θ - 1 / 2) * p := by positivity
  calc 2 * ε ≤ η * Real.log 2 * Real.sqrt N := hN
    _ ≤ η * Real.log p * ((p : ℝ) ^ (A.P.θ - 1 / 2) * p) := by
        gcongr
    _ = _ := by ring

lemma exists_far {ε η : ℝ} (hη : 0 < η) : ∃ N : ℕ, 2 * ε ≤ η * Real.log 2 * Real.sqrt N := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨⌈(2 * ε / (η * Real.log 2)) ^ 2⌉₊, ?_⟩
  have h1 : 2 * ε / (η * Real.log 2) ≤ Real.sqrt ⌈(2 * ε / (η * Real.log 2)) ^ 2⌉₊ := by
    calc 2 * ε / (η * Real.log 2) ≤ |2 * ε / (η * Real.log 2)| := le_abs_self _
      _ = Real.sqrt ((2 * ε / (η * Real.log 2)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ _ := Real.sqrt_le_sqrt (Nat.le_ceil _)
  rw [div_le_iff₀ (by positivity)] at h1
  linarith

theorem solY_D_continuous (hS : A.Small) {ε : ℝ} (hε : 0 ≤ ε) (hεκ : ε ≤ A.κ) (i : ι) {z : ℂ}
    (hz : A.lo ≤ z.re) : Continuous fun y => (A.solY hS hε hεκ y).D i z := by
  rw [continuous_iff_continuousAt]
  intro y₀
  set A' := A.atY hε hεκ y₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro e he
  have hℓ : 1 ≤ A'.Γ.ℓ i z.im := A'.Γ.ℓ_one i z.im
  have hCU := A'.CU_nonneg
  set η := e / (4 * (A'.CU + 1) * A'.Γ.ℓ i z.im) with hη
  have hη0 : 0 < η := by positivity
  have hb : ∀ (y : Nat.Primes → ℝ) (p : Nat.Primes),
      ‖|A'.u p - uY ε y p| * (p : ℝ) ^ (-A'.a)‖ ≤ 2 * ε * (p : ℝ) ^ (-(1 + A'.a)) := by
    intro y p
    have hp0 : (0 : ℝ) < p := by exact_mod_cast p.prop.pos
    rw [Real.norm_of_nonneg (by positivity)]
    have e1 : (p : ℝ) ^ (-(1 + A'.a)) = (p : ℝ) ^ (-A'.a) / p := by
      rw [show -(1 + A'.a) = -A'.a + (-1) by ring, Real.rpow_add hp0, Real.rpow_neg_one]
      ring
    rw [e1]
    have := uY_sub_le hε y₀ y p
    calc |A'.u p - uY ε y p| * (p : ℝ) ^ (-A'.a) ≤ 2 * ε / p * (p : ℝ) ^ (-A'.a) := by
          gcongr; exact this
      _ = _ := by ring
  have hw : ∀ y, Summable fun p => |A'.u p - uY ε y p| * (p : ℝ) ^ (-A'.a) := fun y =>
    Summable.of_norm_bounded (A'.Zl_summable.mul_left (2 * ε)) (hb y)
  have hsum : Tendsto (fun y => ∑' p, |A'.u p - uY ε y p| * (p : ℝ) ^ (-A'.a)) (𝓝 y₀)
      (𝓝 0) := by
    have := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝 y₀)
      (g := fun _ : Nat.Primes => (0 : ℝ))
      (f := fun y p => |A'.u p - uY ε y p| * (p : ℝ) ^ (-A'.a))
      (A'.Zl_summable.mul_left (2 * ε)) ?_ (Eventually.of_forall hb)
    · simpa using this
    · intro p
      have hc : Continuous fun y => |A'.u p - uY ε y p| * (p : ℝ) ^ (-A'.a) := by
        have := uY_continuous ε p
        fun_prop
      have := hc.tendsto y₀
      have e0 : |A'.u p - uY ε y₀ p| * (p : ℝ) ^ (-A'.a) = 0 := by
        show |uY ε y₀ p - uY ε y₀ p| * (p : ℝ) ^ (-A'.a) = 0
        simp
      rw [e0] at this
      exact this
  obtain ⟨N, hN⟩ := exists_far (ε := ε) hη0
  have hnear : ∀ᶠ y in 𝓝 y₀, ∀ n ∈ Finset.range N, ∀ h : n.Prime,
      |A'.u ⟨n, h⟩ - uY ε y ⟨n, h⟩| ≤ η * A'.τ ⟨n, h⟩ := by
    rw [eventually_all_finset]
    intro n _
    by_cases hn : n.Prime
    · have ht := Metric.tendsto_nhds.mp ((uY_continuous ε ⟨n, hn⟩).tendsto y₀) _
        (mul_pos hη0 (A'.τ_pos ⟨n, hn⟩))
      filter_upwards [ht] with y hy
      intro h
      rw [Real.dist_eq, abs_sub_comm] at hy
      exact hy.le
    · exact Eventually.of_forall fun y h => absurd h hn
  filter_upwards [hnear, hsum.eventually (Iio_mem_nhds hη0)] with y hy hs
  have hl : ∀ p, |A'.u p - uY ε y p| ≤ η * A'.τ p := by
    intro p
    by_cases hp : (p : ℕ) < N
    · exact hy p (Finset.mem_range.mpr hp) p.prop
    · exact A'.uY_far hε hη0 hN y₀ y p (not_lt.mp hp)
  have key := A'.fixF_D_sub (u' := uY ε y) (hu' := A.uY_le hε hεκ y) (A.small_withU hS _)
    (A'.small_withU (A.small_withU hS _) _) hl (hw y) i hz
  rw [dist_comm, dist_eq_norm]
  have hs' : ∑' p, |A'.u p - uY ε y p| * (p : ℝ) ^ (-A'.a) < η := hs
  calc ‖(A.solY hS hε hεκ y₀).D i z - (A.solY hS hε hεκ y).D i z‖
      ≤ 2 * (η * A'.CU + ∑' p, |A'.u p - uY ε y p| * (p : ℝ) ^ (-A'.a)) * A'.Γ.ℓ i z.im := key
    _ ≤ 2 * (η * A'.CU + η) * A'.Γ.ℓ i z.im := by gcongr
    _ = e / 2 * ((A'.CU + 1) * A'.Γ.ℓ i z.im) / ((A'.CU + 1) * A'.Γ.ℓ i z.im) := by
        rw [hη]; field_simp; ring
    _ < e := by
        rw [mul_div_assoc, div_self (by positivity), mul_one]
        linarith

theorem solY_zeroOrd_measurable (hS : A.Small) {ε : ℝ} (hε : 0 ≤ ε) (hεκ : ε ≤ A.κ) (i : ι)
    (n : ℤ) : Measurable fun y => (A.solY hS hε hεκ y).zeroOrd i n :=
  Sol.measurable_zeroOrd _ i (fun t => (A.solY_D_continuous hS hε hεκ i (by
    rw [pt_re, A.lo_eq]; linarith [A.rc_pos, A.P.θ_pos])).measurable) n

end Selberg.Reflection.Data
