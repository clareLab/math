module

public import B0197.Approximation.Lift
public import B0197.Polynomial.Insertion
public import B0197.Limits.KernelSelection

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Set ZeroAtInfty

noncomputable section

variable {k l : ℕ}

abbrev TableIndex (k : ℕ) := ℕ × Fin (Module.finrank ℝ (HorizontalSpace k))

abbrev TableSpace (k : ℕ) := TableIndex k → Icc (-1 : ℝ) 1

def tableZero (k : ℕ) : TableSpace k := fun _ => ⟨0, by norm_num, by norm_num⟩

theorem abs_inner_gradientField_basis_le (hk : 0 < k) {a : Test k} (ha : a ∈ testBall k)
    (x : Heis k) (s : Fin (Module.finrank ℝ (HorizontalSpace k))) :
    |inner ℝ (gradientField hk a x) (horizontalBasis k s)| ≤ 1 := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [(horizontalBasis k).orthonormal.1 s, mul_one]
  exact norm_gradientField_le_one hk ha x

def tableMap (hk : 0 < k) (a : ℕ → Test k) (ha : ∀ q, a q ∈ testBall k) (x : Heis k) :
    TableSpace k := fun qs =>
  ⟨inner ℝ (gradientField hk (a qs.1) x) (horizontalBasis k qs.2),
    abs_le.1 (abs_inner_gradientField_basis_le hk (ha qs.1) x qs.2)⟩

theorem continuous_tableMap (hk : 0 < k) (a : ℕ → Test k) (ha : ∀ q, a q ∈ testBall k) :
    Continuous (tableMap hk a ha) :=
  continuous_pi fun qs => Continuous.subtype_mk
    (Continuous.inner (𝕜 := ℝ) (gradientField hk (a qs.1)).continuous continuous_const) _

theorem tendsto_tableMap (hk : 0 < k) (a : ℕ → Test k) (ha : ∀ q, a q ∈ testBall k) :
    Tendsto (tableMap hk a ha) (cocompact (Heis k)) (𝓝 (tableZero k)) := by
  refine tendsto_pi_nhds.2 fun qs => ?_
  rw [tendsto_subtype_rng]
  have h := (Filter.Tendsto.inner (𝕜 := ℝ) (gradientField hk (a qs.1)).zero_at_infty'
    (tendsto_const_nhds (x := horizontalBasis k qs.2)))
  simpa [tableMap, tableZero] using h

variable {K : Type*} [TopologicalSpace K]

def transferField {π : Heis k → K} (hπ : Continuous π) {y₀ : K}
    (hπ0 : Tendsto π (cocompact (Heis k)) (𝓝 y₀)) {Φ : K → HorizontalSpace k}
    (hΦ : Continuous Φ) : HorizontalFields k where
  toFun x := Φ (π x) - Φ y₀
  continuous_toFun := (hΦ.comp hπ).sub continuous_const
  zero_at_infty' := by
    have h := ((hΦ.tendsto y₀).comp hπ0).sub_const (Φ y₀)
    simpa using h

theorem transferField_apply {π : Heis k → K} (hπ : Continuous π) {y₀ : K}
    (hπ0 : Tendsto π (cocompact (Heis k)) (𝓝 y₀)) {Φ : K → HorizontalSpace k}
    (hΦ : Continuous Φ) (x : Heis k) : transferField hπ hπ0 hΦ x = Φ (π x) - Φ y₀ := rfl

theorem norm_transferField_le {π : Heis k → K} (hπ : Continuous π) {y₀ : K}
    (hπ0 : Tendsto π (cocompact (Heis k)) (𝓝 y₀)) {Φ : K → HorizontalSpace k}
    (hΦ : Continuous Φ) {C : ℝ} (hC : ∀ y, ‖Φ y‖ ≤ C) :
    ‖transferField hπ hπ0 hΦ‖ ≤ 2 * C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC y₀)
  refine norm_zeroAtInfty_le (by positivity) fun x => ?_
  rw [transferField_apply]
  refine (norm_sub_le _ _).trans ?_
  linarith [hC (π x), hC y₀]

theorem transferField_sub {π : Heis k → K} (hπ : Continuous π) {y₀ : K}
    (hπ0 : Tendsto π (cocompact (Heis k)) (𝓝 y₀)) {Φ Φ' : K → HorizontalSpace k}
    (hΦ : Continuous Φ) (hΦ' : Continuous Φ') :
    transferField hπ hπ0 hΦ - transferField hπ hπ0 hΦ' = transferField hπ hπ0 (hΦ.sub hΦ') := by
  ext x : 1
  change (Φ (π x) - Φ y₀) - (Φ' (π x) - Φ' y₀) = (Φ (π x) - Φ' (π x)) - (Φ y₀ - Φ' y₀)
  abel

abbrev JointValues (k l : ℕ) := PiLp 2 fun _ : Fin l ⊕ Fin l => HorizontalSpace k

def jointField {π : Heis k → K} (hπ : Continuous π) {y₀ : K}
    (hπ0 : Tendsto π (cocompact (Heis k)) (𝓝 y₀)) (G : C₀(Heis l × K, JointValues k l))
    (i : Fin l ⊕ Fin l) (g : Heis l) : HorizontalFields k :=
  transferField hπ hπ0
    (Φ := fun y => PiLp.proj (𝕜 := ℝ) 2 (fun _ => HorizontalSpace k) i (G (g, y)))
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ => HorizontalSpace k) i).continuous.comp
      (G.continuous.comp (Continuous.prodMk_right g)))

theorem norm_jointField_le {π : Heis k → K} (hπ : Continuous π) {y₀ : K}
    (hπ0 : Tendsto π (cocompact (Heis k)) (𝓝 y₀)) (G : C₀(Heis l × K, JointValues k l))
    (i : Fin l ⊕ Fin l) (g : Heis l) {C : ℝ} (hC : ∀ y, ‖G (g, y)‖ ≤ C) :
    ‖jointField hπ hπ0 G i g‖ ≤ 2 * C :=
  norm_transferField_le hπ hπ0 _ fun y => (PiLp.norm_apply_le (G (g, y)) i).trans (hC y)

theorem continuous_jointField [CompactSpace K] {π : Heis k → K} (hπ : Continuous π) {y₀ : K}
    (hπ0 : Tendsto π (cocompact (Heis k)) (𝓝 y₀)) (G : C₀(Heis l × K, JointValues k l))
    (i : Fin l ⊕ Fin l) : Continuous (jointField hπ hπ0 G i) := by
  refine continuous_iff_continuousAt.2 fun g => Metric.tendsto_nhds.2 fun ε hε => ?_
  have hP : ∀ y ∈ (univ : Set K), ∀ᶠ z : Heis l × K in 𝓝 (g, y),
      ‖G (z.1, z.2) - G (g, z.2)‖ < ε / 4 := by
    intro y _
    have hc : Continuous fun z : Heis l × K => G z - G (g, z.2) :=
      G.continuous.sub (G.continuous.comp (Continuous.prodMk_right g |>.comp continuous_snd))
    have h0 : G (g, y) - G (g, (g, y).2) = 0 := sub_self _
    have := (hc.tendsto (g, y)).eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4))
    filter_upwards [this] with z hz
    rw [sub_self, dist_zero_right] at hz
    exact hz
  filter_upwards [isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun g' y => ‖G (g', y) - G (g, y)‖ < ε / 4) hP] with g' hg'
  rw [dist_eq_norm, jointField, jointField, transferField_sub]
  refine (norm_transferField_le hπ hπ0 _ (C := ε / 4) fun y => ?_).trans_lt (by linarith)
  rw [Pi.sub_apply, ← map_sub]
  exact (PiLp.norm_apply_le _ i).trans (hg' y (mem_univ y)).le

end

end B0197
