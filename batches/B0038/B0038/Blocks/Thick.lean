module

public import B0038.Blocks.Curve
public import B0038.Seq.Approx

@[expose] public section

namespace B0038

open Module Polynomial Filter

universe u

noncomputable section

section Finite

variable {k : Type u} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

theorem ev2_C_C_mul [FiniteDimensional k V] (T U : Module.End k V) (c : k) (Q : k[X][X]) :
    ev2 T U (C (C c) * Q) = c • ev2 T U Q := by
  rw [ev2_C_mul, aeval_C, Algebra.smul_def]

theorem rk_smul_pow [FiniteDimensional k V] {c : k} (hc : c ≠ 0) (F : Module.End k V) (J : ℕ) :
    rk ((c • F) ^ J) = rk (F ^ J) := by
  rw [_root_.smul_pow]
  exact rk_smul_eq _ (pow_ne_zero _ hc) _

theorem rk_pow_le_add [FiniteDimensional k V] (F G : Module.End k V) (J : ℕ) :
    rk (F ^ J) ≤ rk (G ^ J) + J * rk (F - G) := by
  have h1 := rk_sub_le_rk_sub_add (F ^ J) (G ^ J) 0
  rw [sub_zero, sub_zero] at h1
  have h2 := rk_pow_sub_pow_le F G J
  omega

end Finite

namespace System

variable {σ : Setting.{u}} (S : System σ)

theorem fullyRepairable_of_pow_negl_A (hS : S.Admissible) (hα : σ.α) (J : ℕ)
    (hJ : σ.Negl fun i => (rk (S.A i ^ J) : ℝ)) : S.FullyRepairable := by
  refine S.fullyRepairable_of_negl_dim ((hJ.add_fun ((hS.1 hα).const_mul (J : ℝ)
    (Nat.cast_nonneg _))).mono (Eventually.of_forall fun i => ?_))
  have h1 := rk_add_finrank_ker (S.A i ^ J)
  have h2 := finrank_ker_pow_le (S.A i) J
  have : finrank (σ.k i) (S.X i) ≤ rk (S.A i ^ J) + J * finrank (σ.k i) (LinearMap.ker (S.A i)) :=
    by omega
  exact_mod_cast this

theorem fullyRepairable_of_pow_negl_B (hS : S.Admissible) (hβ : σ.β) (J : ℕ)
    (hJ : σ.Negl fun i => (rk (S.B i ^ J) : ℝ)) : S.FullyRepairable := by
  refine S.fullyRepairable_of_negl_dim ((hJ.add_fun ((hS.2 hβ).const_mul (J : ℝ)
    (Nat.cast_nonneg _))).mono (Eventually.of_forall fun i => ?_))
  have h1 := rk_add_finrank_ker (S.B i ^ J)
  have h2 := finrank_ker_pow_le (S.B i) J
  have : finrank (σ.k i) (S.X i) ≤ rk (S.B i ^ J) + J * finrank (σ.k i) (LinearMap.ker (S.B i)) :=
    by omega
  exact_mod_cast this

theorem thick_blocks_of_not_dvd (hS : S.Admissible) (p : σ.PolySeq)
    (hp : ∀ᶠ i in (σ.ω : Filter ℕ), Irreducible (p.1 i)) (J : ℕ) (hJ : 1 ≤ J)
    (hpJ : σ.Negl fun i => (rk (ev2 (S.A i) (S.B i) (p.1 i) ^ J) : ℝ))
    (hα : σ.α → ∀ᶠ i in (σ.ω : Filter ℕ), ¬ p.1 i ∣ C Polynomial.X)
    (hβ : σ.β → ∀ᶠ i in (σ.ω : Filter ℕ), ¬ p.1 i ∣ Polynomial.X) : S.FullyRepairable := by
  classical
  obtain ⟨N, hN⟩ := p.2
  have hc : ∀ i, ∃ c : σ.k i, (BoxLE N (p.1 i) ∧ p.1 i ≠ 0 ∧ Irreducible (p.1 i)) →
      c ≠ 0 ∧ (C (C c) * shear (N + 1) (p.1 i)).Monic ∧ 1 ≤ (shear (N + 1) (p.1 i)).natDegree ∧
        (shear (N + 1) (p.1 i)).natDegree ≤ (N + 1) * N + N ∧
        ∀ b, ((shear (N + 1) (p.1 i)).coeff b).natDegree ≤ N := by
    intro i
    by_cases h : BoxLE N (p.1 i) ∧ p.1 i ≠ 0 ∧ Irreducible (p.1 i)
    · obtain ⟨hB, h0, hirr⟩ := h
      have hpc : ∀ c : σ.k i, p.1 i ≠ C (C c) := by
        intro c hpc
        apply hirr.not_isUnit
        have hc0 : c ≠ 0 := by
          rintro rfl
          apply h0
          rw [hpc, map_zero, map_zero]
        rw [hpc]
        exact isUnit_C.2 (isUnit_C.2 hc0.isUnit)
      obtain ⟨c, hc0, hm, h1, h2, h3⟩ := shear_lead (N + 1) N (by omega) (p.1 i) hB h0 hpc
      exact ⟨c, fun _ => ⟨hc0, hm, h1, h2, h3⟩⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose c hc using hc
  obtain ⟨P, hPdef⟩ : ∃ P : ∀ i, (σ.k i)[X][X], ∀ i, P i = C (C (c i)) * shear (N + 1) (p.1 i) :=
    ⟨_, fun _ => rfl⟩
  have hPprop : ∀ᶠ i in (σ.ω : Filter ℕ), (P i).Monic ∧ 1 ≤ (P i).natDegree ∧
      (P i).natDegree ≤ (N + 1) * N + N ∧ (∀ b, ((P i).coeff b).natDegree ≤ N) ∧
      Irreducible (P i) ∧ (σ.α → ¬ P i ∣ C Polynomial.X + Polynomial.X ^ (N + 1)) ∧
      (σ.β → ¬ P i ∣ Polynomial.X) := by
    have hαe : ∀ᶠ i in (σ.ω : Filter ℕ), σ.α → ¬ p.1 i ∣ C Polynomial.X := by
      by_cases ha : σ.α
      · filter_upwards [hα ha] with i hi
        exact fun _ => hi
      · exact Eventually.of_forall fun _ h => absurd h ha
    have hβe : ∀ᶠ i in (σ.ω : Filter ℕ), σ.β → ¬ p.1 i ∣ Polynomial.X := by
      by_cases hb : σ.β
      · filter_upwards [hβ hb] with i hi
        exact fun _ => hi
      · exact Eventually.of_forall fun _ h => absurd h hb
    filter_upwards [hN, hp, hαe, hβe] with i hNi hpi hai hbi
    obtain ⟨hc0, hm, h1, h2, h3⟩ := hc i ⟨hNi.1, hNi.2, hpi⟩
    have hu : IsUnit (C (C (c i)) : (σ.k i)[X][X]) := isUnit_C.2 (isUnit_C.2 hc0.isUnit)
    rw [hPdef]
    refine ⟨hm, ?_, ?_, fun b => ?_, (irreducible_isUnit_mul hu).2 (irreducible_shear _ hpi),
      fun ha hdvd => ?_, fun hb hdvd => ?_⟩
    · rw [natDegree_C_mul (C_ne_zero.2 hc0)]
      exact h1
    · rw [natDegree_C_mul (C_ne_zero.2 hc0)]
      exact h2
    · rw [coeff_C_mul]
      exact (natDegree_C_mul_le _ _).trans (h3 b)
    · apply hai ha
      rw [← shear_dvd_iff (N + 1), shear_CX]
      exact dvd_of_mul_left_dvd hdvd
    · apply hbi hb
      rw [← shear_dvd_iff (N + 1), shear_X]
      exact dvd_of_mul_left_dvd hdvd
  have hPbox : ∀ᶠ i in (σ.ω : Filter ℕ), BoxLE ((N + 1) * N + N) (P i) := by
    filter_upwards [hPprop] with i hi
    exact ⟨hi.2.2.1, fun b => (hi.2.2.2.1 b).trans (by nlinarith)⟩
  have hPJ : σ.Negl fun i =>
      (rk (ev2 (S.A i - S.B i ^ (N + 1)) (S.B i) (P i) ^ J) : ℝ) := by
    refine (hpJ.add_fun (S.comm_negl.const_mul ((J * ((N + 1) * ((N + 1) * (N * (N * (N + 1 + 1) *
      (N * (N + 1 + 1) + 1) ^ 4)))) : ℕ) : ℝ) (Nat.cast_nonneg _))).mono ?_
    filter_upwards [hN, hp] with i hNi hpi
    obtain ⟨hc0, -, -, -, -⟩ := hc i ⟨hNi.1, hNi.2, hpi⟩
    have h1 := rk_ev2_shear_sub_le (S.A i) (S.B i) (N + 1) N (p.1 i) hNi.1
    rw [rk_sub_comm] at h1
    have h2 := rk_pow_le_add (ev2 (S.A i - S.B i ^ (N + 1)) (S.B i) (shear (N + 1) (p.1 i)))
      (ev2 (S.A i) (S.B i) (p.1 i)) J
    rw [hPdef, ev2_C_C_mul, rk_smul_pow hc0]
    have m1 := Nat.mul_le_mul_left J h1
    have e : J * ((N + 1) * ((N + 1) * (N * (N * (N + 1 + 1) * (N * (N + 1 + 1) + 1) ^ 4 *
        rk (comm (S.A i) (S.B i)))))) = J * ((N + 1) * ((N + 1) * (N * (N * (N + 1 + 1) *
          (N * (N + 1 + 1) + 1) ^ 4)))) * rk (comm (S.A i) (S.B i)) := by ring
    have : rk (ev2 (S.A i - S.B i ^ (N + 1)) (S.B i) (shear (N + 1) (p.1 i)) ^ J) ≤
        rk (ev2 (S.A i) (S.B i) (p.1 i) ^ J) + J * ((N + 1) * ((N + 1) * (N * (N * (N + 1 + 1) *
          (N * (N + 1 + 1) + 1) ^ 4)))) * rk (comm (S.A i) (S.B i)) := by omega
    exact_mod_cast this
  intro τ hτ
  have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ
  set γ := τ / (4 * J) with hγ
  have hγpos : 0 < γ := by positivity
  obtain ⟨one, -⟩ : ∃ one : σ.PolySeq1, ∀ i, one.1 i = 1 :=
    ⟨⟨fun _ => 1, ⟨0, Eventually.of_forall fun _ => ⟨by simp, one_ne_zero⟩⟩⟩, fun _ => rfl⟩
  have hne : (Set.range (S.kerLen1 (N + 1))).Nonempty := ⟨_, one, rfl⟩
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ := exists_lt_of_lt_csSup hne
    (show sSup (Set.range (S.kerLen1 (N + 1))) - γ < sSup (Set.range (S.kerLen1 (N + 1))) by
      linarith)
  obtain ⟨Ng, hNg⟩ := g.2
  have hcommg := S.negl_comm_aeval_shear (N + 1) g.1 (Ng + 1)
    (hNg.mono fun i hi => Nat.lt_succ_of_le hi.1)
  obtain ⟨V, θ, hθ, hVdef, hVdisj, hdec⟩ := S.fitting_decomp
    (fun i => aeval (S.A i - S.B i ^ (N + 1)) (g.1 i)) hcommg
  have hAV : σ.Negl fun i => (defect (S.A i) (V i) : ℝ) :=
    (hVdef.left fun _ => Nat.cast_nonneg _).left fun _ => Nat.cast_nonneg _
  have hBV : σ.Negl fun i => (defect (S.B i) (V i) : ℝ) :=
    (hVdef.left fun _ => Nat.cast_nonneg _).right fun _ => Nat.cast_nonneg _
  obtain ⟨h, hh1, hθh⟩ : ∃ h, 1 ≤ h ∧ θ h < τ / 16 := by
    have := (hθ.eventually (gt_mem_nhds (show (0 : ℝ) < τ / 16 by positivity))).and
      (eventually_ge_atTop 1)
    obtain ⟨h, hh⟩ := this.exists
    exact ⟨h, hh.2, hh.1⟩
  obtain ⟨Z, C₀, hZ₁, hV₁, hZeq, hZdef, hC₀⟩ := hdec h hh1
  have hAZ : σ.Negl fun i => (defect (S.A i) (Z i) : ℝ) :=
    hZdef.left fun _ => Nat.cast_nonneg _
  have hBZ : σ.Negl fun i => (defect (S.B i) (Z i) : ℝ) :=
    hZdef.right fun _ => Nat.cast_nonneg _
  have hsel := S.univariate_selection (N + 1) g γ (by linarith) V (fun i => Z i ⊔ C₀ i) hV₁ hAV hBV
    (by filter_upwards [hVdisj 1 le_rfl] with i hi; simpa using hi)
  set L₀ := (2 * ((N + 1) * N + N) + (N + 1) + 1) * (N + 1) + 1 with hL₀
  obtain ⟨L, hL⟩ := exists_nat_gt (max (L₀ : ℝ) (8 * (1 + (N + 1) * N) / τ))
  have hL1 : (L₀ : ℝ) < L := (le_max_left _ _).trans_lt hL
  have hL2 : 8 * (1 + (N + 1) * N) / τ < L := (le_max_right _ _).trans_lt hL
  have hLnat : L₀ ≤ L := by exact_mod_cast hL1.le
  set ε := τ / (8 * (J + 1)) with hε
  have hεpos : 0 < ε := by positivity
  have hRV := (S.restrict V (fun i => Z i ⊔ C₀ i) hV₁ hAV hBV).curve_blocks (N + 1) N
    ((N + 1) * N + N) J (by omega) γ P hPprop
    (S.negl_rk_ev2_shear_compress_pow (N + 1) V (fun i => Z i ⊔ C₀ i) hV₁ hAV hBV P _ hPbox J hPJ)
    (fun h' => (hsel h').le) L (by omega) ε hεpos
  have hRZ : (S.restrict Z (fun i => V i ⊔ C₀ i) hZ₁ hAZ hBZ).FullyRepairable := by
    have hRadm := S.restrict_admissible hS Z (fun i => V i ⊔ C₀ i) hZ₁ hAZ hBZ
    have hTZ : σ.Negl fun i => (defect (S.A i - S.B i ^ (N + 1)) (Z i) : ℝ) :=
      (hAZ.add_fun (hBZ.const_mul ((N + 1 : ℕ) : ℝ) (Nat.cast_nonneg _))).mono
        (Eventually.of_forall fun i => by
          exact_mod_cast defect_shear_le (S.A i) (S.B i) (N + 1) (Z i))
    obtain ⟨At, hAt⟩ : ∃ At : ∀ i, Module.End (σ.k i)
        ((S.restrict Z (fun i => V i ⊔ C₀ i) hZ₁ hAZ hBZ).X i), ∀ i,
        At i = compress (hZ₁ i) (S.A i - S.B i ^ (N + 1)) + compress (hZ₁ i) (S.B i) ^ (N + 1) :=
      ⟨fun i => compress (hZ₁ i) (S.A i - S.B i ^ (N + 1)) + compress (hZ₁ i) (S.B i) ^ (N + 1),
        fun _ => rfl⟩
    have hpert : σ.Negl fun i =>
        (rk ((S.restrict Z (fun i => V i ⊔ C₀ i) hZ₁ hAZ hBZ).A i - At i) : ℝ) := by
      refine (hBZ.const_mul ((N + 1 : ℕ) : ℝ) (Nat.cast_nonneg _)).mono
        (Eventually.of_forall fun i => ?_)
      have e : compress (hZ₁ i) (S.A i) - (compress (hZ₁ i) (S.A i - S.B i ^ (N + 1)) +
          compress (hZ₁ i) (S.B i) ^ (N + 1)) =
          compress (hZ₁ i) (S.B i ^ (N + 1)) - compress (hZ₁ i) (S.B i) ^ (N + 1) := by
        rw [compress_sub]
        abel
      rw [hAt]
      show (rk (compress (hZ₁ i) (S.A i) - (compress (hZ₁ i) (S.A i - S.B i ^ (N + 1)) +
          compress (hZ₁ i) (S.B i) ^ (N + 1))) : ℝ) ≤ _
      rw [e]
      exact_mod_cast rk_compress_pow_sub_le (hZ₁ i) (S.B i) (N + 1)
    have hzero : σ.Negl fun i => (rk ((S.restrict Z (fun i => V i ⊔ C₀ i) hZ₁ hAZ hBZ).B i -
        (S.restrict Z (fun i => V i ⊔ C₀ i) hZ₁ hAZ hBZ).B i) : ℝ) := by
      simpa using (Setting.negl_zero (σ := σ))
    refine (S.restrict Z (fun i => V i ⊔ C₀ i) hZ₁ hAZ hBZ).fullyRepairable_of_perturb _ _
      hpert hzero ?_
    obtain ⟨gm, hgm⟩ : ∃ gm : ∀ i, (σ.k i)[X], ∀ i, gm i = C (g.1 i).leadingCoeff⁻¹ * g.1 i :=
      ⟨_, fun _ => rfl⟩
    have hPbox' : ∀ᶠ i in (σ.ω : Filter ℕ), BoxLE (max Ng ((N + 1) * N + N)) (P i) :=
      hPbox.mono fun i hi => hi.mono (le_max_right _ _)
    refine ((S.restrict Z (fun i => V i ⊔ C₀ i) hZ₁ hAZ hBZ).perturb _ _ hpert hzero).finAlg_blocks
      ((S.restrict Z (fun i => V i ⊔ C₀ i) hZ₁ hAZ hBZ).perturb_admissible hRadm _ _ hpert hzero)
      (N + 1) (max Ng ((N + 1) * N + N)) h J hh1 gm P ?_ ?_
    · filter_upwards [hNg, hPprop, hZeq] with i hgi hPi hZi
      obtain ⟨hgN, hg0⟩ := hgi
      have hlc : (g.1 i).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hg0
      refine ⟨?_, ?_, hPi.1, hPi.2.1, hPi.2.2.1.trans (le_max_right _ _), ?_⟩
      · rw [hgm]
        exact monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hlc)
      · rw [hgm, natDegree_C_mul (inv_ne_zero hlc)]
        exact hgN.trans (le_max_left _ _)
      · show aeval (At i - (S.restrict Z (fun i => V i ⊔ C₀ i) hZ₁ hAZ hBZ).B i ^ (N + 1))
          (gm i ^ h) = 0
        rw [hAt]
        show aeval (compress (hZ₁ i) (S.A i - S.B i ^ (N + 1)) +
          compress (hZ₁ i) (S.B i) ^ (N + 1) - compress (hZ₁ i) (S.B i) ^ (N + 1)) (gm i ^ h) = 0
        rw [add_sub_cancel_right]
        have hdef : defect (S.A i - S.B i ^ (N + 1)) (Z i) = 0 := by
          have h1 := defect_ker_le (S.A i - S.B i ^ (N + 1))
            (aeval (S.A i - S.B i ^ (N + 1)) (g.1 i) ^ h)
          rw [← hZi] at h1
          have e : comm (aeval (S.A i - S.B i ^ (N + 1)) (g.1 i) ^ h) (S.A i - S.B i ^ (N + 1)) =
              0 := by
            rw [← map_pow]
            exact comm_aeval_self _ _
          rw [e, rk_zero] at h1
          omega
        have hcomp := rk_compress_aeval_sub_le (hZ₁ i) (S.A i - S.B i ^ (N + 1)) (gm i ^ h)
          (Nat.lt_succ_self _)
        rw [hdef, mul_zero, mul_zero] at hcomp
        have heq := sub_eq_zero.1 (eq_zero_of_rk_eq_zero _ (Nat.le_zero.1 hcomp))
        rw [← heq]
        refine LinearMap.ext fun z => ?_
        rw [compress_apply, LinearMap.zero_apply]
        have hz : ((z : S.X i) : S.X i) ∈ LinearMap.ker
            (aeval (S.A i - S.B i ^ (N + 1)) (g.1 i) ^ h) := by
          rw [← hZi]
          exact z.2
        rw [LinearMap.mem_ker] at hz
        have hgmh : gm i ^ h = C ((g.1 i).leadingCoeff⁻¹ ^ h) * g.1 i ^ h := by
          rw [hgm, mul_pow, C_pow]
        rw [hgmh, map_mul, aeval_C, map_pow (aeval (S.A i - S.B i ^ (N + 1))) (g.1 i) h,
          mul_apply_eq_comp, hz, map_zero, map_zero]
    · refine (S.negl_rk_ev2_compress_pow Z (fun i => V i ⊔ C₀ i) hZ₁
        (fun i => S.A i - S.B i ^ (N + 1)) S.B hTZ hBZ P _ hPbox' J
        (hPJ.mono (Eventually.of_forall fun i => by
          exact_mod_cast rk_compress_le (hZ₁ i) _))).mono
          (Eventually.of_forall fun i => le_of_eq ?_)
      show (rk (ev2 (At i - (S.restrict Z (fun i => V i ⊔ C₀ i) hZ₁ hAZ hBZ).B i ^ (N + 1))
          ((S.restrict Z (fun i => V i ⊔ C₀ i) hZ₁ hAZ hBZ).B i) (P i) ^ J) : ℝ) = _
      rw [hAt]
      show (rk (ev2 (compress (hZ₁ i) (S.A i - S.B i ^ (N + 1)) +
        compress (hZ₁ i) (S.B i) ^ (N + 1) - compress (hZ₁ i) (S.B i) ^ (N + 1))
          (compress (hZ₁ i) (S.B i)) (P i) ^ J) : ℝ) = _
      rw [add_sub_cancel_right]
  have hglue := S.repairable_glue V Z C₀ hV₁ hZ₁ hAV hBV hAZ hBZ _ (τ / 8) (θ h + τ / 16) hRV
    (hRZ (τ / 8) (by positivity)) (hC₀ (τ / 16) (by positivity)) (τ / 8) (by positivity)
  refine hglue.mono ?_
  have h1 : (1 + ((N + 1 : ℕ) : ℝ) * N) / L ≤ τ / 8 := by
    have hLpos : (0 : ℝ) < L := by
      have : (0 : ℝ) ≤ L₀ := Nat.cast_nonneg _
      linarith
    rw [div_le_iff₀ hLpos]
    rw [div_lt_iff₀ hτ] at hL2
    push_cast
    nlinarith
  have h2 : (J : ℝ) * γ = τ / 4 := by
    rw [hγ]
    field_simp
  have h3 : ((J : ℝ) + 1) * ε = τ / 8 := by
    rw [hε]
    field_simp
  push_cast at h1 ⊢
  linarith

theorem thick_blocks (hS : S.Admissible) (p : σ.PolySeq)
    (hp : ∀ᶠ i in (σ.ω : Filter ℕ), Irreducible (p.1 i)) (J : ℕ) (hJ : 1 ≤ J)
    (hpJ : σ.Negl fun i => (rk (ev2 (S.A i) (S.B i) (p.1 i) ^ J) : ℝ)) : S.FullyRepairable := by
  by_cases hA : σ.α ∧ ∀ᶠ i in (σ.ω : Filter ℕ), p.1 i ∣ C Polynomial.X
  · refine S.fullyRepairable_of_pow_negl_A hS hA.1 J (hpJ.mono ?_)
    filter_upwards [hp, hA.2] with i hi hd
    obtain ⟨c, hc, hpc⟩ := eq_smul_X_of_dvd_X (p.1 i) hi hd
    rw [hpc, ev2_C_C_mul, ev2_C, aeval_X, rk_smul_pow hc]
  by_cases hB : σ.β ∧ ∀ᶠ i in (σ.ω : Filter ℕ), p.1 i ∣ Polynomial.X
  · refine S.fullyRepairable_of_pow_negl_B hS hB.1 J (hpJ.mono ?_)
    filter_upwards [hp, hB.2] with i hi hd
    obtain ⟨c, hc, hpc⟩ := eq_smul_Y_of_dvd_Y (p.1 i) hi hd
    rw [hpc, ev2_C_C_mul, ev2_X, rk_smul_pow hc]
  refine S.thick_blocks_of_not_dvd hS p hp J hJ hpJ (fun ha => ?_) (fun hb => ?_)
  · exact Ultrafilter.eventually_not.2 fun h => hA ⟨ha, h⟩
  · exact Ultrafilter.eventually_not.2 fun h => hB ⟨hb, h⟩

end System

end

end B0038
