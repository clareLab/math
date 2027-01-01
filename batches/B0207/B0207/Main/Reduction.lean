module

public import B0207.Main.Props
public import B0207.Main.Reflexive
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace B0207

open B0207 B0207.DiscreteHeisenberg Filter Statements Asymptotics

theorem ballEmbedsWith_mono {X : Type*} [NormedAddCommGroup X] {N : ℕ} {D D' : ℝ}
    (h : BallEmbedsWith X N D) (hD : D ≤ D') : BallEmbedsWith X N D' := by
  obtain ⟨f, c, hc, hf⟩ := h
  refine ⟨f, c, hc, fun x hx y hy => ⟨(hf x hx y hy).1, (hf x hx y hy).2.trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD hc.le) (Nat.cast_nonneg _)

theorem exists_strictMono_lt_imp_le (ω : ℕ → ℝ) (hω : Tendsto ω atTop atTop) (c : ℕ → ℝ) :
    ∃ Nk : ℕ → ℕ, StrictMono Nk ∧ ∀ k N, Nk k < N → c k ≤ ω N := by
  choose M hM using fun k => eventually_atTop.mp (tendsto_atTop.mp hω (c k))
  let Nk : ℕ → ℕ := fun k => Nat.rec (M 0) (fun k n => max (n + 1) (M (k + 1))) k
  have hsucc : ∀ k, Nk (k + 1) = max (Nk k + 1) (M (k + 1)) := fun k => rfl
  have hM_le : ∀ k, M k ≤ Nk k := by
    intro k
    cases k with
    | zero => exact le_rfl
    | succ k => rw [hsucc]; exact le_max_right _ _
  refine ⟨Nk, strictMono_nat_of_lt_succ fun k => ?_, fun k N hN => hM k N ?_⟩
  · rw [hsucc]; exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  · exact (hM_le k).trans hN.le

theorem arbitrarilySlowHeisenbergDistortion_of_slowDistortionBlocks (h : SlowDistortionBlocks) :
    ArbitrarilySlowHeisenbergDistortion := by
  obtain ⟨C₁, hC⟩ := h
  intro ω hω
  obtain ⟨Nk, hNk, hge⟩ :=
    exists_strictMono_lt_imp_le ω hω (fun k => C₁ * ((k : ℝ) + 2))
  obtain ⟨S, h1, h2⟩ := hC Nk hNk (fun k => (k : ℝ) + 1) (fun k => by simp)
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  refine ⟨S, lp_two_separableSpace, lp_two_inclusionInDoubleDual_surjective, h2, ?_⟩
  rw [eventually_atTop]
  refine ⟨Nk 0 + 1, fun N hN => ?_⟩
  classical
  have hex : ∃ j, N ≤ Nk j := ⟨N, hNk.id_le N⟩
  have hj : N ≤ Nk (Nat.find hex) := Nat.find_spec hex
  have hj0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0] at hj
    omega
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  have hlt : Nk i < N := by
    have := Nat.find_min hex (show i < Nat.find hex by omega)
    omega
  refine ballEmbedsWith_mono (h1 _ N hj) ?_
  have := hge i N hlt
  rw [hi]
  push_cast
  linarith

theorem eventually_log_log_le_log_rpow {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ N : ℕ in atTop, Real.log (Real.log ((N : ℝ) + 16)) ≤ Real.log N ^ θ := by
  have hlo := (isLittleO_log_rpow_atTop hθ).bound (c := (2 : ℝ) ^ (-θ)) (by positivity)
  have htend : Tendsto (fun N : ℕ => Real.log ((N : ℝ) + 16)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 16 tendsto_natCast_atTop_atTop)
  filter_upwards [htend.eventually hlo, eventually_ge_atTop 16] with N h hN
  have hN' : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have hy : 0 ≤ Real.log ((N : ℝ) + 16) := Real.log_nonneg (by linarith)
  have hx : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hyx : Real.log ((N : ℝ) + 16) ≤ 2 * Real.log N := by
    have e : 2 * Real.log N = Real.log ((N : ℝ) ^ 2) := by
      rw [Real.log_pow]; norm_num
    rw [e]
    exact Real.log_le_log (by linarith) (by nlinarith)
  simp only [Real.norm_eq_abs] at h
  rw [abs_of_nonneg (Real.rpow_nonneg hy θ)] at h
  calc Real.log (Real.log ((N : ℝ) + 16)) ≤ |Real.log (Real.log ((N : ℝ) + 16))| :=
        le_abs_self _
    _ ≤ 2 ^ (-θ) * Real.log ((N : ℝ) + 16) ^ θ := h
    _ ≤ 2 ^ (-θ) * (2 * Real.log N) ^ θ := by
        gcongr
    _ = Real.log N ^ θ := by
        rw [Real.mul_rpow (by norm_num) hx, ← mul_assoc, ← Real.rpow_add (by norm_num)]
        simp

theorem noLogPowerLowerBound_of_arbitrarilySlow
    (h : ArbitrarilySlowHeisenbergDistortion) : NoLogPowerLowerBound := by
  have htend : Tendsto (fun N : ℕ => Real.log (Real.log ((N : ℝ) + 16))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right _ 16 tendsto_natCast_atTop_atTop))
  obtain ⟨S, -, -, hdiv, hle⟩ := h _ htend
  refine ⟨S, fun f D hf => ?_, fun θ hθ => ?_⟩
  · obtain ⟨N, hN⟩ := (hdiv D).exists
    obtain ⟨c, hc, hcf⟩ := hf
    exact hN ⟨f, c, hc, fun x _ y _ => hcf x trivial y trivial⟩
  · filter_upwards [hle, eventually_log_log_le_log_rpow hθ] with N h1 h2
    exact ballEmbedsWith_mono h1 h2

end B0207
