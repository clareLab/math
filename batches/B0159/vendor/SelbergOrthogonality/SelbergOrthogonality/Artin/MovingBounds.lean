module

public import SelbergOrthogonality.Artin.MovingPhase
public import SelbergOrthogonality.Artin.GammaAsym

@[expose] public section

noncomputable section

open Complex Filter Set Topology MeasureTheory

namespace Selberg.Reflection

lemma log_qL_le {q L t : ℝ} (hq : 0 < q) (hL : 1 ≤ L) :
    Real.log (q * (L + |t|)) ≤ Real.log (q * L) + Real.log (2 + |t|) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  have : L + |t| ≤ L * (2 + |t|) := by nlinarith [abs_nonneg t]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left this hq.le

lemma log_two_add_pos (t : ℝ) : Real.log 2 ≤ Real.log (2 + |t|) :=
  Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])

lemma le_mul_log {a b : ℝ} (t : ℝ) :
    a * Real.log (2 + |t|) + b ≤ (a + max b 0 / Real.log 2) * Real.log (2 + |t|) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl := log_two_add_pos t
  have hb : b ≤ max b 0 / Real.log 2 * Real.log (2 + |t|) := by
    calc b ≤ max b 0 := le_max_left _ _
      _ = max b 0 / Real.log 2 * Real.log 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (div_nonneg (le_max_right _ _) h2.le)
  nlinarith

namespace Sol

variable {ι : Type*} {P : Params} {X : Chars ι} {Γ : GammaData P X} (F : Sol Γ)

lemma D'_line_le (i : ι) (t : ℝ) : |(deriv (F.D i) (pt 0 t)).re| ≤ P.r * Γ.ℓ i t := by
  have h := F.D'_le i (z := pt 0 t) (by rw [pt_re]; linarith [P.θ_pos])
  rw [pt_im] at h
  exact (Complex.abs_re_le_norm _).trans h

lemma phase_deriv_eq (i : ι) (t : ℝ) : deriv (F.phase i) t =
    (deriv (Γ.G i) (1 / 2 + pt 0 t) / Γ.G i (1 / 2 + pt 0 t)).re + (deriv (F.D i) (pt 0 t)).re :=
  (F.phase_hasDerivAt i t).deriv

theorem phase_deriv_le (i : ι) {a m K : ℝ} (hℓ : ∀ t, Γ.ℓ i t ≤ a + Real.log (2 + |t|))
    (hup : ∀ t, (deriv (Γ.G i) (1 / 2 + pt 0 t) / Γ.G i (1 / 2 + pt 0 t)).re ≤
      m / 2 * Real.log (2 + |t|) + K) (t : ℝ) :
    deriv (F.phase i) t ≤ (m / 2 + P.r) * Real.log (2 + |t|) + (K + P.r * a) := by
  rw [F.phase_deriv_eq]
  have h1 := (abs_le.1 (F.D'_line_le i t)).2
  have h2 := mul_le_mul_of_nonneg_left (hℓ t) P.r_pos.le
  have := hup t
  nlinarith

theorem phase_deriv_ge' (i : ι) {a m K : ℝ} (hℓ : ∀ t, Γ.ℓ i t ≤ a + Real.log (2 + |t|))
    (hlow : ∀ t, m / 2 * Real.log (2 + |t|) - K ≤
      (deriv (Γ.G i) (1 / 2 + pt 0 t) / Γ.G i (1 / 2 + pt 0 t)).re) (t : ℝ) :
    (m / 2 - P.r) * Real.log (2 + |t|) - (K + P.r * a) ≤ deriv (F.phase i) t := by
  rw [F.phase_deriv_eq]
  have h1 := (abs_le.1 (F.D'_line_le i t)).1
  have h2 := mul_le_mul_of_nonneg_left (hℓ t) P.r_pos.le
  have := hlow t
  nlinarith

theorem phase_deriv_le_log (i : ι) {a m K : ℝ} (hℓ : ∀ t, Γ.ℓ i t ≤ a + Real.log (2 + |t|))
    (hup : ∀ t, (deriv (Γ.G i) (1 / 2 + pt 0 t) / Γ.G i (1 / 2 + pt 0 t)).re ≤
      m / 2 * Real.log (2 + |t|) + K) (t : ℝ) :
    deriv (F.phase i) t ≤
      (m / 2 + P.r + max (K + P.r * a) 0 / Real.log 2) * Real.log (2 + |t|) :=
  (F.phase_deriv_le i hℓ hup t).trans (le_mul_log t)

lemma zeroOrd_le_iff (i : ι) (n : ℤ) (x : ℝ) :
    F.zeroOrd i n ≤ x ↔ Γ.c0 i + n * Real.pi ≤ F.phase i x := by
  rw [← F.phase_zeroOrd, (F.phase_strictMono i).le_iff_le]

theorem phase_spacing (i : ι) {a m K κ : ℝ} (hℓ : ∀ t, Γ.ℓ i t ≤ a + Real.log (2 + |t|))
    (hup : ∀ t, (deriv (Γ.G i) (1 / 2 + pt 0 t) / Γ.G i (1 / 2 + pt 0 t)).re ≤
      m / 2 * Real.log (2 + |t|) + K)
    (hlow : ∀ t, m / 2 * Real.log (2 + |t|) - K ≤
      (deriv (Γ.G i) (1 / 2 + pt 0 t) / Γ.G i (1 / 2 + pt 0 t)).re)
    (hκ : P.r < κ) (hm : P.r ≤ m / 2) :
    ∀ᶠ T : ℕ in atTop, ∀ F : Sol Γ, ∀ t ∈ Icc ((T : ℝ) / 4) (4 * T),
      (m / 2 - κ) * Real.log T ≤ deriv (F.phase i) t ∧
        deriv (F.phase i) t ≤ (m / 2 + κ) * Real.log T := by
  have hr := P.r_pos
  set B := K + P.r * a
  set M := ((m / 2 + P.r) * Real.log 6 + (m / 2 - P.r) * Real.log 4 + |B|) / (κ - P.r)
  have hlog : Tendsto (fun T : ℕ => Real.log T) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop M, eventually_ge_atTop 1] with T hT hT1 F t ht
  have hT1' : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  have hTpos : (0 : ℝ) < T := by linarith
  obtain ⟨ht1, ht2⟩ := ht
  have htpos : 0 < t := by linarith
  have habs : |t| = t := abs_of_pos htpos
  have hl6 : Real.log (2 + |t|) ≤ Real.log T + Real.log 6 := by
    rw [habs, ← Real.log_mul hTpos.ne' (by norm_num)]
    exact Real.log_le_log (by linarith) (by linarith)
  have hl4 : Real.log T - Real.log 4 ≤ Real.log (2 + |t|) := by
    rw [habs, ← Real.log_div hTpos.ne' (by norm_num)]
    exact Real.log_le_log (by positivity) (by linarith)
  have hκr : 0 < κ - P.r := by linarith
  have hM : (m / 2 + P.r) * Real.log 6 + (m / 2 - P.r) * Real.log 4 + |B| ≤
      (κ - P.r) * Real.log T := by
    have := mul_le_mul_of_nonneg_left hT hκr.le
    simp only [M] at this
    rw [mul_div_cancel₀ _ hκr.ne'] at this
    linarith
  have h6 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hB := abs_le.1 (le_refl |B|)
  have hBa := neg_abs_le B
  have hBb := le_abs_self B
  have hu := F.phase_deriv_le i hℓ hup t
  have hw := F.phase_deriv_ge' i hℓ hlow t
  have hmr : 0 ≤ m / 2 - P.r := by linarith
  have hmr' : 0 ≤ m / 2 + P.r := by linarith
  have e1 := mul_le_mul_of_nonneg_left hl6 hmr'
  have e2 := mul_le_mul_of_nonneg_left hl4 hmr
  have e3 := mul_nonneg hmr h4
  have e4 := mul_nonneg hmr' h6
  constructor <;> nlinarith

theorem phase_sub (G : Sol Γ) (i : ι) (t : ℝ) :
    F.phase i t - G.phase i t = (F.D i (pt 0 t) - G.D i (pt 0 t)).im := by
  unfold phase
  rw [Complex.sub_im]
  ring

theorem measurable_zeroOrd {Ω : Type*} [MeasurableSpace Ω] (G : Ω → Sol Γ) (i : ι)
    (hD : ∀ t, Measurable fun y => (G y).D i (pt 0 t)) (n : ℤ) :
    Measurable fun y => (G y).zeroOrd i n := by
  refine measurable_of_Iic fun x => ?_
  have e : (fun y => (G y).zeroOrd i n) ⁻¹' Iic x =
      {y | Γ.c0 i + n * Real.pi ≤ (G y).phase i x} := by
    ext y
    simp only [mem_preimage, mem_Iic, Set.mem_ofPred_eq]
    exact (G y).zeroOrd_le_iff i n x
  rw [e]
  refine measurableSet_le measurable_const ?_
  unfold phase
  exact measurable_const.add (Complex.measurable_im.comp (hD x))

end Sol

end Selberg.Reflection

namespace Selberg.Artin

open Reflection PowerRH

lemma line_re (t : ℝ) : (1 / 2 + pt 0 t : ℂ).re = 1 / 2 := by simp

lemma line_im (t : ℝ) : (1 / 2 + pt 0 t : ℂ).im = t := by simp

theorem artG_line {d L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L) {P : Params} {Y : Chars PrimChar}
    {Γ : GammaData P Y}
    (hG : ∀ i s, Γ.G i s = artG d L i s) (i : PrimChar) (t : ℝ) :
    (deriv (Γ.G i) (1 / 2 + pt 0 t) / Γ.G i (1 / 2 + pt 0 t)).re ≤
        ((d : ℝ) - 2) / 2 * Real.log (2 + |t|) +
          ((d : ℝ) / 2 * Real.log (charsP.q i) + CartU d L) ∧
      ((d : ℝ) - 2) / 2 * Real.log (2 + |t|) - (Real.log 2 + Cart d) ≤
        (deriv (Γ.G i) (1 / 2 + pt 0 t) / Γ.G i (1 / 2 + pt 0 t)).re := by
  have e : Γ.G i = artG d L i := funext (hG i)
  rw [e, ← logDeriv_apply]
  have h1 := artG_up d L i (s := 1 / 2 + pt 0 t) (by rw [line_re]; norm_num)
    (by rw [line_re]; norm_num)
  have h2 := artG_low' hd hL i (s := 1 / 2 + pt 0 t) (by rw [line_re]; norm_num)
    (by rw [line_re]; norm_num)
  rw [line_im] at h1 h2
  constructor <;> linarith

theorem archG_line' {ι : Type*} {X : Chars ι} {par : ι → Bool} {A : List WeilBlock}
    (hA : ∀ b ∈ A, Adm b) {k : ℕ} (hk : WeilBlock.two k 0 ∈ A) {L : ℝ} (hL : 1 ≤ L)
    (hLk : L ≤ k) {P : Params} {Y : Chars ι} {Γ : GammaData P Y}
    (hG : ∀ i s, Γ.G i s = archG X par A i s)
    (i : ι) (t : ℝ) :
    (deriv (Γ.G i) (1 / 2 + pt 0 t) / Γ.G i (1 / 2 + pt 0 t)).re ≤
        ((A.map WeilBlock.dim).sum : ℝ) / 2 * Real.log (2 + |t|) +
          (((A.map WeilBlock.dim).sum : ℝ) / 2 * Real.log (X.q i) + (A.map bcst).sum) ∧
      ((A.map WeilBlock.dim).sum : ℝ) / 2 * Real.log (2 + |t|) -
          (Real.log 2 + C0 * (A.map WeilBlock.dim).sum) ≤
        (deriv (Γ.G i) (1 / 2 + pt 0 t) / Γ.G i (1 / 2 + pt 0 t)).re := by
  have e : Γ.G i = archG X par A i := funext (hG i)
  rw [e, ← logDeriv_apply]
  have h1 := archG_up X par hA i (s := 1 / 2 + pt 0 t) (by rw [line_re]; norm_num)
    (by rw [line_re]; norm_num)
  have h2 := archG_low' X par hA hk hL hLk i (s := 1 / 2 + pt 0 t) (by rw [line_re]; norm_num)
  rw [line_im] at h1 h2
  constructor <;> linarith

theorem ℓ_line {ι : Type*} {X : Chars ι} {P : Params} {Γ : GammaData P X} {L : ℝ} (hL : 1 ≤ L)
    (hℓ : ∀ i t, Γ.ℓ i t = Real.log (X.q i * (L + |t|))) (i : ι) (t : ℝ) :
    Γ.ℓ i t ≤ Real.log (X.q i * L) + Real.log (2 + |t|) := by
  rw [hℓ]
  exact log_qL_le (by linarith [X.q_ge i]) hL

end Selberg.Artin
