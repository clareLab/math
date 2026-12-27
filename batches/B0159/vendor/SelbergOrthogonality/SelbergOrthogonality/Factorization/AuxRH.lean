module

public import SelbergDefinitions.Factorization.AuxRH
public import SelbergOrthogonality.Factorization.AuxProduct
public import SelbergOrthogonality.Reflection.Main
public import SelbergOrthogonality.Reflection.Kernel
public import SelbergOrthogonality.Reflection.TwData

@[expose] public section

noncomputable section
open Filter Finset Real
open scoped Topology ComplexConjugate
namespace Selberg

def powLocal (P : Reflection.Params) : Reflection.Local P where
  s _ k t := t ^ k
  s_low _ _ _ _ _ _ := rfl
  s_bound _ k t _ ht := by
    rw [abs_pow]
    exact (pow_le_one₀ (abs_nonneg t) (ht.trans P.ts_le)).trans P.CL_ge
  s_lip _ k t t' _ ht ht' := by
    have h1 := abs_pow_sub_pow_le t t' k
    have hm : max |t| |t'| ^ (k - 1) ≤ 1 :=
      pow_le_one₀ (le_max_of_le_left (abs_nonneg t)) (max_le (ht.trans P.ts_le) (ht'.trans P.ts_le))
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [k.cast_nonneg (α := ℝ)]
    have hk : (k : ℝ) ≤ P.CL * ((k : ℝ) + 1) ^ P.CL := by
      have h2 := Real.self_le_rpow_of_one_le hk1 P.CL_ge
      have h3 : 0 ≤ ((k : ℝ) + 1) ^ P.CL := Real.rpow_nonneg (by linarith) _
      nlinarith [P.CL_ge]
    have h0 := abs_nonneg (t - t')
    calc |t ^ k - t' ^ k| ≤ |t - t'| * k * max |t| |t'| ^ (k - 1) := h1
      _ ≤ |t - t'| * k * 1 := by gcongr
      _ = (k : ℝ) * |t - t'| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hk h0

theorem qg_add_const (b : ℂ) : QuadraticGrowth (fun z => z + b) := by
  refine ⟨1 + ‖b‖, by positivity, fun z => ?_⟩
  have h1 := norm_add_le z b
  have h2 := Real.add_one_le_exp ((1 + ‖b‖) * (1 + ‖z‖) ^ 2)
  nlinarith [norm_nonneg z, norm_nonneg b, mul_nonneg (norm_nonneg b) (norm_nonneg z),
    mul_nonneg (norm_nonneg b) (mul_nonneg (norm_nonneg z) (norm_nonneg z)),
    mul_nonneg (norm_nonneg z) (norm_nonneg z)]

theorem qg_prod {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ) (hf : ∀ i ∈ S, QuadraticGrowth (f i)) :
    QuadraticGrowth (fun z => ∏ i ∈ S, f i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using qg_const 1
  | insert i S hi ih =>
    simp only [prod_insert hi]
    exact (hf i (mem_insert_self _ _)).mul (ih fun j hj => hf j (mem_insert_of_mem hj))

theorem norm_gamma_le_exp {w : ℂ} {c : ℝ} (hc : 0 < c) (hw : c ≤ w.re) :
    ‖Complex.Gamma w‖ ≤ 2 / c * Real.exp (2 * ‖w‖ ^ 2) := by
  have hw0 : 0 < w.re := hc.trans_le hw
  refine (norm_gamma_le hw0).trans ((real_gamma_le hw0).trans ?_)
  have h1 : w.re ^ 2 ≤ ‖w‖ ^ 2 := by
    have := Complex.abs_re_le_norm w
    rw [abs_of_pos hw0] at this
    nlinarith
  gcongr

theorem auxG_bound {D u : ℝ} (hD : 2 < D) (hu : 0 ≤ u) {n : ℕ} (β : Fin n → ℝ) {q : ℝ}
    (hq : 0 < q) : ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℂ, 3 / 8 ≤ w.re →
      ‖(q : ℂ) ^ w * Complex.Gamma (D * w + u) * ∏ j, (w + β j)‖ ≤
        Real.exp (M * (1 + ‖w‖) ^ 2) := by
  have hA : QuadraticGrowth (fun w : ℂ => (q : ℂ) ^ w * ∏ j, (w + β j)) := by
    have h1 : QuadraticGrowth (fun w : ℂ => (q : ℂ) ^ w) := by
      simpa using qg_cpow hq 1
    exact h1.mul (qg_prod _ _ fun j _ => qg_add_const _)
  obtain ⟨CA, hCA, hA⟩ := hA
  refine ⟨CA + 1 + 2 * (D + u) ^ 2, by positivity, fun w hw => ?_⟩
  have hre : 3 / 4 ≤ ((D : ℂ) * w + u).re := by
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    nlinarith
  have hG := norm_gamma_le_exp (by norm_num : (0 : ℝ) < 3 / 4) hre
  have hn : ‖(D : ℂ) * w + u‖ ≤ (D + u) * (1 + ‖w‖) := by
    have := norm_add_le ((D : ℂ) * w) (u : ℂ)
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg hu] at this
    nlinarith [norm_nonneg w]
  have hn2 : ‖(D : ℂ) * w + u‖ ^ 2 ≤ (D + u) ^ 2 * (1 + ‖w‖) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hn 2
  have he : 2 / (3 / 4 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9; norm_num at this ⊢; linarith
  have hX : (1 : ℝ) ≤ (1 + ‖w‖) ^ 2 := by nlinarith [norm_nonneg w]
  have e1 : ‖(q : ℂ) ^ w * Complex.Gamma (D * w + u) * ∏ j, (w + β j)‖ =
      ‖(q : ℂ) ^ w * ∏ j, (w + β j)‖ * ‖Complex.Gamma (D * w + u)‖ := by
    rw [norm_mul, norm_mul, norm_mul]; ring
  rw [e1]
  calc ‖(q : ℂ) ^ w * ∏ j, (w + β j)‖ * ‖Complex.Gamma (D * w + u)‖
      ≤ Real.exp (CA * (1 + ‖w‖) ^ 2) * (Real.exp 1 * Real.exp (2 * ‖(D : ℂ) * w + u‖ ^ 2)) := by
        gcongr
        · exact hA w
        · exact hG.trans (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le)
    _ = Real.exp (CA * (1 + ‖w‖) ^ 2 + 1 + 2 * ‖(D : ℂ) * w + u‖ ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        nlinarith

theorem order_of_rh {Λ G : ℂ → ℂ} {θ r C Q M : ℝ} (hθ : θ < 1 / 4) (hr0 : 0 ≤ r)
    (hQ : 0 < Q) (hM : 0 ≤ M) (hG : ∀ w : ℂ, 3 / 8 ≤ w.re → ‖G w‖ ≤ Real.exp (M * (1 + ‖w‖) ^ 2))
    (hfe : ∀ s, Λ (1 - s) = Λ s)
    (h1 : ∀ z : ℂ, |z.re| ≤ θ / 2 → ‖Λ (1 / 2 + z)‖ ≤
      Real.exp (C + r * Real.log (Q * (2 + |z.im|))) * (‖G (1 / 2 + z)‖ + ‖G (1 / 2 - conj z)‖))
    (h2 : ∀ z : ℂ, θ / 2 ≤ z.re → ‖Λ (1 / 2 + z)‖ ≤
      Real.exp (C + r * Real.log (Q * (2 + |z.im|))) * ‖G (1 / 2 + z)‖) :
    FiniteOrder Λ := by
  set N : ℝ := |C| + r * |Real.log Q| + 2 * r + 2 + 4 * M with hN
  have hN0 : 0 ≤ N := by positivity
  have key : ∀ s : ℂ, 1 / 2 ≤ s.re → ‖Λ s‖ ≤ Real.exp (N * (1 + ‖s‖) ^ 2) := by
    intro s hs
    set z := s - 1 / 2 with hz
    have hsz : s = 1 / 2 + z := by rw [hz]; ring
    have hzim : z.im = s.im := by simp [hz]
    have hzre : z.re = s.re - 1 / 2 := by simp [hz]
    have hGs := hG s (by linarith)
    have hX : 0 ≤ ‖s‖ := norm_nonneg s
    have hB : ‖Λ s‖ ≤ Real.exp (C + r * Real.log (Q * (2 + |s.im|))) *
        (2 * Real.exp (M * (2 + ‖s‖) ^ 2)) := by
      have hGs' : ‖G s‖ ≤ Real.exp (M * (2 + ‖s‖) ^ 2) :=
        hGs.trans (Real.exp_le_exp.mpr (by nlinarith))
      rcases le_or_gt (θ / 2) z.re with hc | hc
      · have := h2 z hc
        rw [← hsz, hzim] at this
        refine this.trans ?_
        gcongr
        linarith [Real.exp_pos (M * (2 + ‖s‖) ^ 2)]
      · have := h1 z (by rw [abs_le]; constructor <;> linarith)
        have e : 1 / 2 - conj z = 1 - conj s := by
          rw [hz, map_sub, map_div₀, map_one, map_ofNat]; ring
        rw [← hsz, hzim, e] at this
        refine this.trans ?_
        have hre' : 3 / 8 ≤ (1 - conj s).re := by simp; linarith
        have hn' : ‖1 - conj s‖ ≤ 1 + ‖s‖ := by
          refine (norm_sub_le _ _).trans ?_
          simp
        have hG2 : ‖G (1 - conj s)‖ ≤ Real.exp (M * (2 + ‖s‖) ^ 2) :=
          (hG _ hre').trans (Real.exp_le_exp.mpr (by
            have := pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖1 - conj s‖ ≤ 2 + ‖s‖) 2
            nlinarith))
        gcongr
        linarith
    have hlog : Real.log (Q * (2 + |s.im|)) ≤ |Real.log Q| + 1 + ‖s‖ := by
      rw [Real.log_mul hQ.ne' (by positivity)]
      have h3 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 + |s.im|)
      have h4 := Complex.abs_im_le_norm s
      have h5 := le_abs_self (Real.log Q)
      linarith
    have hrl : r * Real.log (Q * (2 + |s.im|)) ≤ r * (|Real.log Q| + 1 + ‖s‖) :=
      mul_le_mul_of_nonneg_left hlog hr0
    have h2le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    refine hB.trans ?_
    calc Real.exp (C + r * Real.log (Q * (2 + |s.im|))) * (2 * Real.exp (M * (2 + ‖s‖) ^ 2))
        ≤ Real.exp (|C| + r * (|Real.log Q| + 1 + ‖s‖)) *
            (Real.exp 1 * Real.exp (M * (2 + ‖s‖) ^ 2)) := by
          gcongr
          linarith [le_abs_self C]
      _ = Real.exp (|C| + r * |Real.log Q| + r + 1 + r * ‖s‖ + M * (2 + ‖s‖) ^ 2) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          rw [hN]
          have hrq : 0 ≤ r * |Real.log Q| := mul_nonneg hr0 (abs_nonneg _)
          nlinarith [abs_nonneg C, mul_nonneg hrq hX, mul_nonneg hrq (mul_nonneg hX hX),
            mul_nonneg hr0 hX, mul_nonneg hr0 (mul_nonneg hX hX), mul_nonneg hM hX, mul_nonneg hX hX,
            mul_nonneg hM (mul_nonneg hX hX), mul_nonneg (abs_nonneg C) hX,
            mul_nonneg (abs_nonneg (Real.log Q)) hX, mul_nonneg (abs_nonneg C) (mul_nonneg hX hX),
            mul_nonneg (abs_nonneg (Real.log Q)) (mul_nonneg hX hX)]
  refine ⟨4 * N + 1, by positivity, 2, fun s => ?_⟩
  have hX : 0 ≤ ‖s‖ := norm_nonneg s
  rcases le_or_gt (1 / 2) s.re with hs | hs
  · refine (key s hs).trans (Real.exp_le_exp.mpr ?_)
    nlinarith [mul_nonneg hN0 (mul_nonneg hX hX)]
  · rw [← hfe s]
    have h1s : 1 / 2 ≤ (1 - s).re := by simp; linarith
    refine (key _ h1s).trans (Real.exp_le_exp.mpr ?_)
    have hn : ‖1 - s‖ ≤ 1 + ‖s‖ := (norm_sub_le _ _).trans (by simp)
    have := pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖1 - s‖ ≤ 2 + ‖s‖) 2
    nlinarith [mul_nonneg hN0 (mul_nonneg hX hX), mul_nonneg hN0 hX]

theorem aux_of_data {D u : ℝ} (hD : 2 < D) (hu : 0 ≤ u) {n : ℕ} (β : Fin n → ℝ)
    (P : Reflection.Params) {CH : ℝ} (hCH : 0 ≤ CH)
    (K : Reflection.Kernel chars0 (3 / 4 - P.θ) CH) {Q : ℝ} (hQ : 0 < Q)
    (Γ : Reflection.GammaData P chars0)
    (hG : ∀ s, Γ.G () s = ((Q * π ^ (-D) : ℝ) : ℂ) ^ s * Complex.Gamma (D * s + u) *
      ∏ j, (s + β j))
    (hω : Γ.ω () = 1) (hℓ : ∀ t, Γ.ℓ () t = Real.log (Q * (2 + |t|)))
    (hη : Γ.η ≤ Reflection.etastar P CH) (hl : ∀ t, Reflection.lstar P 0 ≤ Γ.ℓ () t) :
    Nonempty (AuxProduct D u β Q) := by
  obtain ⟨-, H⟩ := Reflection.prop_rh P CH 0 hCH le_rfl P.ts_pos.le (by norm_num)
  obtain ⟨tp, htp, Λ, hΛ⟩ := H chars0 Γ (powLocal P) K (fun _ => 0) (fun p => by simp)
    (fun _ t => hl t) hη
  obtain ⟨hser, hent, hfe, hconj, hzero, -, hb1, hb2⟩ := hΛ ()
  set t : ℕ → ℝ := fun m => if h : m.Prime then tp ⟨m, h⟩ else 0 with ht
  have htp' : ∀ p : Nat.Primes, t p = tp p := fun p => by
    simp only [ht, dite_eq_left p.prop]
    rfl
  have hfe' : ∀ s, Λ () (1 - s) = Λ () s := fun s => by
    have := hfe (1 - s)
    rw [hω, one_mul, sub_sub_cancel] at this
    exact this
  have hq : 0 < Q * π ^ (-D) := mul_pos hQ (Real.rpow_pos_of_pos Real.pi_pos _)
  obtain ⟨M, hM, hGb⟩ := auxG_bound hD hu β hq
  refine ⟨⟨t, Λ (), hQ, ?_, ?_, hent, ?_, ?_, hfe', ?_, hzero⟩⟩
  · intro p hp
    have := htp ⟨p, hp⟩
    simp only [ht, dite_eq_left hp]
    linarith [this.1.trans this.2, P.ts_le]
  · have hσ : 1 < 3 / 2 - P.θ := by linarith [P.θ_lt]
    refine ((Reflection.summable_log_rpow hσ).mul_left (2 / Real.pi * Γ.η)).of_nonneg_of_le
      (fun p => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) fun p => ?_
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr p.prop.pos
    rw [htp', div_le_iff₀ hp0]
    refine (htp p).1.trans (le_of_eq ?_)
    have e : (p : ℝ) ^ (P.θ - 1 / 2) = (p : ℝ) ^ (-(3 / 2 - P.θ)) * p := by
      rw [← Real.rpow_add_one hp0.ne']; ring_nf
    rw [e]; ring
  · refine order_of_rh (Λ := Λ ()) (G := Γ.G ()) (θ := P.θ) (r := P.r)
      (C := Reflection.Cth P.θ) (Q := Q) (M := M) P.θ_lt P.r_pos.le hQ hM (fun w hw => by rw [hG]; exact hGb w hw) hfe'
      (fun z hz => by rw [← hℓ]; exact hb1 z hz) (fun z hz => by rw [← hℓ]; exact hb2 z hz)
  · intro s hs
    have hs' : 1 / 2 + P.θ < s.re := by linarith [P.θ_lt]
    obtain ⟨hsum, Fs, hprod, hΛs⟩ := hser s hs'
    rw [hΛs, hG]
    congr 1
    set f : Nat.Primes × ℕ → ℂ := fun x =>
      (((tp x.1 + 0) ^ (x.2 + 1) : ℝ) : ℂ) * (1 * (x.1 : ℂ) ^ (-s)) ^ (x.2 + 1) /
        ((x.2 : ℂ) + 1) with hf
    have hfs : Summable f := Summable.of_norm hsum
    have h1 : HasSum (fun p : Nat.Primes => ∑' k, f (p, k)) (∑' x, f x) :=
      hfs.hasSum.prod_fiberwise fun p => (hfs.prod_factor p).hasSum
    have h2 := h1.cexp
    have hF : Fs = Complex.exp (∑' x, f x) := hprod.unique h2
    rw [hF, cmult_lseries_exp (fun p hp => by
      simp only [ht, dite_eq_left hp, Complex.norm_real, Real.norm_eq_abs]
      have := htp ⟨p, hp⟩
      linarith [this.1.trans this.2, P.ts_le]) hs, hfs.tsum_prod]
    congr 1
    refine tsum_congr fun p => tsum_congr fun k => ?_
    rw [hf, htp']
    have e : -(((k : ℂ) + 1) * s) = ((k + 1 : ℕ) : ℂ) * -s := by push_cast; ring
    rw [e, Complex.cpow_nat_mul]
    push_cast
    ring
  · intro s
    have := hconj (conj s)
    rw [Complex.conj_conj] at this
    exact this

theorem aux_exists {D u : ℝ} (hD : 2 < D) (hu : 0 ≤ u) {n : ℕ} (β : Fin n → ℝ)
    (hβ : ∀ j, 0 < β j) : ∀ᶠ Q in atTop, Nonempty (AuxProduct D u β Q) := by
  set r : ℝ := min (1 / 8) ((D - 2) / 2) with hr
  have hr0 : 0 < r := lt_min (by norm_num) (by linarith)
  have hr1 : r ≤ 1 / 8 := min_le_left _ _
  have hr2 : r ≤ (D - 2) / 2 := min_le_right _ _
  have hDr : 2 < D - r := by linarith
  set a : ℝ := 1 / (2 * (D - r)) with ha
  have ha0 : 0 < a := div_pos one_pos (by linarith)
  have ha1 : a * (2 * (D - r)) = 1 := by
    rw [ha]; field_simp
  have ha2 : a < 1 / 4 := by
    rw [ha, div_lt_iff₀ (by linarith)]; linarith
  let P : Reflection.Params := ⟨(a + 1 / 4) / 2, r, 1, 1, by linarith, by linarith, hr0, one_pos,
    le_rfl, le_rfl⟩
  have hb : 1 < 2 * P.θ * (D - P.r) := by
    show 1 < 2 * ((a + 1 / 4) / 2) * (D - r)
    nlinarith
  obtain ⟨CH, hCH, ⟨K⟩⟩ := Reflection.kernel_zeta (X := chars0) (fun _ _ => rfl) (fun _ => rfl)
    (σ₀ := 3 / 4 - P.θ) (by show (1 : ℝ) / 2 < 3 / 4 - (a + 1 / 4) / 2; linarith)
  filter_upwards [Reflection.twdata_b P hr1 (by linarith) hu β hβ hb (X := chars0) (fun _ => rfl)
    (Reflection.etastar_pos P hCH) (Reflection.lstar P 0), eventually_gt_atTop 0] with Q hQ hQ0
  obtain ⟨Γ, hG, hω, hℓ, hl, hη⟩ := hQ
  exact aux_of_data hD hu β P hCH K hQ0 Γ hG hω hℓ hη hl

end Selberg
