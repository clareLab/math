module

public import SelbergDefinitions.Interpolation.KernelFull
public import SelbergOrthogonality.Interpolation.KernelSum1
public import SelbergOrthogonality.Recovery.Kernel
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section

noncomputable section

open Filter Finset Real MeasureTheory
open scoped Topology

namespace Selberg.Interpolation

theorem kernelB_pos {d L : ℕ} (hL : 1 ≤ L) (k : ℕ) : 0 < kernelB d L k := by
  have hT := dyadT_nonneg k
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  unfold kernelB
  refine div_pos (lt_min (by linarith) (mul_pos (by linarith) (rpow_pos_of_pos (by linarith) _)))
    (mul_pos (rpow_pos_of_pos (by linarith) _) (rpow_pos_of_pos (by linarith) _))

def pieceFamily (d L e : ℕ) : KernelFamily where
  ϖ := constructionVarpi
  K := fun k => kernelPiece d L e k
  K₁ := fun k => (vDeriv^[1]) (kernelPiece d L e k)
  K₂ := fun k => (vDeriv^[2]) (kernelPiece d L e k)
  T := fun k => 1 + dyadT k
  B := fun k => kernelB d L k
  c := fun k => kernelC d L k
  dK := fun k v hv => by
    have h := kernelPiece_vDeriv_hasDerivAt d L e k 0 hv
    refine h.congr_deriv ?_
    have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
    exact (mul_div_cancel_left₀ _ hv0).symm
  dK₁ := fun k v hv => by
    have h := kernelPiece_vDeriv_hasDerivAt d L e k 1 hv
    refine h.congr_deriv ?_
    have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
    exact (mul_div_cancel_left₀ _ hv0).symm

theorem pieceFamily_good {d : ℕ} (hd : 5 ≤ d) :
    ∃ Cb K₀ : ℝ, ∀ L e : ℕ, 1 ≤ L → e ≤ 1 → (pieceFamily d L e).Good Cb K₀ := by
  obtain ⟨C1, h1⟩ := kernelPiece_bound hd 1
  obtain ⟨C2, h2⟩ := kernelPiece_bound hd 2
  obtain ⟨K₀, hdec⟩ := kernelPiece_decay d
  obtain ⟨D1, hd1⟩ := hdec 1 14
  obtain ⟨D2, hd2⟩ := hdec 2 14
  set Cb : ℝ := |C1| + |C2| + |D1| + |D2| + 1 with hCb
  have hC1 : C1 ≤ Cb := by linarith [le_abs_self C1, abs_nonneg C2, abs_nonneg D1, abs_nonneg D2]
  have hC2 : C2 ≤ Cb := by linarith [le_abs_self C2, abs_nonneg C1, abs_nonneg D1, abs_nonneg D2]
  have hD1 : D1 ≤ Cb := by linarith [le_abs_self D1, abs_nonneg C1, abs_nonneg C2, abs_nonneg D2]
  have hD2 : D2 ≤ Cb := by linarith [le_abs_self D2, abs_nonneg C1, abs_nonneg C2, abs_nonneg D1]
  refine ⟨Cb, max K₀ 0, fun L e hL he => ?_⟩
  have hT : ∀ k, 1 ≤ 1 + dyadT k := fun k => by linarith [dyadT_nonneg k]
  have e14 : (-((14 : ℕ) : ℝ)) = (-14 : ℝ) := by norm_num
  exact {
    ϖ_nonneg := by show (0 : ℝ) ≤ constructionVarpi; norm_num [constructionVarpi]
    ϖ_le := by show constructionVarpi ≤ 1; norm_num [constructionVarpi]
    Cb_pos := by positivity
    K₀_nonneg := le_max_right _ _
    one_le_T := hT
    T_ge := fun k => by
      have := dyadT_lower k
      show (2 : ℝ) ^ k ≤ 2 * (1 + dyadT k)
      linarith
    B_pos := fun k => kernelB_pos hL k
    bound := fun k v hv => by
      have hB := kernelB_pos (d := d) hL k
      have hTk := hT k
      have hv' : 0 < v ^ (-constructionVarpi) := by positivity
      refine ⟨(h1 L e hL he k v hv).trans ?_, (h2 L e hL he k v hv).trans ?_⟩
      · show C1 * v ^ (-constructionVarpi) * (1 + dyadT k) ^ 1 * kernelB d L k ≤
          Cb * v ^ (-constructionVarpi) * (1 + dyadT k) * kernelB d L k
        rw [pow_one]
        gcongr
      · show C2 * v ^ (-constructionVarpi) * (1 + dyadT k) ^ 2 * kernelB d L k ≤
          Cb * v ^ (-constructionVarpi) * (1 + dyadT k) ^ 2 * kernelB d L k
        gcongr
    decay := fun k v hv hK => by
      have hK' : K₀ ≤ |log v - kernelC d L k| := (le_max_left _ _).trans hK
      have hB := kernelB_pos (d := d) hL k
      have hTk := hT k
      have hv' : 0 < v ^ (-constructionVarpi) := by positivity
      have hX : 0 ≤ ((1 + dyadT k) * |log v - kernelC d L k|) ^ (-14 : ℝ) :=
        rpow_nonneg (mul_nonneg (by linarith) (abs_nonneg _)) _
      have hp1 : (1 + dyadT k) ^ (((1 : ℕ) : ℝ) + 3 / 2) ≤ (1 + dyadT k) ^ 4 := by
        rw [← rpow_natCast]; exact rpow_le_rpow_of_exponent_le hTk (by norm_num)
      have hp2 : (1 + dyadT k) ^ (((2 : ℕ) : ℝ) + 3 / 2) ≤ (1 + dyadT k) ^ 4 := by
        rw [← rpow_natCast]; exact rpow_le_rpow_of_exponent_le hTk (by norm_num)
      have hq1 := hd1 L e hL he k v hv hK'
      have hq2 := hd2 L e hL he k v hv hK'
      rw [e14] at hq1 hq2
      have hpos1 : 0 ≤ (1 + dyadT k) ^ (((1 : ℕ) : ℝ) + 3 / 2) := by positivity
      have hpos2 : 0 ≤ (1 + dyadT k) ^ (((2 : ℕ) : ℝ) + 3 / 2) := by positivity
      refine ⟨hq1.trans ?_, hq2.trans ?_⟩
      · show D1 * v ^ (-constructionVarpi) * (1 + dyadT k) ^ (((1 : ℕ) : ℝ) + 3 / 2) * kernelB d L k *
            ((1 + dyadT k) * |log v - kernelC d L k|) ^ (-14 : ℝ) ≤
          Cb * v ^ (-constructionVarpi) * (1 + dyadT k) ^ 4 * kernelB d L k *
            ((1 + dyadT k) * |log v - kernelC d L k|) ^ (-14 : ℝ)
        gcongr
      · show D2 * v ^ (-constructionVarpi) * (1 + dyadT k) ^ (((2 : ℕ) : ℝ) + 3 / 2) * kernelB d L k *
            ((1 + dyadT k) * |log v - kernelC d L k|) ^ (-14 : ℝ) ≤
          Cb * v ^ (-constructionVarpi) * (1 + dyadT k) ^ 4 * kernelB d L k *
            ((1 + dyadT k) * |log v - kernelC d L k|) ^ (-14 : ℝ)
        gcongr }

theorem kernelB_summable {d : ℕ} (hd : 5 ≤ d) {L : ℕ} (hL : 1 ≤ L) : Summable (fun k => kernelB d L k) := by
  obtain ⟨Cs, hCs⟩ := kernelB_sum hd
  obtain ⟨hs, -⟩ := hCs L hL 1 one_pos le_rfl
  refine hs.of_nonneg_of_le (fun k => kernelB_nonneg d L k) (fun k => ?_)
  have hT : 1 ≤ 1 + dyadT k := by linarith [dyadT_nonneg k]
  have hB := kernelB_nonneg d L k
  have h1 : 1 ≤ (1 + dyadT k) ^ constructionEps d := one_le_rpow hT (recEps1_pos hd).le
  have h2 : 1 ≤ min ((1 * (1 + dyadT k)) ^ 2) (1 * (1 + dyadT k)) := by
    rw [one_mul]; exact le_min (one_le_pow₀ hT) hT
  calc kernelB d L k = 1 * kernelB d L k * 1 := by ring
    _ ≤ _ := by gcongr

theorem sec1_hasSum (F : KernelFamily) {g : ℝ → ℂ}
    (hg : ∀ v, 0 < v → HasSum (fun k => F.K k v) (g v))
    {X H y x m : ℝ} (hX : 0 < X) (hx : X ≤ x) (hy : 0 < y) (hm : 0 < m)
    (hd : HasSum (fun k => F.K₁ k (m * y * X) / X) (deriv (fun z => g (m * y * z)) X)) :
    HasSum (fun k => F.sec1 k X H y x m) (taylorK g X y x m) := by
  have hmy : 0 < m * y := mul_pos hm hy
  exact ((hg _ (mul_pos hmy (hX.trans_le hx))).sub (hg _ (mul_pos hmy hX))).sub
    (hd.const_smul _)

theorem del2_hasSum (F : KernelFamily) {g : ℝ → ℂ} (hg : ∀ v, 0 < v → HasSum (fun k => F.K k v) (g v))
    {b : ℕ → ℝ} (hb : Summable b) {Bs y m : ℝ} (hBs : 0 ≤ Bs) (hy : 0 < y) (hm : 0 < m)
    (hdom : ∀ k, ∀ z ∈ Set.Icc (0 : ℝ) 1, ‖F.K k (y * (m + Bs * z))‖ ≤ b k) :
    HasSum (fun k => F.del2 k Bs y m) (delK g Bs y m) := by
  have hpos : ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 < y * (m + Bs * z) := fun z hz =>
    mul_pos hy (by nlinarith [hz.1])
  have hint : ∀ k, Integrable (fun z => (kap z : ℂ) * F.K k (y * (m + Bs * z)))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) := fun k => F.del2_integrable hBs hy hm
  have hnorm : ∀ k, ∫ z in Set.Icc (0 : ℝ) 1, ‖(kap z : ℂ) * F.K k (y * (m + Bs * z))‖ ≤ 9 * b k := by
    intro k
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc (0 : ℝ) 1)
      (f := fun z => ‖(kap z : ℂ) * F.K k (y * (m + Bs * z))‖) (C := 9 * b k) (by simp)
      (fun z hz => by
        rw [norm_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (abs_kap_le z) (hdom k z hz) (norm_nonneg _) (by norm_num))
    have hv : volume.real (Set.Icc (0 : ℝ) 1) = 1 := by simp [Measure.real]
    rw [hv, mul_one] at h
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans h)
  have hsum : Summable (fun k => ∫ z in Set.Icc (0 : ℝ) 1, ‖(kap z : ℂ) * F.K k (y * (m + Bs * z))‖) :=
    (hb.mul_left 9).of_nonneg_of_le (fun k => integral_nonneg (fun _ => norm_nonneg _)) hnorm
  have hI := hasSum_integral_of_summable_integral_norm hint hsum
  have heq : (∫ z in Set.Icc (0 : ℝ) 1, ∑' k, (kap z : ℂ) * F.K k (y * (m + Bs * z))) =
      ∫ z in Set.Icc (0 : ℝ) 1, (kap z : ℂ) * g (y * (m + Bs * z)) := by
    refine setIntegral_congr_fun measurableSet_Icc (fun z hz => ?_)
    rw [tsum_mul_left, (hg _ (hpos z hz)).tsum_eq]
  rw [heq] at hI
  exact hI.sub (hg _ (mul_pos hy hm))

theorem sum_pieces {f : ℕ → ℂ} {a : ℂ} (hf : HasSum f a) {g : ℕ → ℝ} (hg : Summable g) {Cc S : ℝ}
    (htot : ∑' k, g k ≤ S) (hC : 0 ≤ Cc) (h : ∀ k, ‖f k‖ ≤ Cc * g k) : ‖a‖ ≤ Cc * S := by
  refine (hf.norm_le_of_bounded (hg.mul_left Cc).hasSum h).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left htot hC

theorem recKernel_pieces {d : ℕ} (hd : 5 ≤ d) {L : ℕ} (hL : 1 ≤ L) (e : ℕ) :
    ∀ v, 0 < v → HasSum (fun k => (pieceFamily d L e).K k v) ((recKernel d L e v : ℝ) : ℂ) :=
  fun _ hv => recKernel_hasSum (by omega) hL e hv

theorem recKernel_pieces_deriv {d : ℕ} (hd : 5 ≤ d) {L : ℕ} (hL : 1 ≤ L) {e : ℕ}
    (he : e ≤ 1) {m y X : ℝ} (hm : 0 < m) (hy : 0 < y) (hX : 0 < X) :
    HasSum (fun k => (pieceFamily d L e).K₁ k (m * y * X) / X)
      (deriv (fun z => ((recKernel d L e (m * y * z) : ℝ) : ℂ)) X) := by
  obtain ⟨Cb, K₀, hF⟩ := pieceFamily_good hd
  have hg := hF L e hL he
  obtain ⟨C, hC⟩ := kernelB_sum hd
  obtain ⟨hsum, -⟩ := hC L hL 1 one_pos le_rfl
  have hs : Summable (fun k => (pieceFamily d L e).T k * (pieceFamily d L e).B k) := by
    refine hsum.of_nonneg_of_le (fun k => by
      have := hg.one_le_T k; have := hg.B_pos k; positivity) (fun k => ?_)
    have hT : 1 ≤ 1 + dyadT k := hg.one_le_T k
    have hB := kernelB_nonneg d L k
    have hpow := one_le_rpow hT (recEps1_pos hd).le
    change (1 + dyadT k) * kernelB d L k ≤ _
    rw [one_mul, min_eq_right (by nlinarith)]
    calc _ = 1 * kernelB d L k * (1 + dyadT k) := by ring
      _ ≤ _ := by gcongr
  let F := pieceFamily d L e
  let a := X / 2
  have ha : 0 < a := half_pos hX
  have hmy : 0 < m * y := mul_pos hm hy
  let B : ℕ → ℝ := fun k => (Cb * (m * y * a) ^ (-F.ϖ) / a) * (F.T k * F.B k)
  have hB : Summable B := hs.mul_left _
  have hb (k : ℕ) (z : ℝ) (hz : z ∈ Set.Ioi a) :
      ‖F.K₁ k (m * y * z) / (z : ℂ)‖ ≤ B k := by
    have hz₀ := ha.trans hz
    have hbound := (hg.inB (k := k) (by positivity : 0 < m * y * a)
      (mul_le_mul_of_nonneg_left hz.le hmy.le)).1
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hz₀.le]
    calc ‖F.K₁ k (m * y * z)‖ / z ≤
        Cb * (m * y * a) ^ (-F.ϖ) * F.B k * F.T k / z :=
          div_le_div_of_nonneg_right hbound hz₀.le
      _ ≤ Cb * (m * y * a) ^ (-F.ϖ) * F.B k * F.T k / a := by
          apply div_le_div_of_nonneg_left _ ha hz.le
          have := hg.Cb_pos; have := hg.B_pos k; have := hg.one_le_T k
          positivity
      _ = B k := by dsimp [B]; ring
  have hXa : X ∈ Set.Ioi a := by change a < X; dsimp [a]; linarith
  have hD := hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ) (g := fun k z => F.K k (m * y * z))
    (g' := fun k z => F.K₁ k (m * y * z) / (z : ℂ)) hB isOpen_Ioi (convex_Ioi a).isPreconnected
    (fun k z hz => KernelFamily.hasDerivAt_mul hmy (ha.trans hz)) hb hXa
    (recKernel_pieces hd hL e _ (mul_pos hmy hX)).summable hXa
  have heq : (fun z => ∑' k, F.K k (m * y * z)) =ᶠ[𝓝 X]
      fun z => ((recKernel d L e (m * y * z) : ℝ) : ℂ) := by
    filter_upwards [Ioi_mem_nhds hX] with z hz
    exact (recKernel_pieces hd hL e _ (mul_pos hmy hz)).tsum_eq
  have hder := (hD.congr_of_eventuallyEq heq.symm).deriv
  rw [hder]
  exact (Summable.of_norm_bounded hB (fun k => hb k X hXa)).hasSum

theorem ksum2_full {d : ℕ} (hd : 5 ≤ d) {ι : Type} [Fintype ι] {C₀ : ℝ} (hC₀ : 0 < C₀) (Bs : ℕ → ℝ)
    (hBs : ∀ M : ℕ, 1 ≤ M → 1 ≤ Bs M ∧ Bs M ≤ M) {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ A₀ : ι → ℕ → ℂ, (∀ i n, 0 < n → ‖A₀ i n‖ ≤ C₀ * (n : ℝ) ^ (3 * constructionEps d / 8)) →
      ∀ L e : ℕ, 1 ≤ L → e ≤ 1 →
      ∃ (I : Type) (P : SignCylinderProblem I), ∑' j, P.bound j ≤ β ∧
        ∀ ε, P.Satisfied ε → ∀ i μ (y : ℝ), 0 < y →
          ‖∑ m ∈ Ico (2 ^ μ : ℕ) (2 * 2 ^ μ), (signedKernel ε m • A₀ i m) *
              delK (fun v => ((recKernel d L e v : ℝ) : ℂ)) (Bs (2 ^ μ)) y m‖ ≤
            C * ((2 : ℝ) ^ μ) ^ (1 / 2 + constructionEps d) * ((2 : ℝ) ^ μ * y) ^ (-constructionVarpi) *
              (Bs (2 ^ μ) / 2 ^ μ) ^ (199 / 100 : ℝ) := by
  have hε := recEps1_pos hd
  have hε' : constructionEps d ≤ 1 := (recEps1_le hd).trans (by norm_num)
  obtain ⟨Cb, K₀, hgood⟩ := pieceFamily_good hd
  obtain ⟨Cs, hCs⟩ := kernelB_sum hd
  obtain ⟨C0, h0⟩ := kernelPiece_bound hd 0
  have hK₀ : 0 ≤ K₀ := (hgood 1 0 le_rfl (by norm_num)).K₀_nonneg
  have hCb : 0 < Cb := (hgood 1 0 le_rfl (by norm_num)).Cb_pos
  obtain ⟨C, hC, hprob⟩ := ksum2_problem (ι := ι) hε hε' hC₀ hCb hK₀ Bs hBs hβ
  refine ⟨C * (|Cs| + 1), by positivity, fun A₀ hA₀ L e hL he => ?_⟩
  have hF := hgood L e hL he
  obtain ⟨I, P, hPb, hP⟩ := hprob A₀ hA₀ (pieceFamily d L e) hF
  refine ⟨I, P, hPb, fun ε hε i μ y hy => ?_⟩
  set M : ℝ := (2 : ℝ) ^ μ with hM
  have hM1 : 1 ≤ M := one_le_pow₀ (by norm_num)
  have hM0 : 0 < M := by linarith
  have hMr : ((2 ^ μ : ℕ) : ℝ) = M := by push_cast; rfl
  have hBμ := hBs (2 ^ μ) Nat.one_le_two_pow
  rw [hMr] at hBμ
  set l := Bs (2 ^ μ) / M with hl
  have hl0 : 0 < l := by have := hBμ.1; positivity
  have hl1 : l ≤ 1 := (div_le_one hM0).mpr hBμ.2
  obtain ⟨hsum, htot⟩ := hCs L hL l hl0 hl1
  have hmpos : ∀ m ∈ Ico (2 ^ μ : ℕ) (2 * 2 ^ μ), (0 : ℝ) < m := fun m hm => by
    have := (mem_Ico.mp hm).1
    have : 0 < m := (Nat.pos_of_ne_zero (by positivity)).trans_le this
    exact_mod_cast this
  have hBsum := kernelB_summable hd hL
  have hterm : ∀ m ∈ Ico (2 ^ μ : ℕ) (2 * 2 ^ μ), HasSum
      (fun k => (signedKernel ε m • A₀ i m) * (pieceFamily d L e).del2 k (Bs (2 ^ μ)) y m)
      ((signedKernel ε m • A₀ i m) * delK (fun v => ((recKernel d L e v : ℝ) : ℂ)) (Bs (2 ^ μ)) y m) := by
    intro m hm
    have hm0 := hmpos m hm
    refine HasSum.mul_left _ (del2_hasSum _ (recKernel_pieces hd hL e)
      (hBsum.mul_left (|C0| * (y * m) ^ (-constructionVarpi))) (by linarith [hBμ.1]) hy hm0 (fun k z hz => ?_))
    have hv : 0 < y * (m + Bs (2 ^ μ) * z) := mul_pos hy (by nlinarith [hz.1, hBμ.1])
    have hvle : y * m ≤ y * (m + Bs (2 ^ μ) * z) := by
      have h3 : 0 ≤ y * (Bs (2 ^ μ) * z) := mul_nonneg hy.le (mul_nonneg (by linarith [hBμ.1]) hz.1)
      rw [mul_add]; linarith
    have h := h0 L e hL he k _ hv
    have hB := kernelB_nonneg d L k
    have hr : (y * (m + Bs (2 ^ μ) * z)) ^ (-constructionVarpi) ≤ (y * m) ^ (-constructionVarpi) :=
      rpow_le_rpow_of_nonpos (mul_pos hy hm0) hvle (by norm_num [constructionVarpi])
    show ‖kernelPiece d L e k (y * (m + Bs (2 ^ μ) * z))‖ ≤ |C0| * (y * m) ^ (-constructionVarpi) * kernelB d L k
    calc ‖kernelPiece d L e k (y * (m + Bs (2 ^ μ) * z))‖ ≤
        C0 * (y * (m + Bs (2 ^ μ) * z)) ^ (-constructionVarpi) * (1 + dyadT k) ^ 0 * kernelB d L k := h
      _ ≤ |C0| * (y * m) ^ (-constructionVarpi) * kernelB d L k := by
          rw [pow_zero, mul_one]
          gcongr
          exact le_abs_self C0
  have hall := hasSum_sum hterm
  have hCc : 0 ≤ C * M ^ constructionEps d * √M * (M * y) ^ (-constructionVarpi) := by positivity
  have hk : ∀ k, ‖∑ m ∈ Ico (2 ^ μ : ℕ) (2 * 2 ^ μ), (signedKernel ε m • A₀ i m) *
      (pieceFamily d L e).del2 k (Bs (2 ^ μ)) y m‖ ≤ (C * M ^ constructionEps d * √M * (M * y) ^ (-constructionVarpi)) *
        ((1 + dyadT k) ^ constructionEps d * kernelB d L k * min ((l * (1 + dyadT k)) ^ 2) (l * (1 + dyadT k))) := by
    intro k
    refine (hP ε hε i μ k y hy).trans (le_of_eq ?_)
    show C * (M * (1 + dyadT k)) ^ constructionEps d * √M * (M * y) ^ (-constructionVarpi) * kernelB d L k *
      min ((Bs (2 ^ μ) / M * (1 + dyadT k)) ^ 2) (Bs (2 ^ μ) / M * (1 + dyadT k)) = _
    rw [mul_rpow hM0.le (by linarith [dyadT_nonneg k])]
    ring
  refine (sum_pieces hall hsum htot hCc hk).trans ?_
  have e : M ^ (1 / 2 + constructionEps d) = M ^ constructionEps d * √M := by
    rw [rpow_add hM0, sqrt_eq_rpow, mul_comm]
  rw [e]
  have hlp : 0 ≤ l ^ (199 / 100 : ℝ) := by positivity
  calc C * M ^ constructionEps d * √M * (M * y) ^ (-constructionVarpi) * (Cs * l ^ (199 / 100 : ℝ)) ≤
      C * M ^ constructionEps d * √M * (M * y) ^ (-constructionVarpi) * ((|Cs| + 1) * l ^ (199 / 100 : ℝ)) := by
        gcongr
        linarith [le_abs_self Cs]
    _ = _ := by ring

theorem ksum1_full {d : ℕ} (hd : 5 ≤ d) {ι : Type} [Fintype ι] {C₀ : ℝ} (hC₀ : 0 < C₀) {Cp : ℝ}
    (hCp : 0 < Cp) {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ A₀ : ι → ℕ → ℂ, (∀ i n, 0 < n → ‖A₀ i n‖ ≤ C₀ * (n : ℝ) ^ (3 * constructionEps d / 8)) →
      ∀ L e : ℕ, 1 ≤ L → e ≤ 1 → ∀ (Pa : ℕ → ℝ) (cnt : ℕ → ℕ) (X H : ℕ → ℕ → ℝ),
      (∀ a, (2 : ℝ) ^ a ≤ Pa a) → (∀ a, (cnt a : ℝ) ≤ Cp * Pa a) →
      (∀ a j, j < cnt a → Pa a ≤ X a j ∧ 1 ≤ H a j ∧ H a j ≤ X a j) →
      ∃ (I : Type) (P : SignCylinderProblem I), ∑' j, P.bound j ≤ β ∧
        ∀ ε, P.Satisfied ε → ∀ i μ a j, j < cnt a → ∀ y x : ℝ, 0 < y →
          x ∈ Set.Icc (X a j) (X a j + H a j) →
          ‖∑ m ∈ Ico (2 ^ μ : ℕ) (2 * 2 ^ μ), (signedKernel ε m • A₀ i m) *
              taylorK (fun v => ((recKernel d L e v : ℝ) : ℂ)) (X a j) y x m‖ ≤
            C * ((2 : ℝ) ^ μ * X a j) ^ constructionEps d * √((2 : ℝ) ^ μ) *
              ((2 : ℝ) ^ μ * X a j * y) ^ (-constructionVarpi) * (H a j / X a j) ^ (199 / 100 : ℝ) := by
  have hε := recEps1_pos hd
  have hε' : constructionEps d ≤ 1 := (recEps1_le hd).trans (by norm_num)
  obtain ⟨Cb, K₀, hgood⟩ := pieceFamily_good hd
  obtain ⟨Cs, hCs⟩ := kernelB_sum hd
  have hK₀ : 0 ≤ K₀ := (hgood 1 0 le_rfl (by norm_num)).K₀_nonneg
  have hCb : 0 < Cb := (hgood 1 0 le_rfl (by norm_num)).Cb_pos
  obtain ⟨C, hC, hprob⟩ := ksum1_problem (ι := ι) hε hε' hC₀ hCb hK₀ hCp hβ
  refine ⟨C * (|Cs| + 1), by positivity, fun A₀ hA₀ L e hL he Pa cnt X H hPa hcnt hXH => ?_⟩
  have hF := hgood L e hL he
  obtain ⟨I, P, hPb, hP⟩ := hprob A₀ hA₀ (pieceFamily d L e) hF Pa cnt X H hPa hcnt hXH
  refine ⟨I, P, hPb, fun ε hε i μ a j hj y x hy hx => ?_⟩
  set M : ℝ := (2 : ℝ) ^ μ with hM
  have hM1 : 1 ≤ M := one_le_pow₀ (by norm_num)
  have hM0 : 0 < M := by linarith
  obtain ⟨hPX, hH1, hHX⟩ := hXH a j hj
  have hX1 : 1 ≤ X a j := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans ((hPa a).trans hPX)
  have hX0 : 0 < X a j := by linarith
  set l := H a j / X a j with hl
  have hl0 : 0 < l := by positivity
  have hl1 : l ≤ 1 := (div_le_one hX0).mpr hHX
  obtain ⟨hsum, htot⟩ := hCs L hL l hl0 hl1
  have hmpos : ∀ m ∈ Ico (2 ^ μ : ℕ) (2 * 2 ^ μ), (0 : ℝ) < m := fun m hm => by
    have := (mem_Ico.mp hm).1
    have : 0 < m := (Nat.pos_of_ne_zero (by positivity)).trans_le this
    exact_mod_cast this
  have hterm : ∀ m ∈ Ico (2 ^ μ : ℕ) (2 * 2 ^ μ), HasSum
      (fun k => (signedKernel ε m • A₀ i m) * (pieceFamily d L e).sec1 k (X a j) (H a j) y x m)
      ((signedKernel ε m • A₀ i m) * taylorK (fun v => ((recKernel d L e v : ℝ) : ℂ)) (X a j) y x m) :=
    fun m hm => HasSum.mul_left _ (sec1_hasSum _ (recKernel_pieces hd hL e) hX0 hx.1 hy
      (hmpos m hm) (recKernel_pieces_deriv hd hL he (hmpos m hm) hy hX0))
  have hall := hasSum_sum hterm
  have hCc : 0 ≤ C * (M * X a j) ^ constructionEps d * √M * (M * X a j * y) ^ (-constructionVarpi) := by positivity
  have hk : ∀ k, ‖∑ m ∈ Ico (2 ^ μ : ℕ) (2 * 2 ^ μ), (signedKernel ε m • A₀ i m) *
      (pieceFamily d L e).sec1 k (X a j) (H a j) y x m‖ ≤
        (C * (M * X a j) ^ constructionEps d * √M * (M * X a j * y) ^ (-constructionVarpi)) *
        ((1 + dyadT k) ^ constructionEps d * kernelB d L k * min ((l * (1 + dyadT k)) ^ 2) (l * (1 + dyadT k))) := by
    intro k
    refine (hP ε hε i μ k a j hj y x hy hx).trans (le_of_eq ?_)
    show C * (M * X a j * (1 + dyadT k)) ^ constructionEps d * √M * (M * X a j * y) ^ (-constructionVarpi) *
      kernelB d L k * min ((H a j / X a j * (1 + dyadT k)) ^ 2) (H a j / X a j * (1 + dyadT k)) = _
    rw [mul_rpow (by positivity) (by linarith [dyadT_nonneg k])]
    ring
  refine (sum_pieces hall hsum htot hCc hk).trans ?_
  have hlp : 0 ≤ l ^ (199 / 100 : ℝ) := by positivity
  calc C * (M * X a j) ^ constructionEps d * √M * (M * X a j * y) ^ (-constructionVarpi) * (Cs * l ^ (199 / 100 : ℝ)) ≤
      C * (M * X a j) ^ constructionEps d * √M * (M * X a j * y) ^ (-constructionVarpi) * ((|Cs| + 1) * l ^ (199 / 100 : ℝ)) := by
        gcongr
        linarith [le_abs_self Cs]
    _ = _ := by ring

end Selberg.Interpolation
