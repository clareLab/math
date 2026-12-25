module

public import SelbergOrthogonality.FixedPoint.MasterConcrete
public import SelbergOrthogonality.FixedPoint.Master
public import SelbergOrthogonality.MainFinish.OscNorm
public import SelbergOrthogonality.MainFinish.OscPieces
public import SelbergOrthogonality.Interpolation.Conj

@[expose] public section

noncomputable section

open Finset Real MeasureTheory Set Filter
open scoped Classical Topology ComplexConjugate
open Selberg.Interpolation Selberg.MainFinish

namespace Selberg.FixedPoint

def ecst (L : ℕ) (CE : ℝ) (n : ℕ) : ℝ :=
  if n = 1 then CE else if L ≤ n then
    CE * Xof L (pieceOf L n) ^ (-lam (pieceOf L n).2.1 - 4 / 1000) else 0

structure KLim (D : Data) (k : Idx → (Fin 2 → ℂ) →ₗ[ℝ] (ℝ → ℂ)) (δ : ℝ) : Prop where
  ufin : ∀ g, FinNorm constructionVarpi g →
    FinNorm constructionVarpi (D.U g) ∧ FinNorm (tau D.d) (D.U g)
  usub : ∀ g h, FinNorm constructionVarpi g → FinNorm constructionVarpi h →
    ∀ᵐ x ∂(volume.restrict (Ioi 0)), D.U (g - h) x = D.U g x - D.U h x
  usmall : ∀ g, FinNorm constructionVarpi g →
    testNorm constructionVarpi (D.U g) ≤ δ * testNorm constructionVarpi g ∧
      testNorm (tau D.d) (D.U g) ≤ δ * testNorm constructionVarpi g
  lim : ∀ f, Sample D.d f → ∃ g, FinNorm constructionVarpi g ∧ FinNorm (tau D.d) g ∧
    (∀ σ ∈ ({constructionVarpi, tau D.d} : Set ℝ), Tendsto (fun s : Finset Idx =>
      testNorm σ (g - ∑ I ∈ s, k I (D.mom (fun p => D.S f p) I))) atTop (𝓝 0)) ∧
    ∀ᵐ x ∂(volume.restrict (Ioi 0)), g x = D.J (D.mom fun p => D.S f p) x + D.U g x

theorem kz_close {D : Data} {k : Idx → (Fin 2 → ℂ) →ₗ[ℝ] (ℝ → ℂ)} {δ : ℝ} (hK : KLim D k δ)
    (hδ : δ ≤ 1 / 2) {f g : ℝ → ℂ} (hf : FinNorm constructionVarpi f)
    (hg : FinNorm constructionVarpi g) (hg2 : FinNorm (tau D.d) g) (hf2 : FinNorm (tau D.d) f)
    (z : Idx → Fin 2 → ℂ) (hgz : ∀ᵐ x ∂(volume.restrict (Ioi 0)), g x = D.J z x + D.U g x) :
    testNorm constructionVarpi (g - f) ≤ testNorm constructionVarpi f +
        2 * testNorm constructionVarpi (fun x => f x - D.J z x) ∧
      testNorm (tau D.d) (g - f) ≤ testNorm constructionVarpi f +
        testNorm constructionVarpi (fun x => f x - D.J z x) +
          testNorm (tau D.d) (fun x => f x - D.J z x) := by
  set Δ := g - f with hΔ
  have hΔ1 : FinNorm constructionVarpi Δ := hg.sub hf
  have hΔ2 : FinNorm (tau D.d) Δ := hg2.sub hf2
  obtain ⟨hU1, hU2⟩ := hK.ufin Δ hΔ1
  obtain ⟨hV1, hV2⟩ := hK.ufin f hf
  set w := Δ - D.U Δ - D.U f with hw
  have hwae : ∀ᵐ x ∂(volume.restrict (Ioi 0)),
      w x = (-(fun x => f x - D.J z x)) x := by
    filter_upwards [hK.usub g f hg hf, hgz] with x h1 h2
    simp only [hw, hΔ, Pi.sub_apply, Pi.neg_apply] at h1 ⊢
    rw [h1, h2]
    ring
  have hwn : ∀ σ, testNorm σ w = testNorm σ (fun x => f x - D.J z x) := fun σ => by
    rw [tn_congr_ae hwae, tn_neg]
  have hdec : Δ = D.U Δ + D.U f + w := by
    rw [hw]
    abel
  have hw1 : FinNorm constructionVarpi w := (hΔ1.sub hU1).sub hV1
  have hw2 : FinNorm (tau D.d) w := (hΔ2.sub hU2).sub hV2
  obtain ⟨hs1, hs2⟩ := hK.usmall Δ hΔ1
  obtain ⟨ht1, ht2⟩ := hK.usmall f hf
  have e1 : testNorm constructionVarpi Δ ≤ testNorm constructionVarpi (D.U Δ) +
      testNorm constructionVarpi (D.U f) + testNorm constructionVarpi w := by
    conv_lhs => rw [hdec]
    exact (tn_add_le (hU1.add hV1) hw1).trans (by gcongr; exact tn_add_le hU1 hV1)
  have e2 : testNorm (tau D.d) Δ ≤ testNorm (tau D.d) (D.U Δ) +
      testNorm (tau D.d) (D.U f) + testNorm (tau D.d) w := by
    conv_lhs => rw [hdec]
    exact (tn_add_le (hU2.add hV2) hw2).trans (by gcongr; exact tn_add_le hU2 hV2)
  have a1 : δ * testNorm constructionVarpi Δ ≤ 1 / 2 * testNorm constructionVarpi Δ :=
    mul_le_mul_of_nonneg_right hδ (tn_nonneg _ _)
  have a2 : δ * testNorm constructionVarpi f ≤ 1 / 2 * testNorm constructionVarpi f :=
    mul_le_mul_of_nonneg_right hδ (tn_nonneg _ _)
  have hf0 := tn_nonneg constructionVarpi f
  rw [← hwn, ← hwn]
  constructor <;> linarith

theorem tail_int {σ c K : ℝ} (hσ : 0 ≤ σ) (hc : 1 ≤ c) (hK : 0 ≤ K) :
    IntegrableOn (fun t => (Ici c).indicator (fun t => K * t ^ (-(1 + 1 / 250 : ℝ))) t * t ^ (-σ))
        (Ioi 0) ∧
      ∫ t in Ioi 0, (Ici c).indicator (fun t => K * t ^ (-(1 + 1 / 250 : ℝ))) t * t ^ (-σ) ≤
        250 * K := by
  have ha : -(1 + 1 / 250 : ℝ) - σ < -1 := by linarith
  have hc0 : 0 < c := by linarith
  have heq : (fun t => (Ici c).indicator (fun t => K * t ^ (-(1 + 1 / 250 : ℝ))) t * t ^ (-σ)) =
      (Ici c).indicator (fun t => K * t ^ (-(1 + 1 / 250 : ℝ) - σ)) := by
    funext t
    by_cases ht : t ∈ Ici c
    · have ht0 : 0 < t := lt_of_lt_of_le hc0 ht
      rw [indicator_of_mem ht, indicator_of_mem ht, mul_assoc, ← rpow_add ht0, sub_eq_add_neg]
    · rw [indicator_apply, ite_eq_right ht, indicator_apply, ite_eq_right ht, zero_mul]
  rw [heq]
  have hint : IntegrableOn (fun t => K * t ^ (-(1 + 1 / 250 : ℝ) - σ)) (Ici c) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr ((integrableOn_Ioi_rpow_of_lt ha hc0).const_mul K)
  have hsub : Ici c ⊆ Ioi 0 := fun t ht => lt_of_lt_of_le hc0 ht
  refine ⟨(hint.integrable_indicator measurableSet_Ici).integrableOn, ?_⟩
  rw [setIntegral_indicator measurableSet_Ici, inter_eq_right.mpr hsub,
    integral_Ici_eq_integral_Ioi, integral_const_mul, integral_Ioi_rpow_of_lt ha hc0]
  have hp : c ^ (-(1 + 1 / 250 : ℝ) - σ + 1) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos hc (by linarith)
  have hp0 : 0 ≤ c ^ (-(1 + 1 / 250 : ℝ) - σ + 1) := rpow_nonneg hc0.le _
  have hq : -c ^ (-(1 + 1 / 250 : ℝ) - σ + 1) / (-(1 + 1 / 250 : ℝ) - σ + 1) ≤ 250 := by
    rw [div_le_iff_of_neg (by linarith)]
    nlinarith
  calc K * (-c ^ (-(1 + 1 / 250 : ℝ) - σ + 1) / (-(1 + 1 / 250 : ℝ) - σ + 1)) ≤ K * 250 :=
        mul_le_mul_of_nonneg_left hq hK
    _ = 250 * K := by ring

theorem dir_inv_nat {A b : ArithmeticFunction ℂ} (hAb : A * b = 1) {F : ℕ → ℂ} {N : ℕ}
    (hF : ∀ k, N ≤ k → F k = 0) : ∑' n : ℕ, b n * ∑' m : ℕ, A m * F (m * n) = F 1 := by
  have hz : ∀ q ∉ range N ×ˢ range N, ‖A q.1 * b q.2 * F (q.1 * q.2)‖ = 0 := by
    intro q hq
    rcases Nat.eq_zero_or_pos q.1 with h1 | h1
    · rw [h1, ArithmeticFunction.map_zero, zero_mul, zero_mul, norm_zero]
    rcases Nat.eq_zero_or_pos q.2 with h2 | h2
    · rw [h2, ArithmeticFunction.map_zero, mul_zero, zero_mul, norm_zero]
    have hbig : N ≤ q.1 * q.2 := by
      rw [mem_product, Finset.mem_range, Finset.mem_range, not_and_or, not_lt, not_lt] at hq
      rcases hq with h | h
      · exact h.trans (Nat.le_mul_of_pos_right _ h2)
      · exact h.trans (Nat.le_mul_of_pos_left _ h1)
    rw [hF _ hbig, mul_zero, norm_zero]
  have h := tsum_conv (summable_of_ne_finset_zero hz)
  rw [hAb, tsum_eq_single 1 fun k hk => by rw [ArithmeticFunction.one_apply_ne hk, zero_mul],
    ArithmeticFunction.one_one, one_mul] at h
  exact h.symm

theorem far_zero {f : ℝ → ℂ} {x T : ℝ} (hx : 0 < x) (hT : ∀ y, T ≤ y → f y = 0) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → f (k * x) = 0 := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, T / x < N := exists_nat_gt _
  refine ⟨N, fun k hk => hT _ ?_⟩
  have h1 : (N : ℝ) ≤ k := by exact_mod_cast hk
  rw [div_lt_iff₀ hx] at hN
  nlinarith

theorem dir_inv {A b : ArithmeticFunction ℂ} (hAb : A * b = 1) {f : ℝ → ℂ} {x T : ℝ}
    (hx : 0 < x) (hT : ∀ y, T ≤ y → f y = 0) :
    ∑' n : ℕ, b n * ∑' m : ℕ, A m * f (m * (n * x)) = f x := by
  obtain ⟨N, hF⟩ := far_zero hx hT
  have h := dir_inv_nat hAb (F := fun k : ℕ => f (k * x)) hF
  simp only [Nat.cast_one, one_mul] at h
  rw [← h]
  refine tsum_congr fun n => ?_
  congr 1
  refine tsum_congr fun m => ?_
  rw [Nat.cast_mul, mul_assoc]

theorem fJ_bound {D : Data} {f : ℝ → ℂ} {T : ℝ} (hT : ∀ y, T ≤ y → f y = 0)
    (hAb : D.A * D.b = 1) {Cb η Co : ℝ} (hCb : 0 ≤ Cb) (hη : η < 4 / 1000)
    (hb : ∀ m : ℕ, 1 ≤ m → ‖D.b m‖ ≤ Cb * (m : ℝ) ^ η) (hCo : 0 ≤ Co)
    (hosc : ∀ y : ℝ, (D.L : ℝ) ≤ y →
      ‖D.S f y - D.Dz (D.mom fun p => D.S f p) y‖ ≤ Co * y ^ (-(1 + 1 / 250 : ℝ)))
    (hL : 1 ≤ D.L) {x : ℝ} (hx : (D.L : ℝ) ≤ x) :
    ‖f x - D.J (D.mom fun p => D.S f p) x‖ ≤
      Cb * Co * (∑' m : ℕ, (m : ℝ) ^ (η - (1 + 1 / 250))) * x ^ (-(1 + 1 / 250 : ℝ)) := by
  set z := D.mom fun p => D.S f p
  have hLr : (1 : ℝ) ≤ D.L := by exact_mod_cast hL
  have hx0 : 0 < x := by linarith
  have hJ : D.J z x = ∑' m : ℕ, D.b m * D.Dz z (m * x) := by
    unfold Data.J
    rw [ite_eq_right (not_lt.mpr hx)]
  set Δ : ℕ → ℂ := fun m => D.b m * (D.S f (m * x) - D.Dz z (m * x)) with hΔ
  have hsum : Summable fun m : ℕ => (m : ℝ) ^ (η - (1 + 1 / 250)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hxp : 0 ≤ x ^ (-(1 + 1 / 250 : ℝ)) := rpow_nonneg hx0.le _
  have hbd : ∀ m : ℕ, ‖Δ m‖ ≤ Cb * Co * x ^ (-(1 + 1 / 250 : ℝ)) *
      (m : ℝ) ^ (η - (1 + 1 / 250)) := by
    intro m
    rcases Nat.eq_zero_or_pos m with h0 | hm
    · subst h0
      simp only [hΔ, ArithmeticFunction.map_zero, zero_mul, norm_zero]
      exact mul_nonneg (by positivity) (rpow_nonneg (Nat.cast_nonneg _) _)
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hm0 : (0 : ℝ) < m := by linarith
    have hmx : (D.L : ℝ) ≤ m * x := by nlinarith
    have h1 := hb m hm
    have h2 := hosc (m * x) hmx
    rw [mul_rpow hm0.le hx0.le] at h2
    have hmη : 0 ≤ (m : ℝ) ^ η := rpow_nonneg hm0.le _
    calc ‖Δ m‖ = ‖D.b m‖ * ‖D.S f (m * x) - D.Dz z (m * x)‖ := norm_mul _ _
      _ ≤ (Cb * (m : ℝ) ^ η) * (Co * ((m : ℝ) ^ (-(1 + 1 / 250 : ℝ)) *
            x ^ (-(1 + 1 / 250 : ℝ)))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = Cb * Co * x ^ (-(1 + 1 / 250 : ℝ)) *
            ((m : ℝ) ^ η * (m : ℝ) ^ (-(1 + 1 / 250 : ℝ))) := by ring
      _ = _ := by rw [← rpow_add hm0, ← sub_eq_add_neg]
  have hΔs : Summable Δ :=
    Summable.of_norm_bounded (hsum.mul_left (Cb * Co * x ^ (-(1 + 1 / 250 : ℝ)))) hbd
  obtain ⟨N, hN⟩ := far_zero hx0 hT
  have hSz : ∀ m ∉ range (N + 1), D.b m * D.S f (m * x) = 0 := by
    intro m hm
    rw [Finset.mem_range, not_lt] at hm
    have hS0 : D.S f (m * x) = 0 := by
      unfold Data.S
      refine (tsum_congr fun k => ?_).trans tsum_zero
      rcases Nat.eq_zero_or_pos k with hk | hk
      · rw [hk, ArithmeticFunction.map_zero, zero_mul]
      · have h := hN (k * m) (by nlinarith)
        rw [Nat.cast_mul, mul_assoc] at h
        rw [h, mul_zero]
    rw [hS0, mul_zero]
  have hSs : Summable fun m : ℕ => D.b m * D.S f (m * x) := summable_of_ne_finset_zero hSz
  have hinv : f x = ∑' m : ℕ, D.b m * D.S f (m * x) := (dir_inv hAb hx0 hT).symm
  have hJ' : D.J z x = ∑' m : ℕ, D.b m * D.S f (m * x) - ∑' m, Δ m := by
    rw [hJ, ← hSs.tsum_sub hΔs]
    refine tsum_congr fun m => ?_
    simp only [hΔ]
    ring
  rw [hJ', ← hinv, sub_sub_cancel]
  refine tsum_of_norm_bounded ((hsum.hasSum).mul_left (Cb * Co * x ^ (-(1 + 1 / 250 : ℝ))))
    hbd |>.trans (le_of_eq ?_)
  ring

theorem psi_bounds {ψ : ℝ → ℝ} (hψ : ∀ n : ℕ, ContDiff ℝ n ψ) (hsupp : tsupport ψ ⊆ Ioo 1 2) :
    Differentiable ℝ ψ ∧ Differentiable ℝ (deriv ψ) ∧ ∃ M0 M1 M2 : ℝ, (∀ x, |ψ x| ≤ M0) ∧
      (∀ x, |deriv ψ x| ≤ M1) ∧ (∀ x, |deriv (deriv ψ) x| ≤ M2) := by
  have hcs : HasCompactSupport ψ :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ) (hsupp.trans Ioo_subset_Icc_self)
  have c1 : Continuous (deriv ψ) := (ContDiff.iterate_deriv' 0 1 (hψ (0 + 1))).continuous
  have c2 : Continuous (deriv (deriv ψ)) :=
    (ContDiff.iterate_deriv' 0 2 (hψ (0 + 2))).continuous
  obtain ⟨M0, h0⟩ := (hψ 0).continuous.bounded_above_of_compact_support hcs
  obtain ⟨M1, h1⟩ := c1.bounded_above_of_compact_support hcs.deriv
  obtain ⟨M2, h2⟩ := c2.bounded_above_of_compact_support hcs.deriv.deriv
  exact ⟨(hψ 1).differentiable (by norm_num), (hψ 2).differentiable_deriv_two,
    M0, M1, M2, fun x => by simpa using h0 x, fun x => by simpa using h1 x,
    fun x => by simpa using h2 x⟩

theorem mc_signed_at {S : LocalData} {ε : ℕ → ℤˣ} {u : Idx → Fin 2 → ℂ} {D : Data}
    (hd : 5 ≤ D.d) (hL : 2 ≤ D.L) (hDA : D.A = eulerCoeff (initFactor S ε))
    {k : Idx → (Fin 2 → ℂ) →ₗ[ℝ] (ℝ → ℂ)} {CK CE CA δ ς : ℝ} (hCK : 0 < CK) (hCE : 0 ≤ CE)
    (hς : ς = 1 ∨ ς = -1) (hk : KHyp D k CK) (hE : ELin D) (hEB : EBound D CE)
    (hK : KLim D k δ) (hδ : δ ≤ 1 / 2)
    (hA : ∀ m, ‖eulerCoeff (initFactor S ε) m‖ ≤ CA * m)
    (hM : ∀ (f : ℕ → ℂ) (CA Cf : ℝ), (∀ m, ‖eulerCoeff (initFactor S ε) m‖ ≤ CA * m) →
      (∀ k : ℕ, (k : ℝ) ^ 4 * ‖f k‖ ≤ Cf) →
      MasterEq S D.L ε u (Kc D CK) (Vc D k CK ς) (Evc D k CK) (dop D.L) f)
    (hAb : D.A * D.b = 1) {Cb η : ℝ} (hCb : 0 ≤ Cb) (hη : η < 4 / 1000)
    (hb : ∀ m : ℕ, 1 ≤ m → ‖D.b m‖ ≤ Cb * (m : ℝ) ^ η)
    (hrS : Summable fun n : ℕ => ‖rcoef S D.L ε (cOf (pieceOf D.L) (vOf D.L) u) n‖ *
      (n : ℝ) ^ (-(1 + 1 / 250 : ℝ)))
    (hrE : Summable fun n : ℕ => ‖rcoef S D.L ε (cOf (pieceOf D.L) (vOf D.L) u) n‖ *
      ecst D.L CE n)
    {f : ℝ → ℂ} (hS : Sample D.d f) {M0 W T Cosc : ℝ} (hM0 : 0 ≤ M0) (hW : 0 ≤ W)
    (hCosc : 0 ≤ Cosc) (hfL : ∀ x : ℝ, x < D.L → f x = 0) (hT : ∀ y, T ≤ y → f y = 0)
    (hfn : testNorm constructionVarpi f ≤ M0 * W)
    (hosc : ∀ y : ℝ, (D.L : ℝ) ≤ y →
      ‖D.S f y - D.Dz (D.mom fun p => D.S f p) y‖ ≤ Cosc * W * y ^ (-(1 + 1 / 250 : ℝ)))
    (hone : ‖D.S f 1‖ ≤ Cosc * W) :
    |(∑' n : ℕ, localCoeff S D.L ε (cOf (pieceOf D.L) (vOf D.L) u) n * f n).re -
        recFunctional D.d D.L D.e ς f| ≤
      (M0 + 500 * (Cb * Cosc * ∑' m : ℕ, (m : ℝ) ^ (η - (1 + 1 / 250))) +
        Cosc * ∑' n : ℕ, ‖rcoef S D.L ε (cOf (pieceOf D.L) (vOf D.L) u) n‖ *
          (n : ℝ) ^ (-(1 + 1 / 250 : ℝ)) +
        (2 * M0 + 500 * (Cb * Cosc * ∑' m : ℕ, (m : ℝ) ^ (η - (1 + 1 / 250)))) *
          ∑' n : ℕ, ‖rcoef S D.L ε (cOf (pieceOf D.L) (vOf D.L) u) n‖ * ecst D.L CE n) * W := by
  have hd3 : 3 ≤ D.d := by omega
  have hd4 : 4 ≤ D.d := by omega
  have hL1 : 1 ≤ D.L := by omega
  have hLr : (1 : ℝ) ≤ D.L := by exact_mod_cast hL1
  obtain ⟨hF1, hF2, Cf, hCf⟩ := hS
  have hf4 : ∀ n : ℕ, (n : ℝ) ^ 4 * ‖f n‖ ≤ Cf := fun n => hCf n (Nat.cast_nonneg n)
  obtain ⟨g, hg1, hg2, hlim, hgz⟩ := hK.lim f ⟨hF1, hF2, Cf, hCf⟩
  rw [master_reduce hd4 hL hDA hCK hCE hς hk hE hEB hA hf4 (hM _ CA Cf hA hf4) hg1 hg2 hlim]
  set z := D.mom fun p => D.S f p with hz
  set r := rcoef S D.L ε (cOf (pieceOf D.L) (vOf D.L) u) with hr
  set ζ := ∑' m : ℕ, (m : ℝ) ^ (η - (1 + 1 / 250)) with hζd
  set S1 := ∑' n : ℕ, ‖r n‖ * (n : ℝ) ^ (-(1 + 1 / 250 : ℝ)) with hS1
  set S2 := ∑' n : ℕ, ‖r n‖ * ecst D.L CE n with hS2
  have hζ : 0 ≤ ζ := tsum_nonneg fun m => rpow_nonneg (Nat.cast_nonneg m) _
  set Kh := Cb * (Cosc * W) * ζ with hKh
  have hKh0 : 0 ≤ Kh := by positivity
  have hhB : ∀ t, 0 < t → ‖f t - D.J z t‖ ≤
      (Ici (D.L : ℝ)).indicator (fun t => Kh * t ^ (-(1 + 1 / 250 : ℝ))) t := by
    intro t ht
    by_cases htL : (D.L : ℝ) ≤ t
    · rw [indicator_of_mem (Set.mem_Ici.mpr htL)]
      exact fJ_bound hT hAb hCb hη hb (by positivity) hosc hL1 htL
    · rw [indicator_apply, ite_eq_right (by simpa using htL)]
      have hJ : D.J z t = 0 := by
        unfold Data.J
        rw [ite_eq_left (not_le.mp htL)]
      rw [hJ, hfL t (not_le.mp htL), sub_zero, norm_zero]
  have hτ0 : 0 ≤ tau D.d := (recTau_pos (by omega)).le
  have hϖ0 : (0 : ℝ) ≤ constructionVarpi := by unfold constructionVarpi; norm_num
  have hhσ : ∀ σ, 0 ≤ σ → testNorm σ (fun t => f t - D.J z t) ≤ 250 * Kh := by
    intro σ hσ
    obtain ⟨hi, hv⟩ := tail_int hσ hLr hKh0
    exact (tn_le_of_le hi hhB).trans hv
  obtain ⟨hc1, hc2⟩ := kz_close hK hδ hF1 hg1 hg2 hF2 z hgz
  have hh1 := hhσ _ hϖ0
  have hh2 := hhσ _ hτ0
  have hgf2 : testNorm (tau D.d) (g - f) ≤ M0 * W + 500 * Kh := by linarith
  have hgn : testNorm constructionVarpi g ≤ 2 * M0 * W + 500 * Kh := by
    have h := tn_add_le hF1 (hg1.sub hF1)
    rw [add_sub_cancel] at h
    linarith
  have hV : |recFunctional D.d D.L D.e ς g - recFunctional D.d D.L D.e ς f| ≤
      M0 * W + 500 * Kh := by
    rw [← recFunctional_sub hd3 D.L D.e hς hg2 hF2]
    exact (recFunctional_abs_le hd3 D.L D.e hς (hg2.sub hF2)).trans hgf2
  set Gn := 2 * M0 * W + 500 * Kh with hGn
  have hGn0 : 0 ≤ Gn := by positivity
  have hterm : ∀ n : ℕ, ‖r n * (D.S f n - D.E g n - D.Dz z n)‖ ≤
      Cosc * W * (‖r n‖ * (n : ℝ) ^ (-(1 + 1 / 250 : ℝ))) + Gn * (‖r n‖ * ecst D.L CE n) := by
    intro n
    by_cases hn : n = 1 ∨ D.L ≤ n
    · have hΔ : ‖D.S f n - D.Dz z n‖ ≤ Cosc * W * (n : ℝ) ^ (-(1 + 1 / 250 : ℝ)) := by
        rcases hn with h1 | h1
        · subst h1
          have hDz1 : D.Dz z 1 = 0 := by
            unfold Data.Dz
            exact D.pieceSum_low _ (by exact_mod_cast (by omega : 1 < D.L))
          rw [Nat.cast_one, hDz1, sub_zero, one_rpow, mul_one]
          exact hone
        · exact hosc n (by exact_mod_cast h1)
      have hE2 : 0 ≤ ecst D.L CE n ∧ ‖D.E g n‖ ≤ ecst D.L CE n * testNorm constructionVarpi g := by
        unfold ecst
        rcases hn with h1 | h1
        · subst h1
          rw [ite_eq_left rfl]
          exact ⟨hCE, by simpa using hEB.one g hg1⟩
        · have hn1 : n ≠ 1 := by omega
          rw [ite_eq_right hn1, ite_eq_left h1]
          have hP := pieceOf_spec hL1 h1
          obtain ⟨hRI, hx⟩ := (inPiece_iff (D := D) rfl).mp hP
          have hX : 0 ≤ Xof D.L (pieceOf D.L n) := by
            have := xof_ge hL1 hRI
            linarith
          refine ⟨mul_nonneg hCE (rpow_nonneg hX _), ?_⟩
          have := hEB.piece g hg1 (pieceOf D.L n) (retained_of_retI rfl hRI) n hx
          rwa [X_eq rfl] at this
      calc ‖r n * (D.S f n - D.E g n - D.Dz z n)‖ =
            ‖r n‖ * ‖(D.S f n - D.Dz z n) - D.E g n‖ := by
            rw [norm_mul]
            congr 2
            ring
        _ ≤ ‖r n‖ * (‖D.S f n - D.Dz z n‖ + ‖D.E g n‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
        _ ≤ ‖r n‖ * (Cosc * W * (n : ℝ) ^ (-(1 + 1 / 250 : ℝ)) + ecst D.L CE n * Gn) := by
            gcongr
            exact hE2.2.trans (mul_le_mul_of_nonneg_left hgn hE2.1)
        _ = _ := by ring
    · have h0 : r n = 0 := rcoef_small S ε _ hn
      rw [h0]
      simp
  have hsumB : Summable fun n : ℕ => Cosc * W * (‖r n‖ * (n : ℝ) ^ (-(1 + 1 / 250 : ℝ))) +
      Gn * (‖r n‖ * ecst D.L CE n) := (hrS.mul_left _).add (hrE.mul_left _)
  have hsum := Summable.of_norm_bounded hsumB hterm
  have hR : |(∑' n : ℕ, r n * (D.S f n - D.E g n - D.Dz z n)).re| ≤
      Cosc * W * S1 + Gn * S2 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    refine (tsum_of_norm_bounded hsumB.hasSum hterm).trans (le_of_eq ?_)
    rw [(hrS.mul_left _).tsum_add (hrE.mul_left _), tsum_mul_left, tsum_mul_left]
  have hS1 : 0 ≤ S1 := tsum_nonneg fun n => mul_nonneg (norm_nonneg _) (by positivity)
  calc |recFunctional D.d D.L D.e ς g + (∑' n : ℕ, r n * (D.S f n - D.E g n - D.Dz z n)).re -
        recFunctional D.d D.L D.e ς f|
      ≤ |recFunctional D.d D.L D.e ς g - recFunctional D.d D.L D.e ς f| +
          |(∑' n : ℕ, r n * (D.S f n - D.E g n - D.Dz z n)).re| := by
        rw [show recFunctional D.d D.L D.e ς g + (∑' n : ℕ, r n * (D.S f n - D.E g n - D.Dz z n)).re -
          recFunctional D.d D.L D.e ς f = (recFunctional D.d D.L D.e ς g -
            recFunctional D.d D.L D.e ς f) + (∑' n : ℕ, r n * (D.S f n - D.E g n - D.Dz z n)).re
          by ring]
        exact abs_add_le _ _
    _ ≤ (M0 * W + 500 * Kh) + (Cosc * W * S1 + Gn * S2) := add_le_add hV hR
    _ = _ := by rw [hKh, hGn]; ring

private def phasedData (sgn : Bool) (D : Data) : Data :=
  if sgn then D else { D with A := ⟨fun n => conj (D.A n), by simp⟩ }

private theorem phaseCoeff_conj (A : ℕ → ℂ) (ψ : ℝ → ℝ) (d : ℕ) (M r v : ℝ) (n : ℕ) :
    phaseCoeff (fun m => conj (A m)) ψ d M r v (-1) n =
      conj (phaseCoeff A ψ d M r v 1 n) := by
  unfold phaseCoeff
  simp [← Complex.exp_conj]

private theorem phasedData_bound (sgn : Bool) (D : Data) {d : ℕ} {ψ : ℝ → ℝ} {Cp εA : ℝ}
    (h : ∀ (l : ℕ) (r v : ℝ), 1 / 2 ≤ r → r ≤ 2 → 0 ≤ v → v ≤ ((2 : ℝ) ^ l) ^ 4 →
      ‖∑ n ∈ Ico (2 ^ l) (2 * 2 ^ l), phaseCoeff D.A ψ d ((2 : ℝ) ^ l) r v
          (if sgn then -1 else 1) n‖ ≤ Cp * ((2 : ℝ) ^ l) ^ (1 / 2 + εA)) :
    ∀ (l : ℕ) (r v : ℝ), 1 / 2 ≤ r → r ≤ 2 → 0 ≤ v → v ≤ ((2 : ℝ) ^ l) ^ 4 →
      ‖∑ n ∈ Ico (2 ^ l) (2 * 2 ^ l), phaseCoeff (phasedData sgn D).A ψ d ((2 : ℝ) ^ l) r v (-1) n‖ ≤
        Cp * ((2 : ℝ) ^ l) ^ (1 / 2 + εA) := by
  cases sgn with
  | true => exact h
  | false =>
    intro l r v hr₁ hr₂ hv₁ hv₂
    change ‖∑ n ∈ Ico (2 ^ l) (2 * 2 ^ l),
      phaseCoeff (fun m => conj (D.A m)) ψ d ((2 : ℝ) ^ l) r v (-1) n‖ ≤ _
    simp_rw [phaseCoeff_conj]
    rw [← map_sum, Complex.norm_conj]
    exact h l r v hr₁ hr₂ hv₁ hv₂

private theorem signedWindowSign_norm (sgn : Bool) (d β : ℝ) (ψ : ℝ → ℝ) (Z x : ℝ) :
    ‖signedWindowSign sgn d β ψ Z x‖ = ‖signedWindow d β ψ Z x‖ := by
  cases sgn
  · rw [signedWindowSign_false, Complex.norm_conj]
  · rfl

private theorem signedWindowSign_measurable (sgn : Bool) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    {d : ℝ} (hd : 0 < d) (β Z : ℝ) :
    AEStronglyMeasurable (signedWindowSign sgn d β ψ Z) (volume.restrict (Ioi 0)) := by
  cases sgn
  · rw [show signedWindowSign false d β ψ Z = fun x => conj (signedWindow d β ψ Z x) from
        funext (signedWindowSign_false d β ψ Z)]
    exact Complex.continuous_conj.comp_aestronglyMeasurable (window_measurable hψ hd β Z)
  · exact window_measurable hψ hd β Z

private theorem S_signedWindowSign_false (D : Data) (d β : ℝ) (ψ : ℝ → ℝ) (Z x : ℝ) :
    D.S (signedWindowSign false d β ψ Z) x =
      conj ((phasedData false D).S (signedWindow d β ψ Z) x) := by
  unfold Data.S
  rw [Complex.conj_tsum]
  refine tsum_congr fun n => ?_
  rw [signedWindowSign_false, map_mul]
  exact congrArg (fun z : ℂ => z * conj (signedWindow d β ψ Z (n * x)))
    (Complex.conj_conj (D.A n)).symm

private theorem signedWindowSign_S_norm (sgn : Bool) (D : Data) (d β : ℝ) (ψ : ℝ → ℝ) (Z x : ℝ) :
    ‖D.S (signedWindowSign sgn d β ψ Z) x‖ =
      ‖(phasedData sgn D).S (signedWindow d β ψ Z) x‖ := by
  cases sgn
  · rw [S_signedWindowSign_false, Complex.norm_conj]
  · rfl

private theorem signedWindowSign_error_norm (sgn : Bool) (D : Data) (d β : ℝ) (ψ : ℝ → ℝ)
    (Z x : ℝ) :
    ‖D.S (signedWindowSign sgn d β ψ Z) x -
      D.Dz (D.mom fun p => D.S (signedWindowSign sgn d β ψ Z) p) x‖ =
    ‖(phasedData sgn D).S (signedWindow d β ψ Z) x -
      (phasedData sgn D).Dz ((phasedData sgn D).mom fun p =>
        (phasedData sgn D).S (signedWindow d β ψ Z) p) x‖ := by
  cases sgn with
  | true => rfl
  | false =>
    simp_rw [S_signedWindowSign_false]
    unfold Data.Dz
    simp_rw [Data.mom_conj, recover_star, Data.pieceSum_conj, ← map_sub, Complex.norm_conj]
    rfl

theorem mc_signedSign (sgn : Bool) {d : ℕ} (hd : 5 ≤ d) {εA : ℝ} (hε0 : 0 ≤ εA) (hε : εA ≤ 1 / 200000)
    {CA' Cp : ℝ} (hCA' : 0 ≤ CA') (hCp : 0 ≤ Cp) {ψ : ℝ → ℝ} (hψ : ∀ n : ℕ, ContDiff ℝ n ψ)
    (hsupp : tsupport ψ ⊆ Ioo 1 2) :
    ∃ P₀ : ℝ, 1 < P₀ ∧ ∀ (S : LocalData) (ε : ℕ → ℤˣ) (u : Idx → Fin 2 → ℂ) (D : Data)
      (k : Idx → (Fin 2 → ℂ) →ₗ[ℝ] (ℝ → ℂ)) (CK CE CA δ ς Cb η : ℝ),
      D.d = d → P₀ ≤ D.L → D.A = eulerCoeff (initFactor S ε) → 0 < CK → 0 ≤ CE →
      (ς = 1 ∨ ς = -1) → KHyp D k CK → ELin D → EBound D CE → KLim D k δ →
      δ ≤ 1 / 2 → (∀ m, ‖eulerCoeff (initFactor S ε) m‖ ≤ CA * m) →
      (∀ (f : ℕ → ℂ) (CA Cf : ℝ), (∀ m, ‖eulerCoeff (initFactor S ε) m‖ ≤ CA * m) →
        (∀ k : ℕ, (k : ℝ) ^ 4 * ‖f k‖ ≤ Cf) →
        MasterEq S D.L ε u (Kc D CK) (Vc D k CK ς) (Evc D k CK) (dop D.L) f) →
      D.A * D.b = 1 → 0 ≤ Cb → η < 4 / 1000 → (∀ m : ℕ, 1 ≤ m → ‖D.b m‖ ≤ Cb * (m : ℝ) ^ η) →
      (Summable fun n : ℕ => ‖rcoef S D.L ε (cOf (pieceOf D.L) (vOf D.L) u) n‖ *
        (n : ℝ) ^ (-(1 + 1 / 250 : ℝ))) →
      (Summable fun n : ℕ => ‖rcoef S D.L ε (cOf (pieceOf D.L) (vOf D.L) u) n‖ *
        ecst D.L CE n) →
      (∀ a, ∀ j < mainLevels.count (D.bigP a) 0, mainLevels.Admissible (D.bigP a) 0 j) →
      (∀ m : ℕ, 1 ≤ m → ‖D.A m‖ ≤ CA' * (m : ℝ) ^ εA) →
      (∀ (l : ℕ) (r v : ℝ), 1 / 2 ≤ r → r ≤ 2 → 0 ≤ v → v ≤ ((2 : ℝ) ^ l) ^ 4 →
        ‖∑ n ∈ Ico (2 ^ l) (2 * 2 ^ l), phaseCoeff D.A ψ d ((2 : ℝ) ^ l) r v (if sgn then -1 else 1) n‖ ≤
          Cp * ((2 : ℝ) ^ l) ^ (1 / 2 + εA)) →
      ∃ C : ℝ, ∀ β : ℝ, ∀ᶠ Z : ℝ in atTop,
        |(∑' n : ℕ, localCoeff S D.L ε (cOf (pieceOf D.L) (vOf D.L) u) n *
            signedWindowSign sgn d β ψ Z n).re -
          recFunctional d D.L D.e ς (signedWindowSign sgn d β ψ Z)| ≤ C * Z ^ (1 - 1 / 1000 : ℝ) := by
  obtain ⟨hψd, hψd', M0, M1, M2, hM0, hM1, hM2⟩ := psi_bounds hψ hsupp
  obtain ⟨P₀, hP₀, Co, hCo, hosc⟩ :=
    oscerror_piece hd hε0 hε hCA' hCp hsupp hψd hψd' hM0 hM1 hM2
  refine ⟨P₀, hP₀, fun S ε u D k CK CE CA δ ς Cb η hDd hP hDA hCK hCE hς hk hE hEB hK hδ
    hA hM hAb hCb hη hb hrS hrE hadm hA' hph => ?_⟩
  subst hDd
  have hL : 2 ≤ D.L := by
    have : (1 : ℝ) < D.L := hP₀.trans_le hP
    exact_mod_cast this
  set Cosc := max Co (4 * Cp) with hCoscd
  have hCosc : 0 ≤ Cosc := hCo.trans (le_max_left _ _)
  have hM00 : 0 ≤ M0 := (abs_nonneg _).trans (hM0 0)
  refine ⟨M0 + 500 * (Cb * Cosc * ∑' m : ℕ, (m : ℝ) ^ (η - (1 + 1 / 250))) +
      Cosc * ∑' n : ℕ, ‖rcoef S D.L ε (cOf (pieceOf D.L) (vOf D.L) u) n‖ *
        (n : ℝ) ^ (-(1 + 1 / 250 : ℝ)) +
      (2 * M0 + 500 * (Cb * Cosc * ∑' m : ℕ, (m : ℝ) ^ (η - (1 + 1 / 250)))) *
        ∑' n : ℕ, ‖rcoef S D.L ε (cOf (pieceOf D.L) (vOf D.L) u) n‖ * ecst D.L CE n,
    fun β => ?_⟩
  filter_upwards [eventually_ge_atTop (max ((512 * (D.d : ℝ)) ^ 10) (D.L : ℝ)),
    eventually_gt_atTop 0] with Z hZ hZ0
  have hZ1 : (512 * (D.d : ℝ)) ^ 10 ≤ Z := le_of_max_le_left hZ
  have hZL : (D.L : ℝ) ≤ Z := le_of_max_le_right hZ
  have hW : 0 ≤ Z ^ (1 - 1 / 1000 : ℝ) := rpow_nonneg hZ0.le _
  have hψc : Continuous ψ := (hψ 0).continuous
  have hd0 : (0 : ℝ) < D.d := by exact_mod_cast (by omega : 0 < D.d)
  have hfz : ∀ x, x ∉ Ioo Z (2 * Z) → signedWindowSign sgn D.d β ψ Z x = 0 := by
    intro x hx
    rw [← norm_eq_zero, signedWindowSign_norm, norm_eq_zero]
    exact window_zero hsupp hZ0 hx
  have hfm := signedWindowSign_measurable sgn hψc hd0 β Z
  have hfi (σ : ℝ) : IntegrableOn (fun t => ‖signedWindowSign sgn D.d β ψ Z t‖ * t ^ (-σ))
      (Ioi 0) := by
    simpa only [signedWindowSign_norm] using window_weighted_integrable hψc hsupp hd0 β hZ0 σ
  have hS : Sample D.d (signedWindowSign sgn D.d β ψ Z) := by
    refine ⟨⟨hfm, hfi _⟩, ⟨hfm, hfi _⟩, (2 * Z) ^ 4 * M0, fun x hx => ?_⟩
    by_cases hx2 : x < 2 * Z
    · have h1 : x ^ 4 ≤ (2 * Z) ^ 4 := pow_le_pow_left₀ hx hx2.le 4
      rw [signedWindowSign_norm]
      exact mul_le_mul h1 (window_norm_le hM0 _ β Z x) (norm_nonneg _) (by positivity)
    · rw [hfz x (fun h => hx2 h.2), norm_zero, mul_zero]
      positivity
  have hfL : ∀ x : ℝ, x < D.L → signedWindowSign sgn D.d β ψ Z x = 0 :=
    fun x hx => hfz x fun h => by linarith [h.1]
  have hT : ∀ y, 2 * Z ≤ y → signedWindowSign sgn D.d β ψ Z y = 0 :=
    fun y hy => hfz y fun h => by linarith [h.2]
  have hcv : constructionVarpi = 1 / 1000 := rfl
  have hfn : testNorm constructionVarpi (signedWindowSign sgn D.d β ψ Z) ≤
      M0 * Z ^ (1 - 1 / 1000 : ℝ) := by
    have h := testNorm_window hsupp hM0 (D.d : ℝ) β (σ := constructionVarpi) hZ0
      (by rw [hcv]; norm_num)
    simpa only [testNorm, signedWindowSign_norm, hcv] using h
  have hA'' (m : ℕ) (hm : 1 ≤ m) : ‖(phasedData sgn D).A m‖ ≤ CA' * (m : ℝ) ^ εA := by
    cases sgn
    · change ‖conj (D.A m)‖ ≤ _
      rw [Complex.norm_conj]
      exact hA' m hm
    · exact hA' m hm
  have hP' : P₀ ≤ (phasedData sgn D).L := by cases sgn <;> exact hP
  have hadm' : ∀ a, ∀ j < mainLevels.count ((phasedData sgn D).bigP a) 0,
      mainLevels.Admissible ((phasedData sgn D).bigP a) 0 j := by cases sgn <;> exact hadm
  have hosc' : ∀ y : ℝ, (D.L : ℝ) ≤ y →
      ‖D.S (signedWindowSign sgn D.d β ψ Z) y -
          D.Dz (D.mom fun p => D.S (signedWindowSign sgn D.d β ψ Z) p) y‖ ≤
        Cosc * Z ^ (1 - 1 / 1000 : ℝ) * y ^ (-(1 + 1 / 250 : ℝ)) := by
    intro y hy
    obtain ⟨I, hI, hyI⟩ := D.exists_piece (by omega) hy
    have hI' : (phasedData sgn D).Retained I := by cases sgn <;> exact hI
    have hyI' : y ∈ mainLevels.piece ((phasedData sgn D).bigP I.1) I.2.1 I.2.2 := by
      cases sgn <;> exact hyI
    rw [signedWindowSign_error_norm]
    refine (hosc (phasedData sgn D) hP' hadm' hA'' (phasedData_bound sgn D hph) β Z hZ1 I hI' y hyI').trans ?_
    have hy0 : 0 ≤ y ^ (-(1 + 1 / 250 : ℝ)) := rpow_nonneg (by
      have : (1 : ℝ) ≤ D.L := by exact_mod_cast (by omega : 1 ≤ D.L)
      linarith) _
    have hc : Co ≤ Cosc := le_max_left _ _
    gcongr
  have hone : ‖D.S (signedWindowSign sgn D.d β ψ Z) 1‖ ≤ Cosc * Z ^ (1 - 1 / 1000 : ℝ) := by
    rw [signedWindowSign_S_norm]
    have h := oscerror_one hd hε0 hε (A := (phasedData sgn D).A) hCp hsupp
      (phasedData_bound sgn D hph) (β := β) hZ1
    refine h.trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hW
  exact mc_signed_at hd hL hDA hCK hCE hς hk hE hEB hK hδ hA hM hAb hCb hη hb hrS hrE hS
    hM00 hW hCosc hfL hT hfn hosc' hone

end Selberg.FixedPoint
