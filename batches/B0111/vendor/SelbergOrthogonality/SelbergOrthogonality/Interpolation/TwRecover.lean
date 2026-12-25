module

public import SelbergOrthogonality.FixedPoint.MasterSigned
public import SelbergOrthogonality.Interpolation.ManyIdent
public import SelbergOrthogonality.Interpolation.UOp

@[expose] public section

noncomputable section

open Finset Real MeasureTheory Set Filter
open scoped Topology
open Selberg.FixedPoint

namespace Selberg.Interpolation

theorem dir_inv_sum {A b : ArithmeticFunction ℂ} (hAb : A * b = 1) {F : ℕ → ℂ}
    (hs : Summable fun q : ℕ × ℕ => ‖A q.1 * b q.2 * F (q.1 * q.2)‖) :
    ∑' n : ℕ, b n * ∑' m : ℕ, A m * F (m * n) = F 1 := by
  have h := tsum_conv hs
  rw [hAb, tsum_eq_single 1 fun k hk => by rw [ArithmeticFunction.one_apply_ne hk, zero_mul],
    ArithmeticFunction.one_one, one_mul] at h
  exact h.symm

theorem conv_summable {A b : ArithmeticFunction ℂ} {CA Cb η C x : ℝ} (hx : 0 < x)
    (hA : ∀ m : ℕ, ‖A m‖ ≤ CA * m) (hb : ∀ n : ℕ, 1 ≤ n → ‖b n‖ ≤ Cb * (n : ℝ) ^ η)
    (hη : η < 3) {f : ℝ → ℂ} (hf : ∀ y : ℝ, 0 ≤ y → y ^ 4 * ‖f y‖ ≤ C) :
    Summable fun q : ℕ × ℕ => ‖A q.1 * b q.2 * f ((q.1 * q.2 : ℕ) * x)‖ := by
  have hCA : 0 ≤ CA := by
    have := hA 1
    rw [Nat.cast_one, mul_one] at this
    exact (norm_nonneg _).trans this
  have hCb : 0 ≤ Cb := by
    have := hb 1 le_rfl
    rw [Nat.cast_one, one_rpow, mul_one] at this
    exact (norm_nonneg _).trans this
  have hC : 0 ≤ C := by
    have := hf 0 le_rfl
    simpa using this
  set K := CA * Cb * C * (x ^ 4)⁻¹ with hK
  have hK0 : 0 ≤ K := by positivity
  have hg : Summable fun q : ℕ × ℕ => K * ((q.1 : ℝ) ^ (-3 : ℝ) * (q.2 : ℝ) ^ (η - 4)) :=
    (Summable.mul_of_nonneg (Real.summable_nat_rpow.mpr (by norm_num))
      (Real.summable_nat_rpow.mpr (by linarith)) (fun _ => rpow_nonneg (Nat.cast_nonneg _) _)
      (fun _ => rpow_nonneg (Nat.cast_nonneg _) _)).mul_left K
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_) hg
  obtain ⟨m, n⟩ := q
  have hg0 : 0 ≤ K * ((m : ℝ) ^ (-3 : ℝ) * (n : ℝ) ^ (η - 4)) := by
    have := rpow_nonneg (Nat.cast_nonneg (α := ℝ) m) (-3)
    have := rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) (η - 4)
    positivity
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simpa using hg0
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set y : ℝ := ((m * n : ℕ) : ℝ) * x with hy
  have hy' : y = m * n * x := by rw [hy]; push_cast; ring
  have hy0 : 0 < y := by rw [hy']; positivity
  have hfy : ‖f y‖ ≤ C * (y ^ 4)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact hf y hy0.le
  have e : CA * m * (Cb * (n : ℝ) ^ η) * (C * (y ^ 4)⁻¹) =
      K * ((m : ℝ) ^ (-3 : ℝ) * (n : ℝ) ^ (η - 4)) := by
    rw [hK, hy', rpow_neg hm0.le, rpow_sub hn0, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast, rpow_natCast]
    field_simp
  simp only
  rw [norm_mul, norm_mul, ← e]
  exact mul_le_mul (mul_le_mul (hA m) (hb n hn) (norm_nonneg _) (by positivity)) hfy
    (norm_nonneg _) (by have := rpow_nonneg hn0.le η; positivity)

theorem S_inv (D : Data) (hAb : D.A * D.b = 1) {CA Cb η C : ℝ}
    (hA : ∀ m : ℕ, ‖D.A m‖ ≤ CA * m) (hb : ∀ n : ℕ, 1 ≤ n → ‖D.b n‖ ≤ Cb * (n : ℝ) ^ η)
    (hη : η < 3) {f : ℝ → ℂ} (hf : ∀ y : ℝ, 0 ≤ y → y ^ 4 * ‖f y‖ ≤ C) {x : ℝ} (hx : 0 < x) :
    Summable (fun n : ℕ => D.b n * D.S f (n * x)) ∧ ∑' n : ℕ, D.b n * D.S f (n * x) = f x := by
  have hs := conv_summable hx hA hb hη hf
  have hF : ∀ m n : ℕ, f (((m * n : ℕ) : ℝ) * x) = f (m * (n * x)) := by
    intro m n
    congr 1
    push_cast
    ring
  have hS : ∀ n : ℕ, D.b n * D.S f (n * x) = ∑' m : ℕ, D.A m * D.b n * f (((m * n : ℕ) : ℝ) * x) := by
    intro n
    unfold Data.S
    rw [← tsum_mul_left]
    refine tsum_congr fun m => ?_
    rw [hF]
    ring
  have hsw : Summable fun q : ℕ × ℕ => D.A q.2 * D.b q.1 * f (((q.2 * q.1 : ℕ) : ℝ) * x) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hs.of_norm
  refine ⟨?_, ?_⟩
  · exact hsw.prod.congr fun n => (hS n).symm
  · have h := dir_inv_sum hAb (F := fun k : ℕ => f (k * x)) hs
    simp only [Nat.cast_one, one_mul] at h
    rw [← h]
    refine tsum_congr fun n => ?_
    unfold Data.S
    congr 1
    exact tsum_congr fun m => by rw [hF]

theorem f_eq_JU (D : Data) (hAb : D.A * D.b = 1) {CA Cb η C : ℝ}
    (hA : ∀ m : ℕ, ‖D.A m‖ ≤ CA * m) (hb : ∀ n : ℕ, 1 ≤ n → ‖D.b n‖ ≤ Cb * (n : ℝ) ^ η)
    (hη : η < 3) {f : ℝ → ℂ} (hf : ∀ y : ℝ, 0 ≤ y → y ^ 4 * ‖f y‖ ≤ C)
    (hR : ∀ x > 0, D.R f x = -f x) (z : Idx → Fin 2 → ℂ)
    (hid : ∀ y : ℝ, (D.L : ℝ) ≤ y → D.S f y = D.Dz z y + D.E f y)
    {x : ℝ} (hx : 0 < x) (hE : (D.L : ℝ) ≤ x → Summable fun m : ℕ => D.b m * D.E f (m * x)) :
    f x = D.J z x + D.U f x := by
  by_cases hxL : x < D.L
  · simp only [Data.J, Data.U, ite_eq_left hxL, hR x hx, neg_neg, zero_add]
  · have hxL' : (D.L : ℝ) ≤ x := not_lt.mp hxL
    obtain ⟨hs, heq⟩ := S_inv D hAb hA hb hη hf hx
    have hEs := hE hxL'
    have hterm : ∀ n : ℕ, D.b n * D.S f (n * x) =
        D.b n * D.Dz z (n * x) + D.b n * D.E f (n * x) := by
      intro n
      rcases Nat.eq_zero_or_pos n with h0 | hn
      · subst h0
        simp
      · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        rw [hid _ (by nlinarith), mul_add]
    have hDs : Summable fun n : ℕ => D.b n * D.Dz z (n * x) :=
      (hs.sub hEs).congr fun n => by rw [hterm n]; ring
    simp only [Data.J, Data.U, ite_eq_right hxL]
    rw [← heq, ← hDs.tsum_add hEs]
    exact tsum_congr hterm

theorem recovers_of {D : Data} {k : Idx → (Fin 2 → ℂ) →ₗ[ℝ] (ℝ → ℂ)} {CK δ : ℝ}
    (hk : KHyp D k CK) (hK : KLim D k δ) (hδ : δ ≤ 1 / 2) {f : ℝ → ℂ}
    (hf : Sample D.d f)
    (hfid : ∀ᵐ x ∂(volume.restrict (Ioi 0)),
      f x = D.J (D.mom fun p => D.S f p) x + D.U f x) : Recovers D k f := by
  obtain ⟨g, hg1, hg2, hlim, hgz⟩ := hK.lim f hf
  obtain ⟨hf1, hf2, -⟩ := hf
  have hΔ1 : FinNorm constructionVarpi (f - g) := hf1.sub hg1
  have hUΔ : ∀ᵐ x ∂(volume.restrict (Ioi 0)), (f - g) x = D.U (f - g) x := by
    filter_upwards [hfid, hgz, hK.usub f g hf1 hg1] with x h1 h2 h3
    rw [h3, Pi.sub_apply, h1, h2]
    ring
  obtain ⟨hU1, hU2⟩ := hK.usmall (f - g) hΔ1
  rw [← tn_congr_ae hUΔ] at hU1 hU2
  have hn1 := tn_nonneg constructionVarpi (f - g)
  have h0 : testNorm constructionVarpi (f - g) = 0 := by nlinarith
  rw [h0, mul_zero] at hU2
  have h0' : testNorm (tau D.d) (f - g) = 0 := le_antisymm hU2 (tn_nonneg _ _)
  intro σ hσ
  obtain ⟨hfσ, hgσ, hkσ, hσΔ⟩ : FinNorm σ f ∧ FinNorm σ g ∧ (∀ I z, FinNorm σ (k I z)) ∧
      testNorm σ (f - g) = 0 := by
    rcases hσ with rfl | hσ
    · exact ⟨hf1, hg1, hk.finv, h0⟩
    · rw [Set.mem_singleton_iff] at hσ
      subst hσ
      exact ⟨hf2, hg2, hk.fint, h0'⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim σ hσ)
    (fun s => tn_nonneg σ _) (fun s => ?_)
  rw [← sub_add_sub_cancel f g]
  refine (tn_add_le (hfσ.sub hgσ) (hgσ.sub (FinNorm.sum s fun I => hkσ I _))).trans ?_
  rw [hσΔ, zero_add]

theorem recovers {D : Data} {k : Idx → (Fin 2 → ℂ) →ₗ[ℝ] (ℝ → ℂ)} {CK δ δ' : ℝ}
    (hL : 2 ≤ D.L) (hU : UGood D δ') (hk : KHyp D k CK) (hK : KLim D k δ) (hδ : δ ≤ 1 / 2)
    (hAb : D.A * D.b = 1) {CA Cb η : ℝ} (hA : ∀ m : ℕ, ‖D.A m‖ ≤ CA * m)
    (hb : ∀ n : ℕ, 1 ≤ n → ‖D.b n‖ ≤ Cb * (n : ℝ) ^ η) (hη : η < 3) {f : ℝ → ℂ}
    (hf : Sample D.d f) (hR : ∀ x > 0, D.R f x = -f x) : Recovers D k f := by
  refine recovers_of hk hK hδ hf ?_
  obtain ⟨hf1, -, C, hC⟩ := hf
  filter_upwards [D.U_summ_ae hU hf1.2 hf1.1, ae_restrict_mem measurableSet_Ioi] with x hE hx
  exact f_eq_JU D hAb hA hb hη hC hR _ (fun y hy => D.S_ident hL hA hC hR (Or.inr hy)) hx hE

end Selberg.Interpolation
