module

public import B0110.WindowUpper
public import B0110.WindowLower
public import B0110.RenyiConstants
public import B0042.Main

@[expose] public section

namespace B0110

open Matrix Complex B0042 B0042.Statements Statements
open scoped ComplexOrder ENNReal

noncomputable section

section Scaling

theorem norm_inv_mul_le {c b : ℝ} (hc : 0 < c) {w : ℂ} (h : ‖w‖ ≤ c * b) :
    ‖(c : ℂ)⁻¹ * w‖ ≤ b := by
  rw [norm_mul, norm_inv, Complex.norm_of_nonneg hc.le]
  calc c⁻¹ * ‖w‖ ≤ c⁻¹ * (c * b) := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hc.le)
    _ = b := inv_mul_cancel_left₀ hc.ne' b

theorem norm_conj_inv_mul_le {c b : ℝ} (hc : 0 < c) {w : ℂ} (h : ‖w‖ ≤ c * b) :
    ‖(starRingEnd ℂ) ((c : ℂ)⁻¹ * w)‖ ≤ b := by
  rw [Complex.norm_conj]
  exact norm_inv_mul_le hc h

end Scaling

section PureState

variable {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ}

def PowerSumBound {T : Type} [Fintype T] [DecidableEq T] {n : ℕ}
    (A : Matrix (Fin n → T) (Fin n → T) ℂ) (α : ℝ≥0∞) (h δ : ℝ) : Prop :=
  (1 < α → ∀ γ : ℝ, 1 < γ → (α ≠ ⊤ → γ ≤ α.toReal) →
    ∑ i, eigenvalues A i ^ γ ≤ Real.exp (-((γ - 1) * (n * (h - δ))))) ∧
  (α < 1 → ∀ γ : ℝ, 0 < γ → γ < 1 → α.toReal ≤ γ →
    ∑ i, eigenvalues A i ^ γ ≤ Real.exp ((1 - γ) * (n * (h + δ))))

theorem window_bound (X Y : Finset κ) {ψ : Idx d → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) {K L : ℝ}
    (hKpos : 0 < K) (hK : LogRatioLE (eig (idxEquiv X) ψ) K)
    (hL : ∀ j, eigval Y ψ j ≠ 0 → -Real.log (eigval Y ψ j) ≤ L) {β : ℝ≥0∞} (hβ : β ≠ 1)
    (hJ : (modularCommutator X Y ψ).re ≠ 0) {n : ℕ}
    {σ : Matrix (Fin n → Idx d) (Fin n → Idx d) ℂ} (hσ : σ.PosSemidef)
    {δ : ℝ}
    (hY : PowerSumBound (B0031.margOf (piProdEquiv (idxEquiv Y) n) σ) β (entropy Y ψ) δ)
    (hδ : δ ≤ windowSlack K L (modularCommutator X Y ψ).re β (Fintype.card (IdxIn d X))
      (Fintype.card (IdxIn d Y))) :
    let J := (modularCommutator X Y ψ).re
    let DX := Fintype.card (IdxIn d X)
    let D := Fintype.card (IdxIn d Y)
    windowCenter K L J β DX D ≠ 0 ∧ 0 < windowRadius K L J β DX D ∧
      windowRadius K L J β DX D ≤ |windowCenter K L J β DX D| / 2 ∧
      0 < windowGain K L J β DX D ∧ 0 ≤ windowSlack K L J β DX D ∧
      ∀ t : ℝ, |t - windowCenter K L J β DX D| ≤ windowRadius K L J β DX D →
        ‖overlap (idxEquiv X) ψ σ (t * I)‖ ≤ Real.sqrt (overlap (idxEquiv X) ψ σ 0).re *
          Real.exp (-(n * windowGain K L J β DX D)) := by
  intro J DX D
  obtain ⟨hL0, hLabs⟩ := log_abs_le_of_bound Y hψ hL
  have hDpos : 0 < D := card_pos_of_unit (idxEquiv Y) hψ
  rcases lt_or_gt_of_ne hβ with hlt | hgt
  · have hθ := lowerTime_pos (DX := DX) hKpos hJ hL0
    have hs := lowerExponent_pos (DX := DX) hKpos hJ hL0 hlt
    have hJabs : 0 < |J| := abs_pos.2 hJ
    set θ := lowerTime K L J DX with hθ_def
    set s := lowerExponent K L J β DX with hs_def
    have hc : windowCenter K L J β DX D = if 0 < J then θ else -θ := by
      rw [windowCenter, ite_eq_right (not_lt.2 hlt.le)]
    have hcabs : |windowCenter K L J β DX D| = θ := by
      rw [hc]
      split_ifs <;> simp [abs_of_pos hθ]
    have hcJ : windowCenter K L J β DX D * J = θ * |J| := by
      rw [hc]
      split_ifs with hJ0
      · rw [abs_of_pos hJ0]
      · rw [abs_of_neg (lt_of_le_of_ne (not_lt.1 hJ0) hJ)]
        ring
    rw [windowRadius_of_lt_one hlt, windowGain_of_lt_one hlt, windowSlack_of_lt_one hlt]
    rw [windowSlack_of_lt_one hlt] at hδ
    have hΔ1 : 0 < 3 * θ * |J| / 16 :=
      div_pos (mul_pos (mul_pos (by norm_num) hθ) hJabs) (by norm_num)
    refine ⟨fun h => by rw [h, abs_zero] at hcabs; linarith, half_pos hθ,
      by rw [hcabs], div_pos (mul_pos hs hΔ1) two_pos, (div_pos hΔ1 two_pos).le, fun t ht => ?_⟩
    have hγ0 : 0 < 1 / (1 + 2 * s) := div_pos one_pos (by linarith)
    have hγ1 : 1 / (1 + 2 * s) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    have hYs := hY.2 hlt (1 / (1 + 2 * s)) hγ0 hγ1 (toReal_le_lowerExponent hlt hs)
    exact norm_overlap_window_lower X Y hψ hKpos hK hL0 hLabs hθ (min_le_left _ _)
      (min_le_right _ _) hs (lowerExponent_le K L J β DX) (lowerExponent_le_time K L J β DX)
      hcabs hcJ ht hσ hYs hδ
  · obtain ⟨ht₀, hΔ, hdrop⟩ := entropy_drop_of_commutator X Y hψ hKpos hK hL hJ
    have hΔ' := upperDrop_pos (β := β) hgt hΔ hDpos
    set Δ' := upperDrop K L J β DX D with hΔ'_def
    have hs := sExp_pos hΔ' hDpos
    have hτ := tau_pos hKpos ht₀ hΔ' hDpos
    rw [windowCenter_of_one_lt hgt, windowRadius_of_one_lt hgt, windowGain_of_one_lt hgt,
      windowSlack_of_one_lt hgt]
    rw [windowSlack_of_one_lt hgt] at hδ
    refine ⟨ht₀, hτ, (min_le_left _ _).trans (min_le_left _ _),
      div_pos (mul_pos hs hΔ') (by norm_num), (div_pos hΔ' (by norm_num)).le, fun t ht => ?_⟩
    have hdrop' : shannon (bornProb (idxEquiv Y) (eigv (idxEquiv Y) ψ)
        (modularFlow (idxEquiv X) ψ (t0 K L J DX D))) ≤ entropy Y ψ - Δ' := by
      have := upperDrop_le K L J β DX D
      linarith
    have hs1 := sExp_le Δ' D
    have h12 : 0 < 1 - 2 * sExp Δ' D := by linarith
    have hγ1 : 1 < 1 / (1 - 2 * sExp Δ' D) := by
      rw [lt_div_iff₀ h12]
      linarith
    have hγβ : β ≠ ⊤ → 1 / (1 - 2 * sExp Δ' D) ≤ β.toReal := by
      intro htop
      have hb := one_lt_toReal hgt htop
      have h2 := sExp_upperDrop_le (K := K) (L := L) (J := J) (DX := DX) (β := β) htop hDpos
      have h3 : 1 / β.toReal ≤ 1 - 2 * sExp Δ' D := by
        have h4 : (β.toReal - 1) / β.toReal = 1 - 1 / β.toReal := by field_simp
        linarith
      calc 1 / (1 - 2 * sExp Δ' D) ≤ 1 / (1 / β.toReal) :=
            one_div_le_one_div_of_le (div_pos one_pos (by linarith)) h3
        _ = β.toReal := one_div_one_div _
    have hYs := hY.1 hgt _ hγ1 hγβ
    exact norm_overlap_window_upper (idxEquiv X) (idxEquiv Y) hψ hKpos hK (isONB_eigv _ ψ) hΔ'
      hdrop' hσ hYs hδ t ht

theorem re_ofReal_mul_conj (c : ℝ) (z : ℂ) : (-((c : ℂ) * starRingEnd ℂ z)).re = -(c * z.re) := by
  rw [Complex.neg_re, Complex.re_ofReal_mul, Complex.conj_re]

theorem ofReal_mul_quarter (a y : ℝ) :
    ((4 * a : ℝ) : ℂ) * (1 / 4 + y * I) = (a : ℂ) + ((4 * a * y : ℝ) : ℂ) * I := by
  push_cast
  ring

theorem neg_ofReal_mul_conj_quarter (a y : ℝ) :
    -(((4 * a : ℝ) : ℂ) * starRingEnd ℂ (1 / 4 + y * I)) =
      ((-a : ℝ) : ℂ) + ((4 * a * y : ℝ) : ℂ) * I := by
  rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_div₀, map_one, map_ofNat]
  push_cast
  ring

theorem ofReal_mul_axis (a t : ℝ) :
    ((4 * a : ℝ) : ℂ) * ((t : ℂ) * I) = ((4 * a * t : ℝ) : ℂ) * I := by
  push_cast
  ring

theorem neg_ofReal_mul_conj_axis (a t : ℝ) :
    -(((4 * a : ℝ) : ℂ) * starRingEnd ℂ ((t : ℂ) * I)) = ((4 * a * t : ℝ) : ℂ) * I := by
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem norm_inv_mul_self {O : ℝ} (hO : 0 < O) : ‖(Real.sqrt O : ℂ)⁻¹ * (O : ℂ)‖ = Real.sqrt O := by
  rw [norm_mul, norm_inv, Complex.norm_of_nonneg (Real.sqrt_nonneg O),
    Complex.norm_of_nonneg hO.le]
  calc (Real.sqrt O)⁻¹ * O = (Real.sqrt O)⁻¹ * (Real.sqrt O * Real.sqrt O) := by
        rw [Real.mul_self_sqrt hO.le]
    _ = Real.sqrt O := inv_mul_cancel_left₀ (Real.sqrt_pos.2 hO).ne' _

theorem pure_state_renyi (X Y : Finset κ) {ψ : Idx d → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) {K L : ℝ}
    (hKpos : 0 < K) (hK : LogRatioLE (eig (idxEquiv X) ψ) K)
    (hL : ∀ j, eigval Y ψ j ≠ 0 → -Real.log (eigval Y ψ j) ≤ L) {α β : ℝ≥0∞} (hα : α ≠ 1)
    (hβ : β ≠ 1) (hJ : (modularCommutator X Y ψ).re ≠ 0) {n : ℕ}
    {σ : Matrix (Fin n → Idx d) (Fin n → Idx d) ℂ} (hσ : σ.PosSemidef) (htr : σ.trace.re ≤ 1) :
    let J := (modularCommutator X Y ψ).re
    let DX := Fintype.card (IdxIn d X)
    let D := Fintype.card (IdxIn d Y)
    PowerSumBound (B0031.margOf (piProdEquiv (idxEquiv X) n) σ) α (entropy X ψ)
        (renyiSlack K L J α β DX D) →
      PowerSumBound (B0031.margOf (piProdEquiv (idxEquiv Y) n) σ) β (entropy Y ψ)
        (renyiSlack K L J α β DX D) →
      (star (tpow ψ n) ⬝ᵥ (σ *ᵥ tpow ψ n)).re ≤
        Real.exp (-(2 * renyiRate K L J α β DX D * n)) := by
  intro J DX D hX hY
  obtain ⟨him, hre⟩ := B0031.quad_real hσ (tpow ψ n)
  rcases hre.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact (Real.exp_pos _).le
  set O := (star (tpow ψ n) ⬝ᵥ (σ *ᵥ tpow ψ n)).re with hO_def
  have hs : 0 < Real.sqrt O := Real.sqrt_pos.2 hpos
  have hov : overlap (idxEquiv X) ψ σ 0 = (O : ℂ) := by
    rw [overlap_zero]
    exact Complex.ext (Complex.ofReal_re _).symm (by rw [Complex.ofReal_im, him])
  have hO : (overlap (idxEquiv X) ψ σ 0).re = O := by rw [hov, Complex.ofReal_re]
  have ha0 := lineExponent_pos hα
  have ha1 := lineExponent_le α
  obtain ⟨hc0, hτw, hτw2, hg, hδw0, hwb⟩ :=
    window_bound X Y hψ hKpos hK hL hβ hJ hσ hY (min_le_left _ _)
  set a := lineExponent α with ha_def
  set tw := windowCenter K L J β DX D with htw_def
  set τw := windowRadius K L J β DX D with hτw_def
  set g := windowGain K L J β DX D with hg_def
  set τ' := renyiWidth K L J α β DX D with hτ'_def
  set γ' := renyiGrowth K L J α β DX D with hγ'_def
  set r' := renyiRadius K L J α β DX D with hr'_def
  set δ := renyiSlack K L J α β DX D with hδ_def
  have ha0' : a ≠ 0 := ha0.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h4a : 0 < 4 * a := by linarith
  have hτ'eq : τ' = min τw (a / Real.pi) / (4 * a) := rfl
  have hγ'eq : γ' = 5 * g * τ' * Real.exp (-(4 * Real.pi * |tw / (4 * a)|)) := rfl
  have hδeq : δ = min (windowSlack K L J β DX D) (γ' / (8 * a)) := rfl
  have hr'eq : r' = min (min (τ' / 16) (γ' / (4 * (4 * a * K) ^ 2))) (1 / (2 * (4 * a * K))) :=
    rfl
  have hτ' : 0 < τ' := by
    rw [hτ'eq]
    exact div_pos (lt_min hτw (div_pos ha0 Real.pi_pos)) h4a
  have hτ'1 : τ' ≤ |tw / (4 * a)| / 2 := by
    rw [abs_div, abs_of_pos h4a, hτ'eq]
    calc min τw (a / Real.pi) / (4 * a) ≤ τw / (4 * a) :=
          div_le_div_of_nonneg_right (min_le_left _ _) h4a.le
      _ ≤ |tw| / 2 / (4 * a) := div_le_div_of_nonneg_right hτw2 h4a.le
      _ = |tw| / (4 * a) / 2 := by ring
  have hτ'2 : τ' ≤ 1 / (4 * Real.pi) := by
    rw [hτ'eq]
    calc min τw (a / Real.pi) / (4 * a) ≤ a / Real.pi / (4 * a) :=
          div_le_div_of_nonneg_right (min_le_right _ _) h4a.le
      _ = 1 / (4 * Real.pi) := by field_simp
  have hγ' : 0 < γ' := by
    rw [hγ'eq]
    exact mul_pos (mul_pos (mul_pos (by norm_num) hg) hτ') (Real.exp_pos _)
  have hδ0 : 0 ≤ δ := by
    rw [hδeq]
    exact le_min hδw0 (div_nonneg hγ'.le (by linarith))
  have hδ' : 4 * a * δ ≤ γ' / 2 := by
    have h1 : δ ≤ γ' / (8 * a) := by rw [hδeq]; exact min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 h4a.le
    calc 4 * a * δ ≤ 4 * a * (γ' / (8 * a)) := h2
      _ = γ' / 2 := by field_simp; ring
  have hK' : 0 < 4 * a * K := mul_pos h4a hKpos
  have hK'0 : 4 * a * K ≠ 0 := hK'.ne'
  have hr' : 0 < r' := by
    rw [hr'eq]
    exact lt_min (lt_min (div_pos hτ' (by norm_num))
      (div_pos hγ' (mul_pos four_pos (pow_pos hK' 2)))) (div_pos one_pos (mul_pos two_pos hK'))
  have hr'1 : r' ≤ τ' / 16 := by
    rw [hr'eq]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hr'2 : r' * (4 * a * K) ^ 2 ≤ γ' / 4 := by
    have h : r' ≤ γ' / (4 * (4 * a * K) ^ 2) := by
      rw [hr'eq]
      exact (min_le_left _ _).trans (min_le_right _ _)
    calc r' * (4 * a * K) ^ 2 ≤ γ' / (4 * (4 * a * K) ^ 2) * (4 * a * K) ^ 2 :=
          mul_le_mul_of_nonneg_right h (sq_nonneg _)
      _ = γ' / 4 := by field_simp
  have hr'3 : 2 * r' * (4 * a * K) ≤ 1 := by
    have h : r' ≤ 1 / (2 * (4 * a * K)) := by
      rw [hr'eq]
      exact min_le_right _ _
    calc 2 * r' * (4 * a * K) ≤ 2 * (1 / (2 * (4 * a * K))) * (4 * a * K) := by
          have := mul_le_mul_of_nonneg_right h hK'.le
          nlinarith
      _ = 1 := by field_simp
  have htw' : tw / (4 * a) ≠ 0 := div_ne_zero hc0 h4a.ne'
  have hwin : ∀ t : ℝ, |t - tw / (4 * a)| ≤ τ' →
      ‖overlap (idxEquiv X) ψ σ (((4 * a * t : ℝ) : ℂ) * I)‖ ≤
        Real.sqrt O * Real.exp (-(n * g)) := by
    intro t ht
    rw [← hO]
    refine hwb (4 * a * t) ?_
    have h1 : |4 * a * t - tw| = 4 * a * |t - tw / (4 * a)| := by
      rw [show 4 * a * t - tw = (4 * a) * (t - tw / (4 * a)) by field_simp, abs_mul,
        abs_of_pos h4a]
    rw [h1]
    calc 4 * a * |t - tw / (4 * a)| ≤ 4 * a * τ' := mul_le_mul_of_nonneg_left ht h4a.le
      _ = min τw (a / Real.pi) := by rw [hτ'eq]; field_simp
      _ ≤ τw := min_le_left _ _
  have hlin0 : ∀ w : ℂ, ‖overlap (idxEquiv X) ψ σ w‖ ≤ Real.sqrt O * Real.exp (n * (K * |w.re|)) :=
    fun w => by rw [← hO]; exact norm_overlap_le_abs (idxEquiv X) hψ hK hσ htr w
  have hquad0 : ∀ w : ℂ, 2 * |w.re| * K ≤ 1 →
      ‖overlap (idxEquiv X) ψ σ w‖ ≤ Real.sqrt O * Real.exp (n * (K ^ 2 * w.re ^ 2)) :=
    by
      intro w hw
      rw [← hO]
      exact norm_overlap_le (idxEquiv X) ψ hσ htr (sum_eig_exp_le_quad (idxEquiv X) hψ hK hw)
  have hfinal : ∀ f : ℂ → ℂ, Differentiable ℂ f → ‖f 0‖ = Real.sqrt O →
      (∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ Real.exp (n * (4 * a * K) * z.re)) →
      (∀ z : ℂ, z.re ≤ 0 → 2 * |z.re| * (4 * a * K) ≤ 1 →
        ‖f z‖ ≤ Real.exp (n * (4 * a * K) ^ 2 * z.re ^ 2)) →
      (∀ y : ℝ, ‖f (1 / 4 + y * I)‖ ≤ Real.exp (n * (4 * a * δ) / 4)) →
      (∀ t : ℝ, |t - tw / (4 * a)| ≤ τ' → ‖f (t * I)‖ ≤ Real.exp (-(n * g))) →
      O ≤ Real.exp (-(2 * renyiRate K L J α β DX D * n)) := by
    intro f hf h0f hlin hquad hright hint
    have hpl := phragmen_lindelof_bound n (4 * a * K) g (4 * a * δ) (tw / (4 * a)) τ' r' γ' hK'
      hg htw' hτ' hτ'1 hτ'2 hγ'eq (mul_nonneg h4a.le hδ0) hδ' hr' hr'1 hr'2 hr'3 f hf hlin
      hquad hright
      hint
    rw [h0f] at hpl
    have hc : renyiRate K L J α β DX D = γ' * r' / 32 := rfl
    calc O = Real.sqrt O * Real.sqrt O := (Real.mul_self_sqrt hpos.le).symm
      _ ≤ Real.exp (-(n * (γ' * r' / 32))) * Real.exp (-(n * (γ' * r' / 32))) :=
          mul_self_le_mul_self (Real.sqrt_nonneg _) hpl
      _ = Real.exp (-(2 * renyiRate K L J α β DX D * n)) := by
          rw [← Real.exp_add, hc]
          congr 1
          ring
  rcases lt_or_gt_of_ne hα with hαlt | hαgt
  · have hγ0 : 0 < 1 / (1 + 2 * a) := div_pos one_pos (by linarith)
    have hγ1 : 1 / (1 + 2 * a) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    have hXs := hX.2 hαlt _ hγ0 hγ1 (lineExponent_lower hαlt)
    refine hfinal (fun z => starRingEnd ℂ ((Real.sqrt O : ℂ)⁻¹ *
      overlap (idxEquiv X) ψ σ (-(((4 * a : ℝ) : ℂ) * starRingEnd ℂ z)))) ?_ ?_ ?_ ?_ ?_ ?_
    · intro z
      have hd : Differentiable ℂ fun w => (Real.sqrt O : ℂ)⁻¹ *
          overlap (idxEquiv X) ψ σ (-(((4 * a : ℝ) : ℂ) * w)) :=
        ((overlap_differentiable (idxEquiv X) ψ σ).comp
          ((differentiable_id.const_mul _).neg)).const_mul _
      have h := (hd ((starRingEnd ℂ) z)).conj_conj
      rw [Complex.conj_conj] at h
      exact h
    · simp only [map_zero, mul_zero, neg_zero, hov, Complex.norm_conj]
      exact norm_inv_mul_self hpos
    · intro z hz
      refine norm_conj_inv_mul_le hs ((hlin0 _).trans (le_of_eq ?_))
      rw [re_ofReal_mul_conj, abs_neg, abs_mul, abs_of_pos h4a, abs_of_nonneg hz]
      congr 2
      ring
    · intro z hz hz2
      have hw : 2 * |(-(((4 * a : ℝ) : ℂ) * starRingEnd ℂ z)).re| * K ≤ 1 := by
        rw [re_ofReal_mul_conj, abs_neg, abs_mul, abs_of_pos h4a]
        nlinarith
      refine norm_conj_inv_mul_le hs ((hquad0 _ hw).trans (le_of_eq ?_))
      rw [re_ofReal_mul_conj]
      congr 2
      ring
    · intro y
      refine norm_conj_inv_mul_le hs ?_
      rw [neg_ofReal_mul_conj_quarter]
      refine ((norm_overlap_line_lower (idxEquiv X) hψ hσ ha0 ha1 hXs (4 * a * y)).trans
        (le_of_eq ?_))
      rw [hO]
      congr 2
      ring
    · intro t ht
      refine norm_conj_inv_mul_le hs ?_
      rw [neg_ofReal_mul_conj_axis]
      exact hwin t ht
  · have hγ1 : 1 < 1 / (1 - 2 * a) := by
      rw [lt_div_iff₀ (by linarith)]
      linarith
    have hXs := hX.1 hαgt _ hγ1 (lineExponent_upper hαgt)
    refine hfinal (fun z => (Real.sqrt O : ℂ)⁻¹ *
      overlap (idxEquiv X) ψ σ (((4 * a : ℝ) : ℂ) * z)) ?_ ?_ ?_ ?_ ?_ ?_
    · exact ((overlap_differentiable (idxEquiv X) ψ σ).comp
        (differentiable_id.const_mul _)).const_mul _
    · simp only [mul_zero, hov]
      exact norm_inv_mul_self hpos
    · intro z hz
      refine norm_inv_mul_le hs ((hlin0 _).trans (le_of_eq ?_))
      rw [Complex.re_ofReal_mul, abs_mul, abs_of_pos h4a, abs_of_nonneg hz]
      congr 2
      ring
    · intro z hz hz2
      have hw : 2 * |(((4 * a : ℝ) : ℂ) * z).re| * K ≤ 1 := by
        rw [Complex.re_ofReal_mul, abs_mul, abs_of_pos h4a]
        nlinarith
      refine norm_inv_mul_le hs ((hquad0 _ hw).trans (le_of_eq ?_))
      rw [Complex.re_ofReal_mul]
      congr 2
      ring
    · intro y
      refine norm_inv_mul_le hs ?_
      rw [ofReal_mul_quarter]
      refine ((norm_overlap_line_upper (idxEquiv X) hψ hσ ha0 ha1 hXs (4 * a * y)).trans
        (le_of_eq ?_))
      rw [hO]
      congr 2
      ring
    · intro t ht
      refine norm_inv_mul_le hs ?_
      rw [ofReal_mul_axis]
      exact hwin t ht

end PureState

end

end B0110
