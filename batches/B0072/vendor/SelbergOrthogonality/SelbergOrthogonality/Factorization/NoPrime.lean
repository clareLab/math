module

public import SelbergOrthogonality.Factorization.Surgery
public import SelbergOrthogonality.Factorization

@[expose] public section

noncomputable section
open Filter Finset Real
open scoped Topology ComplexConjugate
namespace Selberg

theorem choose_weight {l : ℝ} (hl : 0 < l) : ∃ D : ℝ, 2 < D ∧ ∀ k : ℕ, D ≠ k * l := by
  by_cases h : ∃ k : ℕ, (5 / 2 : ℝ) = k * l
  · obtain ⟨k0, hk0⟩ := h
    refine ⟨5 / 2 + l / 2, by linarith, fun k hk => ?_⟩
    have h2 : ((2 * k : ℕ) : ℝ) * l = ((2 * k0 + 1 : ℕ) : ℝ) * l := by
      push_cast; linarith
    have := mul_right_cancel₀ hl.ne' h2
    have := Nat.cast_injective this
    omega
  · push Not at h
    exact ⟨5 / 2, by norm_num, h⟩

theorem choose_shift (x : ℝ) : ∃ u : ℝ, 0 ≤ u ∧ ∀ k : ℕ, -x + u ≠ -k := by
  by_cases h : ∃ k : ℕ, x = k
  · obtain ⟨k0, hk0⟩ := h
    refine ⟨1 / 2, by norm_num, fun k hk => ?_⟩
    have h2 : ((2 * k0 : ℕ) : ℝ) = ((2 * k + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have := Nat.cast_injective h2
    omega
  · push Not at h
    refine ⟨0, le_rfl, fun k hk => h k ?_⟩
    linarith

theorem dslope_mul_zeros {g h : ℂ → ℂ} {z : ℂ} (hz : z.re ≤ 0) (hgz : g z = 0)
    (hg : ∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2)
    (hh : ∀ s : ℂ, 0 < s.re → s.re < 1 → h s = 0 → s.re = 1 / 2) :
    ∀ s : ℂ, 0 < s.re → s.re < 1 → dslope g z s * h s = 0 → s.re = 1 / 2 := by
  intro s h1 h2 h0
  have hsz : s ≠ z := by intro e; rw [e] at h1; linarith
  rw [dslope_of_ne _ hsz, slope_def_field] at h0
  rcases mul_eq_zero.mp h0 with h0 | h0
  · rcases div_eq_zero_iff.mp h0 with h0 | h0
    · rw [hgz, sub_zero] at h0
      exact hg s h1 h2 h0
    · exact absurd (sub_eq_zero.mp h0) hsz
  · exact hh s h1 h2 h0

theorem RiemannHypothesis.of_mul {a : Coeff} {A : Archimedean} {m : ℕ} {g h : ℂ → ℂ} {z : ℂ}
    (hc : Continuation a A m (fun s => dslope g z s * h s)) (hz : z.re ≤ 0) (hgz : g z = 0)
    (hg : ∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2)
    (hh : ∀ s : ℂ, 0 < s.re → s.re < 1 → h s = 0 → s.re = 1 / 2) : RiemannHypothesis a :=
  ⟨A, m, _, hc, dslope_mul_zeros hz hgz hg hh⟩

theorem noprime_core {P : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ} (hP : SelbergClass P)
    (hc : Continuation P A m g) (h1 : P ≠ 1) :
    ∃ F G K : Coeff, SelbergClass F ∧ SelbergClass G ∧ SelbergClass K ∧ F * G = P * K ∧
      (∀ c, SelbergClass c → F ≠ P * c) ∧ (∀ c, SelbergClass c → G ≠ P * c) ∧
      RiemannHypothesis G ∧ RiemannHypothesis K ∧
      ((∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2) → RiemannHypothesis F) := by
  have hM : Member P := (member_iff_selbergClass P).mpr hP
  have hr : A.r ≠ 0 := by
    intro hr0
    apply h1
    apply hc.unit_of_zero_degree hM
    unfold Archimedean.degree
    have : IsEmpty (Fin A.r) := by rw [hr0]; infer_instance
    simp
  set j0 : Fin A.r := ⟨0, Nat.pos_of_ne_zero hr⟩
  set l := A.weight j0 with hl_def
  have hl : 0 < l := A.hw j0
  set μ := A.shift j0 with hμ_def
  have hμ : 0 ≤ μ.re := A.hs j0
  set β := (1 + μ.re) / l with hβ_def
  have hβ : 0 < β := by positivity
  set T := -μ.im / l with hT_def
  set z : ℂ := -(β : ℂ) + T * Complex.I with hz_def
  have hz : (l : ℂ) * z + μ = -1 := by
    apply Complex.ext <;> simp [hz_def, hβ_def, hT_def] <;> field_simp <;> ring
  set z' : ℂ := z - ((1 / l : ℝ) : ℂ) with hz'_def
  have hz' : (l : ℂ) * z' + μ = -2 := by
    have e : (l : ℂ) * z' + μ = ((l : ℂ) * z + μ) - (l : ℂ) * ((1 / l : ℝ) : ℂ) := by
      rw [hz'_def]; ring
    rw [e, hz, Complex.ofReal_div, Complex.ofReal_one,
      mul_one_div_cancel (Complex.ofReal_ne_zero.mpr hl.ne')]
    ring
  have hzre : z.re < 0 := by
    simp [hz_def]; exact hβ
  have hz're : z'.re < 0 := by
    have e : z'.re = -β - 1 / l := by simp [hz'_def, hz_def]
    rw [e]; linarith [div_pos one_pos hl]
  have hgz : g z = 0 := hc.zero_of_pole j0 hzre 1 (by push_cast; exact hz)
  have hgz' : g z' = 0 := hc.zero_of_pole j0 hz're 2 (by push_cast; exact hz')
  obtain ⟨D, hD2, hDl⟩ := choose_weight hl
  have hD : 0 < D := by linarith
  obtain ⟨u1, hu1, hu1k⟩ := choose_shift (D * β)
  have hu2 : 0 ≤ D * β := by positivity
  obtain ⟨Q1, ⟨X1⟩⟩ := (aux_exists hD2 hu1 (fun _ : Fin 1 => β) (fun _ => hβ)).exists
  obtain ⟨Q2, ⟨X2⟩⟩ := (aux_exists hD2 hu2 (Fin.elim0 : Fin 0 → ℝ) (fun j => j.elim0)).exists
  set E := twistI T X1.coeff with hE_def
  set H := twistI T X2.coeff with hH_def
  have hE : Polar E (X1.arch hu1 hD T) z (X1.hT T) := by
    exact X1.polar rfl (fun _ => hβ) hu1 hD T
  have hH : Continuation H (X2.arch hu2 hD T) 0 (X2.hT T) := X2.continuation rfl hu2 hD T
  have hzT : z - T * Complex.I = -(β : ℂ) := by rw [hz_def]; ring
  have hEz : X1.hT T z ≠ 0 := by
    unfold AuxProduct.hT
    rw [hzT]
    apply X1.h_ne
    · simp; linarith
    · intro k hk
      apply hu1k k
      have := congrArg Complex.re hk
      simp at this
      linarith
  have hHz : X2.hT T z = 0 := by
    unfold AuxProduct.hT
    rw [hzT]
    apply X2.h_zero (k := 0)
    push_cast
    ring
  have hHz' : X2.hT T z' ≠ 0 := by
    unfold AuxProduct.hT
    have hzT' : z' - T * Complex.I = -(β : ℂ) - ((1 / l : ℝ) : ℂ) := by rw [hz'_def, ← hzT]; ring
    rw [hzT']
    apply X2.h_ne
    · simp; nlinarith [hβ, inv_pos.mpr hl]
    · intro k hk
      apply hDl k
      have := congrArg Complex.re hk
      simp at this
      field_simp at this
      linarith
  have hE1 : E 1 = 1 := by simp [hE_def, AuxProduct.coeff, cmult_one]
  have hH1 : H 1 = 1 := by simp [hH_def, AuxProduct.coeff, cmult_one]
  have hEr : Ramanujan E := twistI_ramanujan X1.coeff_ramanujan T
  have hHr : Ramanujan H := twistI_ramanujan X2.coeff_ramanujan T
  have hEe : GlobalEuler E := globalEuler_of_local (twistI_mult X1.coeff_mult T) hEr
    (twistI_euler X1.coeff_euler T)
  have hHe : GlobalEuler H := globalEuler_of_local (twistI_mult X2.coeff_mult T) hHr
    (twistI_euler X2.coeff_euler T)
  have hEnot : ¬ SelbergClass E := hE.not_selbergClass hEz (by linarith)
  set B1 := X1.arch hu1 hD T
  set K1 : ℂ := (l : ℂ)⁻¹ * (2 : ℂ) ^ μ / (Real.sqrt π : ℂ) with hK1_def
  have hK1 : K1 ≠ 0 := by
    rw [hK1_def]
    refine div_ne_zero (mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hl.ne'))
      (Complex.cpow_ne_zero_iff.mpr (.inl two_ne_zero)))
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr pi_pos).ne')
  have hK1i : K1⁻¹ ≠ 0 := inv_ne_zero hK1
  set A1 := A.surgery B1 j0 (2 ^ l) (rpow_pos_of_pos two_pos l) (fun _ : Fin 2 => l / 2)
    ![μ / 2, (μ + 3) / 2] (fun _ => by positivity)
    (by intro i; fin_cases i <;> simp <;> linarith)
    (A.root * B1.root * (K1⁻¹ / conj K1⁻¹))
    (by rw [norm_mul, norm_mul, A.hr, B1.hr, norm_div_conj hK1i]; ring)
  have hPE : Continuation (P * E) A1 m (fun s => dslope g z s * X1.hT T s) := by
    refine hc.absorb hE hgz hzre.le hK1i (fun s h1 h2 => ?_) rfl
    apply A.surgery_factor B1 j0 _ _ _ _ _ _ _ _ hK1
    have hs : 0 < ((l : ℂ) * s + μ).re := by
      simp only [Complex.add_re, Complex.re_ofReal_mul]
      positivity
    exact gamma_duplicate hl hz hs
  set B2 := X2.arch hu2 hD T
  have hB2r : B2.r = 1 := by simp [B2, AuxProduct.arch, Archimedean.ofFamily]
  set j2 : Fin B2.r := ⟨0, by rw [hB2r]; exact one_pos⟩
  have hw2 : B2.weight j2 = D := rfl
  have hs2 : B2.shift j2 = ((D * β : ℝ) : ℂ) - T * D * Complex.I := rfl
  have hz2 : (D : ℂ) * z + B2.shift j2 = 0 := by
    rw [hs2, hz_def]; push_cast; ring
  set A2 := B2.surgery B1 j2 1 one_pos (fun _ : Unit => D) (fun _ => B2.shift j2 + 1)
    (fun _ => hD) (fun _ => by rw [hs2]; simp; positivity)
    (B2.root * B1.root * (((D : ℂ)⁻¹)⁻¹ / conj ((D : ℂ)⁻¹)⁻¹))
    (by rw [norm_mul, norm_mul, B2.hr, B1.hr,
      norm_div_conj (inv_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hD.ne')))]; ring)
  have hHE : Continuation (H * E) A2 0 (fun s => dslope (X2.hT T) z s * X1.hT T s) := by
    refine hH.absorb hE hHz hzre.le
      (inv_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hD.ne'))) (fun s h1 h2 => ?_) rfl
    apply B2.surgery_factor B1 j2 _ _ _ _ _ _ _ _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr hD.ne'))
    rw [hw2]
    apply gamma_shift_one hD hz2
    intro h0
    have := congrArg Complex.re h0
    rw [hs2] at this
    simp at this
    nlinarith
  have hPEs : SelbergClass (P * E) := selbergClass_mul_of hP.1 hE1 hP.2.1 hEr hP.2.2.1 hEe hPE
  have hHs : SelbergClass H := ⟨hH1, hHr, hHe, _, _, _, hH⟩
  have hHEs : SelbergClass (H * E) := selbergClass_mul_of hH1 hE1 hHr hEr hHe hEe hHE
  have hEstrip : ∀ s : ℂ, 0 < s.re → s.re < 1 → X1.hT T s = 0 → s.re = 1 / 2 :=
    fun s h1 _ h0 => X1.hT_strip_zero hu1 hD T h1 h0
  have hHstrip : ∀ s : ℂ, 0 < s.re → s.re < 1 → X2.hT T s = 0 → s.re = 1 / 2 :=
    fun s h1 _ h0 => X2.hT_strip_zero hu2 hD T h1 h0
  refine ⟨P * E, H, H * E, hPEs, hHs, hHEs, by ring, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hcS heq
    apply hEnot
    rw [mul_left_cancel_of_one hP.1 heq]
    exact hcS
  · intro c hcS
    obtain ⟨_, _, _, C, k, f, hcf⟩ := hcS
    exact not_dvd_of_eval hc hH hcf (by linarith) hgz' hHz'
  · exact ⟨_, _, _, hH, hHstrip⟩
  · exact RiemannHypothesis.of_mul hHE hzre.le hHz hHstrip hEstrip
  · intro hg
    exact RiemannHypothesis.of_mul hPE hzre.le hgz hg hEstrip

end Selberg
