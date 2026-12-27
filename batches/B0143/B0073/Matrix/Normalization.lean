module

public import B0073.Matrix.Range
public import B0073.Graph.Potential

@[expose] public section

namespace B0073

open Finset Matrix
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem re_mul_of_im_eq_zero {a b : ℂ} (ha : a.im = 0) (hb : b.im = 0) :
    (a * b).re = a.re * b.re ∧ (a * b).im = 0 := by
  simp [Complex.mul_re, Complex.mul_im, ha, hb]

theorem norm_le_conj_inv {R L G H X : Matrix n n ℂ} (hR : R = G * Gᴴ)
    (hL : L = H * Hᴴ) (hG : G.det ≠ 0) (hH : H.det ≠ 0) (c : ℝ)
    (h : ∀ x y, ‖star x ⬝ᵥ (X *ᵥ y)‖ ≤ c * (√(hermitianForm R x) * √(hermitianForm L y)))
    (u w : n → ℂ) :
    ‖star u ⬝ᵥ ((G⁻¹ * X * Hᴴ⁻¹) *ᵥ w)‖ ≤
      c * (√(hermitianForm 1 u) * √(hermitianForm 1 w)) := by
  have hG1 : Gᴴ * G⁻¹ᴴ = 1 := by
    rw [← conjTranspose_mul, nonsing_inv_mul G (isUnit_iff_ne_zero.2 hG), conjTranspose_one]
  have hH1 : Hᴴ * Hᴴ⁻¹ = 1 := by
    refine mul_nonsing_inv _ ?_
    rw [det_conjTranspose, isUnit_iff_ne_zero]
    exact star_ne_zero.2 hH
  have e1 : Gᴴ *ᵥ (G⁻¹ᴴ *ᵥ u) = u := by rw [mulVec_mulVec, hG1, one_mulVec]
  have e2 : Hᴴ *ᵥ (Hᴴ⁻¹ *ᵥ w) = w := by rw [mulVec_mulVec, hH1, one_mulVec]
  have e3 : star (G⁻¹ᴴ *ᵥ u) ⬝ᵥ (X *ᵥ (Hᴴ⁻¹ *ᵥ w)) =
      star u ⬝ᵥ ((G⁻¹ * X * Hᴴ⁻¹) *ᵥ w) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec_eq_conjTranspose G⁻¹]
  have := h (G⁻¹ᴴ *ᵥ u) (Hᴴ⁻¹ *ᵥ w)
  rw [hR, hL, hermitianForm_mul_conjTranspose, hermitianForm_mul_conjTranspose, e1, e2, e3]
    at this
  exact this

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq A] [DecidableEq V]

omit [DecidableEq A] in
theorem det_lower_bound (l : A → ℝ) (M : A → Matrix n n ℂ) (A₀ : Finset A) (d : n → ℝ)
    (hd : ∀ j, 0 < d j) (hA₀ : ∑ a ∈ A₀, ((l a : ℂ) • M a) = diagonal fun j => (d j : ℂ))
    (F : A → Matrix n n ℂ × Matrix n n ℂ)
    (hF : ∀ a, IsFeasiblePair ((l a : ℂ) • M a) (F a).1 (F a).2) :
    (∏ j, d j) ^ 2 ≤ (∑ a, (F a).1).det.re * (∑ a, (F a).2).det.re := by
  set R := ∑ a, (F a).1
  set L := ∑ a, (F a).2
  set D : Matrix n n ℂ := diagonal fun j => (d j : ℂ)
  have hRp : R.PosSemidef := posSemidef_sum univ fun a _ => (hF a).1
  have hLp : L.PosSemidef := posSemidef_sum univ fun a _ => (hF a).2.1
  have hsub : ∀ (S : A → Matrix n n ℂ), (∀ a, (S a).PosSemidef) → ∀ x,
      hermitianForm (∑ a ∈ A₀, S a) x ≤ hermitianForm (∑ a, S a) x := by
    intro S hS x
    rw [hermitianForm_sum, hermitianForm_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun a _ _ => hermitianForm_nonneg (hS a) x
  have hD : ∀ x y, ‖star x ⬝ᵥ (D *ᵥ y)‖ ≤ √(hermitianForm R x) * √(hermitianForm L y) := by
    intro x y
    rw [← hA₀, sum_mulVec, dotProduct_sum]
    refine (norm_sum_le _ _).trans ((sum_norm_le_of_feasible A₀ _ _ _ hF x y).trans ?_)
    exact mul_le_mul (Real.sqrt_le_sqrt (hsub _ (fun a => (hF a).1) x))
      (Real.sqrt_le_sqrt (hsub _ (fun a => (hF a).2.1) y)) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
  have hDe : ∀ j (y : n → ℂ), D *ᵥ Pi.single j 1 = Pi.single j (d j : ℂ) ∧
      star (Pi.single j (1 : ℂ)) ⬝ᵥ (D *ᵥ y) = (d j : ℂ) * y j := by
    intro j y
    constructor
    · ext i
      by_cases h : i = j
      · subst h
        simp [D, mulVec, dotProduct, diagonal_apply]
      · simp [D, mulVec, dotProduct, diagonal_apply, h]
    · simp [D, mulVec, dotProduct, diagonal_apply, Pi.single_apply]
  have hRd : R.det ≠ 0 := by
    intro h0
    obtain ⟨x, hx0, hRx⟩ := (exists_mulVec_eq_zero_iff).2 h0
    apply hx0
    ext j
    have h1 := hD x (Pi.single j 1)
    have hq : hermitianForm R x = 0 := by
      rw [hermitianForm, hRx, dotProduct_zero, Complex.zero_re]
    rw [hq, Real.sqrt_zero, zero_mul, (hDe j x).1, dotProduct_single] at h1
    have h2 : star (x j) * (d j : ℂ) = 0 := norm_le_zero_iff.1 h1
    rcases mul_eq_zero.1 h2 with h3 | h3
    · simpa using h3
    · exact absurd (Complex.ofReal_eq_zero.1 h3) (hd j).ne'
  have hLd : L.det ≠ 0 := by
    intro h0
    obtain ⟨y, hy0, hLy⟩ := (exists_mulVec_eq_zero_iff).2 h0
    apply hy0
    ext j
    have h1 := hD (Pi.single j 1) y
    have hq : hermitianForm L y = 0 := by
      rw [hermitianForm, hLy, dotProduct_zero, Complex.zero_re]
    rw [hq, Real.sqrt_zero, mul_zero, (hDe j y).2] at h1
    have h2 : (d j : ℂ) * y j = 0 := norm_le_zero_iff.1 h1
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd (Complex.ofReal_eq_zero.1 h3) (hd j).ne'
    · simpa using h3
  obtain ⟨G, hRG, hG⟩ := exists_mul_conjTranspose_of_posSemidef hRp hRd
  obtain ⟨H, hLH, hH⟩ := exists_mul_conjTranspose_of_posSemidef hLp hLd
  set Z := G⁻¹ * D * Hᴴ⁻¹
  have hZ : ∀ u w, ‖star u ⬝ᵥ (Z *ᵥ w)‖ ≤ √(hermitianForm 1 u) * √(hermitianForm 1 w) := by
    intro u w
    have := norm_le_conj_inv hRG hLH hG hH 1 (fun x y => by
      rw [one_mul]; exact hD x y) u w
    rwa [one_mul] at this
  have hZp : (Z * Zᴴ).PosSemidef := posSemidef_self_mul_conjTranspose Z
  have hZle : ∀ u, hermitianForm (Z * Zᴴ) u ≤ hermitianForm 1 u := by
    intro u
    rw [hermitianForm_mul_conjTranspose]
    set w := Zᴴ *ᵥ u
    have h1 : hermitianForm 1 w ≤ ‖star u ⬝ᵥ (Z *ᵥ w)‖ := by
      rw [dotProduct_mulVec_eq_conjTranspose, hermitianForm, one_mulVec]
      exact Complex.re_le_norm _
    have h2 := h1.trans (hZ u w)
    have ha := Real.sqrt_nonneg (hermitianForm 1 w)
    have hb := Real.sqrt_nonneg (hermitianForm 1 u)
    have hw := Real.sq_sqrt (hermitianForm_one_nonneg w)
    have hu := Real.sq_sqrt (hermitianForm_one_nonneg u)
    have h3 : √(hermitianForm 1 w) ≤ √(hermitianForm 1 u) := by nlinarith
    nlinarith
  have hdet1 := det_re_le_one hZp hZle
  have hDZ : D = G * Z * Hᴴ := by
    simp only [Z]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv G (isUnit_iff_ne_zero.2 hG),
      Matrix.one_mul, Matrix.mul_assoc, nonsing_inv_mul _ (by
        rw [det_conjTranspose, isUnit_iff_ne_zero]; exact star_ne_zero.2 hH), Matrix.mul_one]
  have hkey : (D * Dᴴ).det = (Z * Zᴴ).det * R.det * L.det := by
    rw [hRG, hLH, hDZ]
    simp only [det_mul, det_conjTranspose, star_mul', star_star]
    ring
  have hDD : (D * Dᴴ).det = (((∏ j, d j) ^ 2 : ℝ) : ℂ) := by
    simp only [D, det_mul, det_conjTranspose, det_diagonal]
    rw [← Complex.ofReal_prod, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, sq]
  have hR0 := det_im_of_posSemidef hRp
  have hL0 := det_im_of_posSemidef hLp
  have hZ0 := det_im_of_posSemidef hZp
  have e1 := re_mul_of_im_eq_zero hZ0 hR0
  have e2 := re_mul_of_im_eq_zero e1.2 hL0
  have hval : (∏ j, d j) ^ 2 = (Z * Zᴴ).det.re * R.det.re * L.det.re := by
    have := congrArg Complex.re (hDD.symm.trans hkey)
    rw [Complex.ofReal_re, e2.1, e1.1] at this
    exact this
  rw [hval]
  have hRn := det_re_nonneg_of_posSemidef hRp
  have hLn := det_re_nonneg_of_posSemidef hLp
  have hZn := det_re_nonneg_of_posSemidef hZp
  calc (Z * Zᴴ).det.re * R.det.re * L.det.re ≤ 1 * R.det.re * L.det.re := by gcongr
    _ = R.det.re * L.det.re := by ring

omit [DecidableEq n] in
theorem norm_le_of_circulation {ends : A → V × V} {l γ : A → ℝ} (hl : ∀ a, 0 < l a)
    (hcyc : ∀ (k : ℕ) (c : Fin (k + 1) → A) (v : Fin (k + 1) → V), IsCycle ends c v →
      ∀ i, γ (c i) ≤ ∑ j, l (c j))
    {M : A → Matrix n n ℂ} (hM : IsCirculation ends M) (F : A → Matrix n n ℂ × Matrix n n ℂ)
    (hF : ∀ a, IsFeasiblePair ((l a : ℂ) • M a) (F a).1 (F a).2) (a : A) (hγ : 0 < γ a)
    (x y : n → ℂ) :
    ‖star x ⬝ᵥ (((l a : ℂ) • M a) *ᵥ y)‖ ≤
      l a / γ a * (√(hermitianForm (∑ b, (F b).1) x) * √(hermitianForm (∑ b, (F b).2) y)) := by
  let g : Matrix n n ℂ →+ ℂ :=
    { toFun := fun X => star x ⬝ᵥ (X *ᵥ y)
      map_zero' := by simp
      map_add' := fun X Y => by simp [add_mulVec, dotProduct_add] }
  have hsm : ∀ b, ‖star x ⬝ᵥ (((l b : ℂ) • M b) *ᵥ y)‖ = l b * ‖g (M b)‖ := by
    intro b
    simp only [g, AddMonoidHom.coe_mk, ZeroHom.coe_mk, smul_mulVec, dotProduct_smul,
      smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hl b).le]
  have h1 := norm_le_of_cycles hl hcyc (hM.map g) a
  have h3 := sum_norm_le_of_feasible univ _ _ _ hF x y
  simp only [hsm] at h3 ⊢
  rw [div_mul_eq_mul_div, le_div_iff₀ hγ]
  nlinarith [hl a, norm_nonneg (g (M a))]

theorem exists_feasible_step {ends : A → V × V} {l γ : A → ℝ} (hl : ∀ a, 0 < l a)
    (hγ : ∀ a, 0 < γ a)
    (hcyc : ∀ (k : ℕ) (c : Fin (k + 1) → A) (v : Fin (k + 1) → V), IsCycle ends c v →
      ∀ i, γ (c i) ≤ ∑ j, l (c j))
    {M : A → Matrix n n ℂ} (hM : IsCirculation ends M) (F : A → Matrix n n ℂ × Matrix n n ℂ)
    (hF : ∀ a, IsFeasiblePair ((l a : ℂ) • M a) (F a).1 (F a).2)
    (hdR : (∑ a, (F a).1).det ≠ 0) (hdL : (∑ a, (F a).2).det ≠ 0) :
    ∃ F' : A → Matrix n n ℂ × Matrix n n ℂ,
      (∀ a, IsFeasiblePair ((l a : ℂ) • M a) (F' a).1 (F' a).2) ∧
      (∑ a, (F' a).1).det.re * (∑ a, (F' a).2).det.re ≤
        ((∑ a, l a / γ a * (M a).rank) / Fintype.card n) ^ Fintype.card n *
          (∑ a, (F a).1).det.re *
        (((∑ a, l a / γ a * (M a).rank) / Fintype.card n) ^ Fintype.card n *
          (∑ a, (F a).2).det.re) := by
  set R := ∑ a, (F a).1
  set L := ∑ a, (F a).2
  set W := ∑ a, l a / γ a * (M a).rank
  set m := Fintype.card n
  have hRp : R.PosSemidef := posSemidef_sum univ fun a _ => (hF a).1
  have hLp : L.PosSemidef := posSemidef_sum univ fun a _ => (hF a).2.1
  obtain ⟨G, hRG, hG⟩ := exists_mul_conjTranspose_of_posSemidef hRp hdR
  obtain ⟨H, hLH, hH⟩ := exists_mul_conjTranspose_of_posSemidef hLp hdL
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.2 hG
  have hHu : IsUnit Hᴴ.det := by
    rw [det_conjTranspose, isUnit_iff_ne_zero]
    exact star_ne_zero.2 hH
  set s : A → ℝ := fun a => l a / γ a
  have hs : ∀ a, 0 ≤ s a := fun a => (div_pos (hl a) (hγ a)).le
  set B : A → Matrix n n ℂ := fun a => G⁻¹ * M a * Hᴴ⁻¹
  have hB : ∀ a u w, ‖star u ⬝ᵥ (((l a : ℂ) • B a) *ᵥ w)‖ ≤
      s a * √(hermitianForm 1 u) * √(hermitianForm 1 w) := by
    intro a u w
    have := norm_le_conj_inv hRG hLH hG hH (s a)
      (fun x y => norm_le_of_circulation hl hcyc hM F hF a (hγ a) x y) u w
    rw [mul_assoc (s a)]
    simpa only [B, Matrix.mul_smul, Matrix.smul_mul] using this
  choose P hP using fun a => exists_rangeProjection (B a)
  choose P' hP' using fun a => exists_rangeProjection (B a)ᴴ
  have hXP : ∀ a, P a * ((l a : ℂ) • B a) = (l a : ℂ) • B a := fun a => by
    rw [Matrix.mul_smul, (hP a).2.2.1]
  have hXP' : ∀ a, ((l a : ℂ) • B a) * P' a = (l a : ℂ) • B a := fun a => by
    have h := congrArg conjTranspose (hP' a).2.2.1
    rw [conjTranspose_mul, conjTranspose_conjTranspose, (hP' a).1.isHermitian.eq] at h
    rw [Matrix.smul_mul, h]
  have hpair : ∀ a, IsFeasiblePair ((l a : ℂ) • B a) ((s a : ℂ) • P a) ((s a : ℂ) • P' a) :=
    fun a => isFeasiblePair_of_bound (hs a) (hB a) (hP a).1 (hP a).2.1 (hXP a) (hP' a).1
      (hP' a).2.1 (hXP' a)
  have hGB : ∀ a, G * ((l a : ℂ) • B a) * Hᴴ = (l a : ℂ) • M a := fun a => by
    simp only [B, Matrix.mul_smul, Matrix.smul_mul]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv G hGu, Matrix.one_mul,
      Matrix.mul_assoc, nonsing_inv_mul _ hHu, Matrix.mul_one]
  refine ⟨fun a => (G * ((s a : ℂ) • P a) * Gᴴ, H * ((s a : ℂ) • P' a) * Hᴴ),
    fun a => (hGB a) ▸ (hpair a).conj G H, ?_⟩
  have hrank : ∀ a, (B a).rank ≤ (M a).rank := fun a =>
    (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  have hside : ∀ (Q : A → Matrix n n ℂ) (K : Matrix n n ℂ), (∀ a, (Q a).PosSemidef) →
      (∀ a, (Q a).trace.re ≤ (M a).rank) →
      (∑ a, K * ((s a : ℂ) • Q a) * Kᴴ).det.re ≤ (W / m) ^ m * (K * Kᴴ).det.re := by
    intro Q K hQ hQr
    have hY : (∑ a, (s a : ℂ) • Q a).PosSemidef :=
      posSemidef_sum univ fun a _ => (hQ a).smul (Complex.zero_le_real.2 (hs a))
    rw [← Finset.sum_mul, ← Matrix.mul_sum, det_conj]
    have hKp : (K * Kᴴ).PosSemidef := posSemidef_self_mul_conjTranspose K
    rw [(re_mul_of_im_eq_zero (det_im_of_posSemidef hY) (det_im_of_posSemidef hKp)).1]
    refine mul_le_mul_of_nonneg_right ((det_re_le_of_posSemidef hY).trans ?_)
      (det_re_nonneg_of_posSemidef hKp)
    have htr : (∑ a, (s a : ℂ) • Q a).trace.re ≤ W := by
      rw [trace_sum, Complex.re_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      exact mul_le_mul_of_nonneg_left (hQr a) (hs a)
    have h0 : 0 ≤ (∑ a, (s a : ℂ) • Q a).trace.re := by
      have := hY.trace_nonneg
      exact (Complex.nonneg_iff.1 this).1
    exact pow_le_pow_left₀ (div_nonneg h0 (Nat.cast_nonneg _))
      (div_le_div_of_nonneg_right htr (Nat.cast_nonneg _)) m
  have hL1 := hside P G (fun a => (hP a).1) (fun a => by
    rw [(hP a).2.2.2]; exact_mod_cast hrank a)
  have hR1 := hside P' H (fun a => (hP' a).1) (fun a => by
    rw [(hP' a).2.2.2, rank_conjTranspose]; exact_mod_cast hrank a)
  rw [← hRG] at hL1
  rw [← hLH] at hR1
  exact mul_le_mul hL1 hR1 (det_re_nonneg_of_posSemidef (posSemidef_sum univ fun a _ =>
    (((hP' a).1.smul (Complex.zero_le_real.2 (hs a))).mul_mul_conjTranspose_same H)))
    (mul_nonneg (pow_nonneg (div_nonneg (Finset.sum_nonneg fun a _ =>
      mul_nonneg (hs a) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) _)
      (det_re_nonneg_of_posSemidef hRp))

theorem card_le_sum_rank {ends : A → V × V} {l γ : A → ℝ} (hl : ∀ a, 0 < l a)
    (hγ : ∀ a, 0 < γ a)
    (hcyc : ∀ (k : ℕ) (c : Fin (k + 1) → A) (v : Fin (k + 1) → V), IsCycle ends c v →
      ∀ i, γ (c i) ≤ ∑ j, l (c j))
    {M : A → Matrix n n ℂ} (hM : IsCirculation ends M) (A₀ : Finset A) (d : n → ℝ)
    (hd : ∀ j, 0 < d j) (hA₀ : ∑ a ∈ A₀, ((l a : ℂ) • M a) = diagonal fun j => (d j : ℂ)) :
    (Fintype.card n : ℝ) ≤ ∑ a, l a / γ a * (M a).rank := by
  set W := ∑ a, l a / γ a * (M a).rank
  set m := Fintype.card n
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun a _ =>
    mul_nonneg (div_pos (hl a) (hγ a)).le (Nat.cast_nonneg _)
  by_contra hlt
  rw [not_le] at hlt
  have hm : (0 : ℝ) < m := hW0.trans_lt hlt
  have hm0 : m ≠ 0 := by
    intro h
    rw [h, Nat.cast_zero] at hm
    exact lt_irrefl _ hm
  set q := (W / m) ^ m
  have hq0 : 0 ≤ q := pow_nonneg (div_nonneg hW0 hm.le) m
  have hq1 : q < 1 := pow_lt_one₀ (div_nonneg hW0 hm.le) ((div_lt_one hm).2 hlt) hm0
  have hr1 : q * q < 1 := by nlinarith
  let Feas : (A → Matrix n n ℂ × Matrix n n ℂ) → Prop :=
    fun F => ∀ a, IsFeasiblePair ((l a : ℂ) • M a) (F a).1 (F a).2
  let val : (A → Matrix n n ℂ × Matrix n n ℂ) → ℝ :=
    fun F => (∑ a, (F a).1).det.re * (∑ a, (F a).2).det.re
  set κ := (∏ j, d j) ^ 2
  have hκ : 0 < κ := pow_pos (Finset.prod_pos fun j _ => hd j) 2
  have hlow : ∀ F, Feas F → κ ≤ val F := fun F hF => det_lower_bound l M A₀ d hd hA₀ F hF
  let F₀ : A → Matrix n n ℂ × Matrix n n ℂ := fun a => ((l a : ℂ) • (M a * (M a)ᴴ), (l a : ℂ) • 1)
  have hF₀ : Feas F₀ := fun a => isFeasiblePair_gram (M a) (hl a).le
  have hiter : ∀ k : ℕ, ∃ F, Feas F ∧ val F ≤ (q * q) ^ k * val F₀ := by
    intro k
    induction k with
    | zero => exact ⟨F₀, hF₀, by simp⟩
    | succ k ih =>
      obtain ⟨F, hF, hFv⟩ := ih
      have hpos := hκ.trans_le (hlow F hF)
      have hdR : (∑ a, (F a).1).det ≠ 0 := by
        intro h0
        simp only [val, h0, Complex.zero_re, zero_mul] at hpos
        exact lt_irrefl _ hpos
      have hdL : (∑ a, (F a).2).det ≠ 0 := by
        intro h0
        simp only [val, h0, Complex.zero_re, mul_zero] at hpos
        exact lt_irrefl _ hpos
      obtain ⟨F', hF', hF'v⟩ := exists_feasible_step hl hγ hcyc hM F hF hdR hdL
      refine ⟨F', hF', ?_⟩
      have h1 : val F' ≤ q * q * val F := by
        have : q * (∑ a, (F a).1).det.re * (q * (∑ a, (F a).2).det.re) = q * q * val F := by
          simp only [val]
          ring
        exact hF'v.trans this.le
      calc val F' ≤ q * q * val F := h1
        _ ≤ q * q * ((q * q) ^ k * val F₀) :=
          mul_le_mul_of_nonneg_left hFv (mul_nonneg hq0 hq0)
        _ = (q * q) ^ (k + 1) * val F₀ := by ring
  have hv0 : 0 < val F₀ := hκ.trans_le (hlow F₀ hF₀)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hκ hv0) hr1
  obtain ⟨F, hF, hFv⟩ := hiter k
  have := (hlow F hF).trans hFv
  rw [lt_div_iff₀ hv0] at hk
  exact absurd this (not_le.2 hk)

end B0073
