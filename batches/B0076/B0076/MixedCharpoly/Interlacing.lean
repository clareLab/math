module

public import B0076.MixedCharpoly.Affine
public import B0076.MixedCharpoly.LargestRoot

@[expose] public section

namespace B0076

open Polynomial Matrix Function Filter Topology
open scoped ComplexConjugate ComplexOrder

variable {n σ : Type} [Fintype n] [DecidableEq n] [Fintype σ] [DecidableEq σ]

theorem evalAt_pderiv_update_sum (H : Matrix n n ℂ) (A : σ → Matrix n n ℂ) (i₀ : σ)
    (L : List σ) (hL : i₀ ∉ L) {Ω : Type} (s : Finset Ω) (t : Ω → ℂ) (B : Ω → Matrix n n ℂ)
    (x : ℂ) :
    evalAt (MvPolynomial.pderiv i₀ (prodOneSubPderiv L
      (detPoly H (update A i₀ (∑ ω ∈ s, t ω • B ω))))) x 0 =
      ∑ ω ∈ s, t ω * evalAt (MvPolynomial.pderiv i₀
        (prodOneSubPderiv L (detPoly H (update A i₀ (B ω))))) x 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h := evalAt_pderiv_update_smul H A i₀ 0 L hL 0 x
    rw [smul_zero, zero_mul] at h
    exact h
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, evalAt_pderiv_update_add H A i₀ _ _ L hL x,
      evalAt_pderiv_update_smul H A i₀ _ L hL, ih]

omit [Fintype n] [DecidableEq n] [Fintype σ] in
theorem posSemidef_update {A : σ → Matrix n n ℂ} (hA : ∀ j, (A j).PosSemidef) (i₀ : σ)
    {M : Matrix n n ℂ} (hM : M.PosSemidef) : ∀ j, (update A i₀ M j).PosSemidef := by
  intro j
  by_cases hj : j = i₀
  · subst hj
    rw [update_self]
    exact hM
  · rw [update_of_ne hj]
    exact hA j

theorem exists_summand_root_bound [Nonempty n] {A : σ → Matrix n n ℂ}
    (hA : ∀ j, (A j).PosSemidef) (i₀ : σ) {L : List σ} (hL : i₀ ∉ L) {Ω : Type} [Fintype Ω]
    {t : Ω → ℝ} (ht : ∀ ω, 0 ≤ t ω) (ht1 : ∑ ω, t ω = 1) {B : Ω → Matrix n n ℂ}
    (hB : ∀ ω, (B ω).PosSemidef) {ρ : ℝ}
    (hρ : ∀ x : ℝ, ρ < x → evalAt (prodOneSubPderiv (i₀ :: L)
      (detPoly 0 (update A i₀ (∑ ω, (t ω : ℂ) • B ω)))) x 0 ≠ 0) :
    ∃ ω, 0 < t ω ∧ ∀ x : ℝ, ρ < x →
      evalAt (prodOneSubPderiv (i₀ :: L) (detPoly 0 (update A i₀ (B ω)))) x 0 ≠ 0 := by
  have hN : 0 < Fintype.card n := Fintype.card_pos
  have hstab : ∀ M : Matrix n n ℂ, M.PosSemidef →
      IsStable (prodOneSubPderiv L (detPoly 0 (update A i₀ M))) := fun M hM =>
    (isStable_detPoly isHermitian_zero (posSemidef_update hA i₀ hM)).prodOneSubPderiv L
  have hreal : ∀ M : Matrix n n ℂ, M.PosSemidef →
      IsRealMvPolynomial (prodOneSubPderiv L (detPoly 0 (update A i₀ M))) := fun M hM =>
    (isRealMvPolynomial_detPoly isHermitian_zero
      fun j => (posSemidef_update hA i₀ hM j).isHermitian).prodOneSubPderiv L
  have hmon : ∀ M : Matrix n n ℂ,
      IsMonicInX (prodOneSubPderiv L (detPoly 0 (update A i₀ M))) (Fintype.card n) :=
    fun M => (isMonicInX_detPoly 0 _).prodOneSubPderiv L
  have hAbar : (∑ ω, (t ω : ℂ) • B ω).PosSemidef :=
    posSemidef_sum _ fun ω _ => (hB ω).smul (Complex.zero_le_real.mpr (ht ω))
  have hνeval : ∀ (M : Matrix n n ℂ) (x : ℂ),
      evalAt (prodOneSubPderiv L (detPoly 0 (update A i₀ M))) x 0 =
        (specializeVars (prodOneSubPderiv L (detPoly 0 (update A i₀ 0))) 0).eval x := by
    intro M x
    rw [evalAt_prodOneSubPderiv_update_zero_zero 0 A i₀ M L hL x, eval_specializeVars]
  obtain ⟨ν, hνdef⟩ : ∃ ν : ℂ[X],
      ν = specializeVars (prodOneSubPderiv L (detPoly 0 (update A i₀ 0))) 0 := ⟨_, rfl⟩
  rw [← hνdef] at hνeval
  have hνmon := (hmon 0).monic 0
  rw [← hνdef] at hνmon
  have hνr : IsRealPolynomial ν := by
    have := (hreal 0 PosSemidef.zero).specializeVars 0
    rwa [ofReal_zero_fun, ← hνdef] at this
  have hνroots : ∀ w, ν.IsRoot w → w.im = 0 := by
    have := specializeVars_isRoot_im (hstab 0 PosSemidef.zero) (hreal 0 PosSemidef.zero) 0
    rwa [ofReal_zero_fun, ← hνdef] at this
  have hratio : ∀ M : Matrix n n ℂ, M.PosSemidef →
      IsProperPosition (specializeVars (MvPolynomial.pderiv i₀
        (prodOneSubPderiv L (detPoly 0 (update A i₀ M)))) 0) ν := by
    intro M hM w hw
    rw [eval_specializeVars, ← hνeval M w]
    exact (hstab M hM).im_pderiv_mul_conj_nonpos i₀ hw fun k => by simp
  have har : ∀ M : Matrix n n ℂ, M.PosSemidef →
      IsRealPolynomial (specializeVars (MvPolynomial.pderiv i₀
        (prodOneSubPderiv L (detPoly 0 (update A i₀ M)))) 0) := by
    intro M hM
    have := ((hreal M hM).pderiv i₀).specializeVars 0
    rwa [ofReal_zero_fun] at this
  have hadeg : ∀ M : Matrix n n ℂ, (specializeVars (MvPolynomial.pderiv i₀
      (prodOneSubPderiv L (detPoly 0 (update A i₀ M)))) 0).natDegree < ν.natDegree := by
    intro M
    rw [hνmon.2]
    by_contra hle
    rw [not_lt] at hle
    by_cases h0 : specializeVars (MvPolynomial.pderiv i₀
        (prodOneSubPderiv L (detPoly 0 (update A i₀ M)))) 0 = 0
    · rw [h0, natDegree_zero] at hle
      omega
    · exact h0 (leadingCoeff_eq_zero.mp ((hmon M).coeff_pderiv i₀ 0 _ hle))
  have hroots_ne : ν.roots ≠ 0 := by
    intro h
    have := IsAlgClosed.card_roots_eq_natDegree (p := ν)
    rw [h, hνmon.2] at this
    simp at this
    omega
  have hne : (ν.roots.map Complex.re).toFinset.Nonempty := by
    obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero hroots_ne
    exact ⟨r.re, Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ hr)⟩
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℝ, M₀ = (ν.roots.map Complex.re).toFinset.max' hne := ⟨_, rfl⟩
  have hle : ∀ w, ν.IsRoot w → w.re ≤ M₀ := fun w hw => by
    rw [hM₀]
    exact Finset.le_max' _ _ (Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _
      ((mem_roots hνmon.1.ne_zero).mpr hw)))
  have hνM₀ : ν.eval (M₀ : ℂ) = 0 := by
    have hmem := Finset.max'_mem _ hne
    rw [← hM₀] at hmem
    obtain ⟨r, hr, hre⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hmem)
    have hroot := (mem_roots hνmon.1.ne_zero).mp hr
    have : r = ((M₀ : ℝ) : ℂ) := Complex.ext (by simpa using hre) (by simp [hνroots r hroot])
    rw [← this]
    exact hroot
  have hνpos : ∀ x : ℝ, M₀ < x → 0 < (ν.eval (x : ℂ)).re := by
    intro x hx
    obtain ⟨P, hP, he⟩ := eval_ofReal_eq_of_roots_lt hνmon.1.ne_zero hνr hνroots
      fun w hw => (hle w hw).trans_lt hx
    rw [he, Complex.ofReal_re, hνmon.1.leadingCoeff, Complex.one_re, one_mul]
    exact hP
  have hroots_lt : ∀ x : ℝ, M₀ < x → ∀ w, ν.IsRoot w → w.re < x :=
    fun x hx w hw => (hle w hw).trans_lt hx
  have hval : ∀ (M : Matrix n n ℂ) (x : ℝ),
      evalAt (prodOneSubPderiv (i₀ :: L) (detPoly 0 (update A i₀ M))) x 0 =
        ν.eval (x : ℂ) - (specializeVars (MvPolynomial.pderiv i₀
          (prodOneSubPderiv L (detPoly 0 (update A i₀ M)))) 0).eval (x : ℂ) := by
    intro M x
    rw [prodOneSubPderiv_cons, evalAt_sub, hνeval, eval_specializeVars]
  have hfullpos : ∀ M : Matrix n n ℂ, M.PosSemidef → ∀ x₁ : ℝ,
      (∀ x : ℝ, x₁ ≤ x →
        evalAt (prodOneSubPderiv (i₀ :: L) (detPoly 0 (update A i₀ M))) x 0 ≠ 0) →
      0 < (evalAt (prodOneSubPderiv (i₀ :: L) (detPoly 0 (update A i₀ M))) x₁ 0).re := by
    intro M hM x₁ h
    have hs := (isStable_detPoly isHermitian_zero
      (posSemidef_update hA i₀ hM)).prodOneSubPderiv (i₀ :: L)
    have hr := (isRealMvPolynomial_detPoly isHermitian_zero
      fun j => (posSemidef_update hA i₀ hM j).isHermitian).prodOneSubPderiv (i₀ :: L)
    have hm := (isMonicInX_detPoly 0 (update A i₀ M)).prodOneSubPderiv (i₀ :: L)
    have := evalAt_re_pos hs hr hm 0 (x₁ := x₁) (by rw [ofReal_zero_fun]; exact h) le_rfl
    rwa [ofReal_zero_fun] at this
  have hgnonneg : ∀ M : Matrix n n ℂ, M.PosSemidef → ∀ x : ℝ, M₀ < x →
      0 ≤ ((specializeVars (MvPolynomial.pderiv i₀
        (prodOneSubPderiv L (detPoly 0 (update A i₀ M)))) 0).eval (x : ℂ) /
          ν.eval (x : ℂ)).re := fun M hM x hx =>
    (hratio M hM).ratio_nonneg hνmon.1.ne_zero (har M hM) hνr hνroots (hadeg M)
      (hroots_lt x hx)
  have hganti : ∀ M : Matrix n n ℂ, M.PosSemidef → ∀ x₀ x₁ : ℝ, M₀ < x₀ → x₀ ≤ x₁ →
      ((specializeVars (MvPolynomial.pderiv i₀
        (prodOneSubPderiv L (detPoly 0 (update A i₀ M)))) 0).eval (x₁ : ℂ) /
          ν.eval (x₁ : ℂ)).re ≤
      ((specializeVars (MvPolynomial.pderiv i₀
        (prodOneSubPderiv L (detPoly 0 (update A i₀ M)))) 0).eval (x₀ : ℂ) /
          ν.eval (x₀ : ℂ)).re := by
    intro M hM x₀ x₁ hx₀ hx₁
    obtain ⟨h1, h2⟩ := (hratio M hM).ratio_sub_ratio hνmon.1.ne_zero (har M hM) hνr hνroots
      (hroots_lt x₀ hx₀) hx₁
    have := mul_nonneg (sub_nonneg.mpr hx₁) (neg_nonneg.mpr h1)
    linarith
  have hlamre : ∀ M : Matrix n n ℂ, M.PosSemidef → ∀ x : ℝ, M₀ < x →
      ((specializeVars (MvPolynomial.pderiv i₀
        (prodOneSubPderiv L (detPoly 0 (update A i₀ M)))) 0).eval (x : ℂ)).re =
      (ν.eval (x : ℂ)).re * ((specializeVars (MvPolynomial.pderiv i₀
        (prodOneSubPderiv L (detPoly 0 (update A i₀ M)))) 0).eval (x : ℂ) /
          ν.eval (x : ℂ)).re := by
    intro M hM x hx
    rw [div_re_of_im_eq_zero ((har M hM).eval_ofReal_im x) (hνr.eval_ofReal_im x),
      mul_div_cancel₀ _ (hνpos x hx).ne']
  have hlamM₀ : ∀ M : Matrix n n ℂ, M.PosSemidef →
      0 ≤ ((specializeVars (MvPolynomial.pderiv i₀
        (prodOneSubPderiv L (detPoly 0 (update A i₀ M)))) 0).eval (M₀ : ℂ)).re := by
    intro M hM
    have hc : Continuous fun x : ℝ => ((specializeVars (MvPolynomial.pderiv i₀
        (prodOneSubPderiv L (detPoly 0 (update A i₀ M)))) 0).eval (x : ℂ)).re :=
      Complex.continuous_re.comp ((Polynomial.continuous _).comp Complex.continuous_ofReal)
    refine ge_of_tendsto ((hc.tendsto M₀).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall (s := Set.Ioi M₀) fun x hx => ?_)
    rw [hlamre M hM x hx]
    exact mul_nonneg (hνpos x hx).le (hgnonneg M hM x hx)
  have hρM₀ : M₀ ≤ ρ := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 := hfullpos _ hAbar M₀ fun x hx => hρ x (lt_of_lt_of_le hlt hx)
    rw [hval, hνM₀, zero_sub, Complex.neg_re] at h1
    have := hlamM₀ _ hAbar
    linarith
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hT : (Finset.univ.filter fun ω => 0 < t ω).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    have : ∑ ω, t ω = 0 :=
      Finset.sum_eq_zero fun ω _ => le_antisymm (not_lt.mp (h (Finset.mem_univ ω))) (ht ω)
    linarith
  have hchoose : ∀ ω, 0 < t ω → ∃ x : ℝ, ρ < x ∧
      evalAt (prodOneSubPderiv (i₀ :: L) (detPoly 0 (update A i₀ (B ω)))) x 0 = 0 := by
    intro ω hω
    have := hno ω hω
    simp only [not_forall, not_not] at this
    obtain ⟨x, hx, h⟩ := this
    exact ⟨x, hx, h⟩
  choose! X hXρ hX0 using hchoose
  obtain ⟨xs, hxs⟩ : ∃ xs : ℝ, xs = (Finset.univ.filter fun ω => 0 < t ω).inf' hT X := ⟨_, rfl⟩
  have hxsρ : ρ < xs := by
    rw [hxs, Finset.lt_inf'_iff]
    intro ω hω
    exact hXρ ω (Finset.mem_filter.mp hω).2
  have hxsle : ∀ ω, 0 < t ω → xs ≤ X ω := fun ω hω => by
    rw [hxs]
    exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hω⟩)
  have hxsM₀ : M₀ < xs := lt_of_le_of_lt hρM₀ hxsρ
  have hone : ∀ ω, 0 < t ω → 1 ≤ ((specializeVars (MvPolynomial.pderiv i₀
      (prodOneSubPderiv L (detPoly 0 (update A i₀ (B ω))))) 0).eval (xs : ℂ) /
        ν.eval (xs : ℂ)).re := by
    intro ω hω
    have hXM₀ : M₀ < X ω := lt_of_lt_of_le hxsM₀ (hxsle ω hω)
    refine le_trans (le_of_eq ?_) (hganti (B ω) (hB ω) xs (X ω) hxsM₀ (hxsle ω hω))
    have h0 := hX0 ω hω
    rw [hval, sub_eq_zero] at h0
    rw [← h0, div_self (fun h => by
      have := hνpos (X ω) hXM₀
      rw [h, Complex.zero_re] at this
      exact lt_irrefl _ this), Complex.one_re]
  have hsum := evalAt_pderiv_update_sum 0 A i₀ L hL Finset.univ (fun ω => (t ω : ℂ)) B (xs : ℂ)
  have hlin : ((specializeVars (MvPolynomial.pderiv i₀
      (prodOneSubPderiv L (detPoly 0 (update A i₀ (∑ ω, (t ω : ℂ) • B ω))))) 0).eval (xs : ℂ) /
        ν.eval (xs : ℂ)).re =
      ∑ ω, t ω * ((specializeVars (MvPolynomial.pderiv i₀
        (prodOneSubPderiv L (detPoly 0 (update A i₀ (B ω))))) 0).eval (xs : ℂ) /
          ν.eval (xs : ℂ)).re := by
    rw [eval_specializeVars, hsum, Finset.sum_div, Complex.re_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [mul_div_assoc, Complex.re_ofReal_mul, eval_specializeVars]
  have hge : 1 ≤ ((specializeVars (MvPolynomial.pderiv i₀
      (prodOneSubPderiv L (detPoly 0 (update A i₀ (∑ ω, (t ω : ℂ) • B ω))))) 0).eval (xs : ℂ) /
        ν.eval (xs : ℂ)).re := by
    rw [hlin, ← ht1]
    refine Finset.sum_le_sum fun ω _ => ?_
    rcases (ht ω).eq_or_lt with h | h
    · rw [← h, zero_mul]
    · exact le_mul_of_one_le_right (ht ω) (hone ω h)
  have hpos := hfullpos _ hAbar xs fun x hx => hρ x (lt_of_lt_of_le hxsρ hx)
  rw [hval, Complex.sub_re, hlamre _ hAbar xs hxsM₀] at hpos
  have hνxs := hνpos xs hxsM₀
  nlinarith

end B0076
