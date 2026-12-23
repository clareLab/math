module

public import B0076.Kraus.Basic
public import B0076.MixedCharpoly.LargestRoot
public import B0076.MixedCharpoly.RootBound
public import B0076.Polynomial.RootLocation
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

namespace B0076

open Polynomial Matrix
open scoped ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]

theorem posDef_smul_one_sub_of_det_ne_zero {H : Matrix n n ℂ} (hH : H.IsHermitian) {ρ : ℝ}
    (h : ∀ x : ℝ, ρ < x → det ((x : ℂ) • (1 : Matrix n n ℂ) - H) ≠ 0) {x : ℝ} (hx : ρ < x) :
    ((x : ℂ) • (1 : Matrix n n ℂ) - H).PosDef := by
  have hs := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  have hU0 : (hH.eigenvectorUnitary : Matrix n n ℂ) * star (hH.eigenvectorUnitary : Matrix n n ℂ) =
      1 := Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
  obtain ⟨U, hUdef⟩ : ∃ U : Matrix n n ℂ, U = hH.eigenvectorUnitary := ⟨_, rfl⟩
  obtain ⟨l, hldef⟩ : ∃ l : n → ℝ, l = hH.eigenvalues := ⟨_, rfl⟩
  rw [← hUdef, ← hldef] at hs
  rw [← hUdef] at hU0
  have hfac : ∀ t : ℝ, (t : ℂ) • (1 : Matrix n n ℂ) - H =
      U * diagonal (fun i => ((t - l i : ℝ) : ℂ)) * star U := by
    intro t
    have e : (t : ℂ) • (1 : Matrix n n ℂ) = U * ((t : ℂ) • (1 : Matrix n n ℂ)) * star U := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU0]
    conv_lhs => rw [e, hs]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  have hdet : ∀ t : ℝ, det ((t : ℂ) • (1 : Matrix n n ℂ) - H) = ((∏ i, (t - l i) : ℝ) : ℂ) := by
    intro t
    rw [hfac t, det_mul, det_mul, mul_right_comm, ← det_mul, hU0, det_one, one_mul,
      det_diagonal, Complex.ofReal_prod]
  have hle : ∀ i, l i ≤ ρ := by
    intro i
    by_contra hlt
    rw [not_le] at hlt
    refine h _ hlt ?_
    rw [hdet, Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), Complex.ofReal_zero]
  rw [hfac x, star_eq_conjTranspose]
  refine PosDef.mul_mul_conjTranspose_same (posDef_diagonal_iff.mpr fun i => ?_) ?_
  · exact Complex.zero_lt_real.mpr (sub_pos.mpr (lt_of_le_of_lt (hle i) hx))
  · intro v w hvw
    have := congrArg (fun u => u ᵥ* star U) hvw
    simpa [vecMul_vecMul, hU0] using this

theorem evalAt_detPoly_cons {m : ℕ} (H : Matrix n n ℂ) (B : Fin (m + 1) → Matrix n n ℂ) (x : ℂ)
    (z : Fin m → ℂ) : evalAt (detPoly H B) x (Fin.cons (-1) z) =
      evalAt (detPoly (H + B 0) fun i => B i.succ) x z := by
  rw [evalAt_detPoly, evalAt_detPoly, Fin.sum_univ_succ, Fin.cons_zero]
  simp only [Fin.cons_succ, neg_smul, one_smul]
  congr 1
  abel

theorem cons_add_mul_single {m : ℕ} (z : Fin m → ℂ) (s : ℂ) (i : Fin m) :
    (Fin.cons (-1) (fun k => z k + s * (Pi.single i (1 : ℂ) : Fin m → ℂ) k) : Fin (m + 1) → ℂ) =
      fun k => (Fin.cons (-1) z : Fin (m + 1) → ℂ) k +
        s * (Pi.single i.succ (1 : ℂ) : Fin (m + 1) → ℂ) k := by
  funext k
  refine Fin.cases ?_ (fun l => ?_) k
  · simp [(Fin.succ_ne_zero i).symm]
  · by_cases hl : l = i
    · subst hl
      simp
    · simp [hl]

theorem evalAt_prodOneSubPderiv_cons {m : ℕ} (H : Matrix n n ℂ) (B : Fin (m + 1) → Matrix n n ℂ)
    (L : List (Fin m)) (x : ℂ) (z : Fin m → ℂ) :
    evalAt (prodOneSubPderiv (L.map Fin.succ) (detPoly H B)) x (Fin.cons (-1) z) =
      evalAt (prodOneSubPderiv L (detPoly (H + B 0) fun i => B i.succ)) x z := by
  have h := evalAt_prodOneSubPderiv_eq_of_mem (F := detPoly H B)
    (G := detPoly (H + B 0) fun i => B i.succ) (fun t => t)
    (fun _ w => (Fin.cons (-1) w : Fin (m + 1) → ℂ)) Fin.succ L ?_ ?_ x z
  · exact h
  · intro i _ _ w s
    exact cons_add_mul_single w s i
  · intro t w
    exact evalAt_detPoly_cons H B t w

theorem posDef_of_prodOneSubPderiv [Nonempty n] (m : ℕ) : ∀ (H : Matrix n n ℂ), H.IsHermitian →
    ∀ (B : Fin m → Matrix n n ℂ), (∀ i, (B i).PosSemidef) → ∀ ρ : ℝ,
      (∀ x : ℝ, ρ < x → evalAt (prodOneSubPderiv (List.finRange m) (detPoly H B)) x 0 ≠ 0) →
      ∀ x : ℝ, ρ < x → ((x : ℂ) • (1 : Matrix n n ℂ) - H - ∑ i, B i).PosDef := by
  induction m with
  | zero =>
    intro H hH B _ ρ hρ x hx
    rw [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    refine posDef_smul_one_sub_of_det_ne_zero hH (fun x' hx' => ?_) hx
    have := hρ x' hx'
    rwa [List.finRange_zero, show prodOneSubPderiv [] (detPoly H B) = detPoly H B from rfl,
      evalAt_detPoly, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at this
  | succ m ih =>
    intro H hH B hB ρ hρ x hx
    rw [Fin.sum_univ_succ, show (x : ℂ) • (1 : Matrix n n ℂ) - H - (B 0 + ∑ i : Fin m, B i.succ) =
      (x : ℂ) • (1 : Matrix n n ℂ) - (H + B 0) - ∑ i : Fin m, B i.succ by abel]
    refine ih (H + B 0) (hH.add (hB 0).isHermitian) (fun i => B i.succ) (fun i => hB i.succ) ρ
      (fun x' hx' => ?_) x hx
    rw [← evalAt_prodOneSubPderiv_cons H B (List.finRange m) x' 0]
    obtain ⟨Q, hQdef⟩ : ∃ Q : MvPolynomial (Fin (m + 1)) ℂ[X],
        Q = prodOneSubPderiv ((List.finRange m).map Fin.succ) (detPoly H B) := ⟨_, rfl⟩
    rw [← hQdef]
    have hfull : prodOneSubPderiv (List.finRange (m + 1)) (detPoly H B) =
        Q - MvPolynomial.pderiv 0 Q := by
      rw [List.finRange_succ, prodOneSubPderiv_cons, hQdef]
    have hD := isStable_detPoly hH hB
    have hDr := isRealMvPolynomial_detPoly hH fun i => (hB i).isHermitian
    have hQs : IsStable Q := by rw [hQdef]; exact hD.prodOneSubPderiv _
    have hQr : IsRealMvPolynomial Q := by rw [hQdef]; exact hDr.prodOneSubPderiv _
    have hSs : IsStable (Q - MvPolynomial.pderiv 0 Q) := hQs.sub_pderiv 0
    have hSr : IsRealMvPolynomial (Q - MvPolynomial.pderiv 0 Q) := hQr.sub (hQr.pderiv 0)
    have hSm : IsMonicInX (Q - MvPolynomial.pderiv 0 Q) (Fintype.card n) := by
      rw [← hfull]
      exact (isMonicInX_detPoly H B).prodOneSubPderiv _
    have hN : 0 < Fintype.card n := Fintype.card_pos
    have e0 : (fun k => (((0 : Fin (m + 1) → ℝ) k : ℝ) : ℂ)) = 0 := by
      funext k
      simp
    have hS0 : ∀ x'' : ℝ, ρ < x'' →
        evalAt (Q - MvPolynomial.pderiv 0 Q) x'' (fun k => (((0 : Fin (m + 1) → ℝ) k : ℝ) : ℂ))
          ≠ 0 := by
      intro x'' hx''
      rw [e0, ← hfull]
      exact hρ x'' hx''
    have hpos : ∀ s : ℝ, 0 ≤ s → 0 < (evalAt (Q - MvPolynomial.pderiv 0 Q) x'
        (fun k => ((((0 : Fin (m + 1) → ℝ) + s • Pi.single 0 1 : Fin (m + 1) → ℝ) k : ℝ) :
          ℂ))).re := fun s hs =>
      evalAt_re_pos hSs hSr hSm _ (x₁ := x') (fun x'' hx'' =>
        evalAt_ne_zero_of_nonneg_direction hN hSs hSr hSm 0 0 hS0
          (lt_of_lt_of_le hx' hx'') hs) le_rfl
    have hqr : IsRealPolynomial (restrictLine Q (x' : ℂ)
        (fun k => (((0 : Fin (m + 1) → ℝ) k : ℝ) : ℂ)) (Pi.single 0 1)) := by
      have := hQr.restrictLine x' 0 (Pi.single 0 1)
      rwa [ofReal_single] at this
    have hsub : ∀ s : ℝ, ((restrictLine Q (x' : ℂ) (fun k => (((0 : Fin (m + 1) → ℝ) k : ℝ) : ℂ))
        (Pi.single 0 1)) - derivative (restrictLine Q (x' : ℂ)
          (fun k => (((0 : Fin (m + 1) → ℝ) k : ℝ) : ℂ)) (Pi.single 0 1))).eval (s : ℂ) =
        evalAt (Q - MvPolynomial.pderiv 0 Q) x'
          (fun k => ((((0 : Fin (m + 1) → ℝ) + s • Pi.single 0 1 : Fin (m + 1) → ℝ) k : ℝ) :
            ℂ)) := by
      intro s
      rw [eval_sub, derivative_restrictLine_single, eval_restrictLine, eval_restrictLine,
        ← evalAt_sub, ofReal_add_smul_single]
    have hposq : ∀ s : ℝ, 0 ≤ s → 0 < (((restrictLine Q (x' : ℂ)
        (fun k => (((0 : Fin (m + 1) → ℝ) k : ℝ) : ℂ)) (Pi.single 0 1)) - derivative
          (restrictLine Q (x' : ℂ) (fun k => (((0 : Fin (m + 1) → ℝ) k : ℝ) : ℂ))
            (Pi.single 0 1))).eval (s : ℂ)).re := fun s hs => by
      rw [hsub]
      exact hpos s hs
    have hq0 : restrictLine Q (x' : ℂ) (fun k => (((0 : Fin (m + 1) → ℝ) k : ℝ) : ℂ))
        (Pi.single 0 1) ≠ 0 := by
      intro h0
      have := hposq 0 le_rfl
      rw [h0] at this
      simp at this
    have hroots := hQs.restrictLine_isRoot_im hQr 0 x' 0 hq0
    have hlt := re_lt_neg_one_of_sub_derivative_pos hq0 hqr hroots hposq
    intro h0
    have hroot : (restrictLine Q (x' : ℂ) (fun k => (((0 : Fin (m + 1) → ℝ) k : ℝ) : ℂ))
        (Pi.single 0 1)).IsRoot (-1) := by
      show Polynomial.eval (-1) _ = 0
      rw [eval_restrictLine]
      convert h0 using 2
      funext k
      refine Fin.cases ?_ (fun l => ?_) k
      · simp
      · simp [Fin.succ_ne_zero]
    have := hlt _ hroot
    simp at this

theorem posSemidef_of_isEmpty {n : Type} [Fintype n] [IsEmpty n] (M : Matrix n n ℂ) :
    M.PosSemidef :=
  posSemidef_of_forall (by ext i; exact isEmptyElim i) fun v => ⟨0, le_rfl, by simp [dotProduct]⟩

theorem posSemidef_of_mixedCharpoly_roots_le (n : Type) [Fintype n] [DecidableEq n] (m : ℕ)
    (B : Fin m → Matrix n n ℂ) (ρ : ℝ) (hB : ∀ i, (B i).PosSemidef)
    (hρ : ∀ x : ℝ, ρ < x → (mixedCharpoly B).eval (x : ℂ) ≠ 0) :
    (ρ • (1 : Matrix n n ℂ) - ∑ i, B i).PosSemidef := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact posSemidef_of_isEmpty _
  have hpd := posDef_of_prodOneSubPderiv m 0 isHermitian_zero B hB ρ fun x hx => by
    rw [← eval_specializeVars]
    exact hρ x hx
  have hK : (∑ i, B i).IsHermitian := (posSemidef_sum _ fun i _ => hB i).isHermitian
  rw [real_smul_one_eq]
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_ofReal_smul_one_sub ρ hK) fun v => ?_
  by_cases hv : v = 0
  · simp [hv]
  have hval : ∀ t : ℝ, star v ⬝ᵥ (((t : ℂ) • (1 : Matrix n n ℂ) - ∑ i, B i) *ᵥ v) =
      (t : ℂ) * (star v ⬝ᵥ v) - star v ⬝ᵥ ((∑ i, B i) *ᵥ v) := by
    intro t
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  obtain ⟨hvv, hvv'⟩ := Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hv)
  have hKim : (star v ⬝ᵥ ((∑ i, B i) *ᵥ v)).im = 0 := by
    simpa using hK.im_star_dotProduct_mulVec_self v
  have hlt : ∀ t : ℝ, ρ < t →
      (star v ⬝ᵥ ((∑ i, B i) *ᵥ v)).re < t * (star v ⬝ᵥ v).re := by
    intro t ht
    have h1 := (hpd t ht).dotProduct_mulVec_pos hv
    rw [sub_zero, hval] at h1
    have h2 := (Complex.lt_def.mp h1).1
    simp only [Complex.zero_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at h2
    linarith
  rw [hval, Complex.nonneg_iff]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.sub_im, Complex.mul_im, ← hvv', hKim, mul_zero, zero_add]
  refine ⟨?_, by simp⟩
  by_contra hneg
  rw [not_le, sub_neg] at hneg
  have hmid := hlt ((ρ + (star v ⬝ᵥ ((∑ i, B i) *ᵥ v)).re / (star v ⬝ᵥ v).re) / 2) (by
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have : ρ < (star v ⬝ᵥ ((∑ i, B i) *ᵥ v)).re / (star v ⬝ᵥ v).re := by
      rw [lt_div_iff₀ hvv]
      linarith
    linarith)
  have e : (ρ + (star v ⬝ᵥ ((∑ i, B i) *ᵥ v)).re / (star v ⬝ᵥ v).re) / 2 * (star v ⬝ᵥ v).re =
      (ρ * (star v ⬝ᵥ v).re + (star v ⬝ᵥ ((∑ i, B i) *ᵥ v)).re) / 2 := by
    field_simp
  rw [e] at hmid
  linarith

end B0076
