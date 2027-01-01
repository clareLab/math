module

public import B0077.Measurement.Schmidt
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

@[expose] public section

namespace B0077

open Matrix
open scoped ComplexOrder

section Diagonal

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem re_diag_eq_sum {X : Matrix n n ℂ} (hX : X.IsHermitian) (j : n) :
    (X j j).re = ∑ k, ‖(hX.eigenvectorUnitary : Matrix n n ℂ) j k‖ ^ 2 * hX.eigenvalues k := by
  have h : X j j = ((hX.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun k => (hX.eigenvalues k : ℂ)) *
        (hX.eigenvectorUnitary : Matrix n n ℂ)ᴴ) j j := by
    conv_lhs => rw [← cfc_id_eq hX]
    rw [cfc_eq_conj]
  rw [h, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_diagonal, conjTranspose_apply, mul_comm (_ * _) (star _), ← mul_assoc, star_mul_self_eq,
    ← Complex.ofReal_mul, Complex.ofReal_re]

theorem sum_negMulLog_eigenvalues_le {X : Matrix n n ℂ} (hX : X.PosSemidef) :
    ∑ k, Real.negMulLog (hX.1.eigenvalues k) ≤ ∑ j, Real.negMulLog (X j j).re := by
  have hrow : ∀ j, ∑ k, ‖(hX.1.eigenvectorUnitary : Matrix n n ℂ) j k‖ ^ 2 = 1 := fun j => by
    have h := sum_norm_sq_of_conjTranspose_mul_eq_one
      (W := (hX.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ)
      (by rw [conjTranspose_conjTranspose]; exact eigenvectorUnitary_mul_conjTranspose hX.1) j
    simpa [conjTranspose_apply, norm_star] using h
  have hcol : ∀ k, ∑ j, ‖(hX.1.eigenvectorUnitary : Matrix n n ℂ) j k‖ ^ 2 = 1 :=
    sum_norm_sq_of_conjTranspose_mul_eq_one (eigenvectorUnitary_conjTranspose_mul hX.1)
  have hJ : ∀ j, ∑ k, ‖(hX.1.eigenvectorUnitary : Matrix n n ℂ) j k‖ ^ 2 *
      Real.negMulLog (hX.1.eigenvalues k) ≤ Real.negMulLog (X j j).re := fun j => by
    have h := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ)
      (w := fun k => ‖(hX.1.eigenvectorUnitary : Matrix n n ℂ) j k‖ ^ 2)
      (p := fun k => hX.1.eigenvalues k) (fun k _ => sq_nonneg _) (hrow j)
      (fun k _ => Set.mem_Ici.mpr (hX.eigenvalues_nonneg k))
    simp only [smul_eq_mul] at h
    rw [re_diag_eq_sum hX.1 j]
    exact h
  calc ∑ k, Real.negMulLog (hX.1.eigenvalues k)
      = ∑ k, (∑ j, ‖(hX.1.eigenvectorUnitary : Matrix n n ℂ) j k‖ ^ 2) *
          Real.negMulLog (hX.1.eigenvalues k) := by simp only [hcol, one_mul]
    _ = ∑ j, ∑ k, ‖(hX.1.eigenvectorUnitary : Matrix n n ℂ) j k‖ ^ 2 *
          Real.negMulLog (hX.1.eigenvalues k) := by
        simp only [Finset.sum_mul]
        exact Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun j _ => hJ j

end Diagonal

theorem sum_negMulLog_le_of_subset {κ : Type*} (S : Finset κ) (q : κ → ℝ)
    (hq : ∀ k ∈ S, 0 ≤ q k) :
    ∑ k ∈ S, Real.negMulLog (q k) ≤
      Real.negMulLog (∑ k ∈ S, q k) + (∑ k ∈ S, q k) * Real.log S.card := by
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · rw [Finset.card_eq_zero.mp h0]
    simp
  · have hN : (0 : ℝ) < S.card := by exact_mod_cast hpos
    have hJ := Real.concaveOn_negMulLog.le_map_sum (t := S) (w := fun _ => 1 / (S.card : ℝ))
      (p := q) (fun _ _ => by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul]; exact mul_one_div_cancel hN.ne')
      (fun k hk => Set.mem_Ici.mpr (hq k hk))
    simp only [smul_eq_mul, ← Finset.mul_sum] at hJ
    have hQ : 0 ≤ ∑ k ∈ S, q k := Finset.sum_nonneg hq
    have h1 : ∑ k ∈ S, Real.negMulLog (q k) ≤
        S.card * Real.negMulLog ((∑ k ∈ S, q k) / S.card) := by
      have h := mul_le_mul_of_nonneg_left hJ hN.le
      rwa [← mul_assoc, mul_one_div_cancel hN.ne', one_mul, one_div_mul_eq_div] at h
    have h2 : (S.card : ℝ) * Real.negMulLog ((∑ k ∈ S, q k) / S.card) =
        Real.negMulLog (∑ k ∈ S, q k) + (∑ k ∈ S, q k) * Real.log S.card := by
      rcases hQ.eq_or_lt with h | h
      · rw [← h]
        simp
      · rw [Real.negMulLog, Real.negMulLog, Real.log_div h.ne' hN.ne']
        have hN0 := hN.ne'
        have e : (S.card : ℝ) * ((∑ k ∈ S, q k) / S.card) = ∑ k ∈ S, q k := by field_simp
        calc (S.card : ℝ) * (-((∑ k ∈ S, q k) / S.card) *
              (Real.log (∑ k ∈ S, q k) - Real.log S.card)) =
              -((S.card : ℝ) * ((∑ k ∈ S, q k) / S.card)) *
                (Real.log (∑ k ∈ S, q k) - Real.log S.card) := by ring
          _ = _ := by rw [e]; ring
    linarith

section LowRankApproximation

variable {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ']

theorem frobeniusNorm_sq_conjTranspose_mul {U : Matrix κ κ ℂ} (hU : U * Uᴴ = 1)
    (Y : Matrix κ κ' ℂ) : frobeniusNorm (Uᴴ * Y) ^ 2 = frobeniusNorm Y ^ 2 := by
  rw [frobeniusNorm_sq_eq_re_trace, frobeniusNorm_sq_eq_re_trace, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc U, hU, Matrix.one_mul]

omit [Fintype κ] [DecidableEq κ] in
theorem re_mul_conjTranspose_apply (W : Matrix κ κ' ℂ) (j : κ) :
    ((W * Wᴴ) j j).re = ∑ w, ‖W j w‖ ^ 2 := by
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [conjTranspose_apply, mul_comm, star_mul_self_eq, Complex.ofReal_re]

theorem vonNeumannEntropy_le_of_rank (M N : Matrix κ κ' ℂ) (hM : (M * Mᴴ).trace = 1) {K : ℕ}
    (hN : N.rank ≤ K) :
    vonNeumannEntropy (M * Mᴴ) ≤
      1 + Real.logb 2 K + frobeniusNorm (M - N) ^ 2 * Real.logb 2 (Fintype.card κ) := by
  classical
  have hNN := isHermitian_mul_conjTranspose_self N
  have hUU : (hNN.eigenvectorUnitary : Matrix κ κ ℂ) * (hNN.eigenvectorUnitary : Matrix κ κ ℂ)ᴴ =
      1 := eigenvectorUnitary_mul_conjTranspose hNN
  obtain ⟨U, hU⟩ : ∃ U, U = (hNN.eigenvectorUnitary : Matrix κ κ ℂ) := ⟨_, rfl⟩
  rw [← hU] at hUU
  have hWW : (Uᴴ * M)ᴴ * (Uᴴ * M) = Mᴴ * M := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc U,
      hUU, Matrix.one_mul]
  have hS : vonNeumannEntropy (M * Mᴴ) = vonNeumannEntropy ((Uᴴ * M) * (Uᴴ * M)ᴴ) := by
    rw [vonNeumannEntropy_mul_conjTranspose_comm M,
      vonNeumannEntropy_mul_conjTranspose_comm (Uᴴ * M), hWW]
  have hX := posSemidef_self_mul_conjTranspose (Uᴴ * M)
  have hdiag := sum_negMulLog_eigenvalues_le hX
  have hq : ∀ j, (((Uᴴ * M) * (Uᴴ * M)ᴴ) j j).re = ∑ w, ‖(Uᴴ * M) j w‖ ^ 2 :=
    re_mul_conjTranspose_apply _
  simp only [hq] at hdiag
  set q : κ → ℝ := fun j => ∑ w, ‖(Uᴴ * M) j w‖ ^ 2
  have hq0 : ∀ j, 0 ≤ q j := fun j => Finset.sum_nonneg fun w _ => sq_nonneg _
  have hq1 : ∑ j, q j = 1 := by
    have h := frobeniusNorm_sq_eq_re_trace (Uᴴ * M)
    rw [frobeniusNorm_sq, hWW, trace_mul_comm, hM, Complex.one_re] at h
    exact h
  set T := Finset.univ.filter (fun j => hNN.eigenvalues j ≠ 0) with hTdef
  have hT : T.card ≤ K := by
    have h := hNN.rank_eq_card_non_zero_eigs
    rw [rank_self_mul_conjTranspose, Fintype.card_subtype] at h
    rw [hTdef, ← h]
    exact hN
  have hzero : ∀ j ∉ T, ∀ w, (Uᴴ * N) j w = 0 := by
    intro j hj w
    have hν : hNN.eigenvalues j = 0 := by
      simpa [hTdef] using hj
    have hd := congrFun (congrFun (conjTranspose_mul_mul_eigenvectorUnitary hNN) j) j
    rw [← hU, diagonal_apply_eq, hν, Complex.ofReal_zero] at hd
    have hr := re_mul_conjTranspose_apply (Uᴴ * N) j
    have e : (Uᴴ * N) * (Uᴴ * N)ᴴ = Uᴴ * (N * Nᴴ) * U := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    rw [e, hd, Complex.zero_re] at hr
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => sq_nonneg ‖(Uᴴ * N) j w‖)).mp
      hr.symm w (Finset.mem_univ w)
    simpa using h0
  have htail : ∑ j ∈ Finset.univ.filter (fun j => ¬ hNN.eigenvalues j ≠ 0), q j ≤
      frobeniusNorm (M - N) ^ 2 := by
    rw [← frobeniusNorm_sq_conjTranspose_mul hUU (M - N), frobeniusNorm_sq]
    calc ∑ j ∈ Finset.univ.filter (fun j => ¬ hNN.eigenvalues j ≠ 0), q j
        = ∑ j ∈ Finset.univ.filter (fun j => ¬ hNN.eigenvalues j ≠ 0),
            ∑ w, ‖(Uᴴ * (M - N)) j w‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun w _ => ?_
          have hjT : j ∉ T := by
            rw [hTdef, Finset.mem_filter]
            exact fun h => (Finset.mem_filter.mp hj).2 h.2
          rw [Matrix.mul_sub, Matrix.sub_apply, hzero j hjT w, sub_zero]
      _ ≤ ∑ j, ∑ w, ‖(Uᴴ * (M - N)) j w‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun j _ _ => Finset.sum_nonneg fun w _ => sq_nonneg _
  set Q₂ := ∑ j ∈ Finset.univ.filter (fun j => ¬ hNN.eigenvalues j ≠ 0), q j with hQ₂
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j => hNN.eigenvalues j ≠ 0) (fun j => Real.negMulLog (q j))
  have hsplit1 := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j => hNN.eigenvalues j ≠ 0) q
  rw [hq1, ← hTdef, ← hQ₂] at hsplit1
  rw [← hTdef] at hsplit
  have hg1 := sum_negMulLog_le_of_subset T q fun j _ => hq0 j
  have hg2 := sum_negMulLog_le_of_subset (Finset.univ.filter (fun j => ¬ hNN.eigenvalues j ≠ 0))
    q fun j _ => hq0 j
  rw [← hQ₂] at hg2
  have hQ₂0 : 0 ≤ Q₂ := Finset.sum_nonneg fun j _ => hq0 j
  have hQ₁ : ∑ j ∈ T, q j = 1 - Q₂ := by linarith
  rw [hQ₁] at hg1
  have hbin : Real.negMulLog (1 - Q₂) + Real.negMulLog Q₂ ≤ Real.log 2 := by
    have h := Real.binEntropy_le_log_two (p := Q₂)
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub] at h
    linarith
  have hlogT0 : 0 ≤ Real.log T.card := Real.log_natCast_nonneg _
  have hlogT : Real.log T.card ≤ Real.log K := by
    rcases Nat.eq_zero_or_pos T.card with h | h
    · rw [h, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hT)
  have hlogc : Real.log (Finset.univ.filter (fun j => ¬ hNN.eigenvalues j ≠ 0)).card ≤
      Real.log (Fintype.card κ) := by
    rcases Nat.eq_zero_or_pos (Finset.univ.filter (fun j => ¬ hNN.eigenvalues j ≠ 0)).card
      with h | h
    · rw [h, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (by exact_mod_cast h)
        (by exact_mod_cast Finset.card_le_univ _)
  have hlogc0 : 0 ≤ Real.log (Finset.univ.filter (fun j => ¬ hNN.eigenvalues j ≠ 0)).card :=
    Real.log_natCast_nonneg _
  have hlogκ : 0 ≤ Real.log (Fintype.card κ) := Real.log_natCast_nonneg _
  have hQ₂1 : Q₂ ≤ 1 := by linarith [Finset.sum_nonneg fun j (_ : j ∈ T) => hq0 j]
  have hl := Real.log_pos one_lt_two
  have hsum : ∑ j, Real.negMulLog (q j) ≤ Real.log 2 + Real.log K +
      frobeniusNorm (M - N) ^ 2 * Real.log (Fintype.card κ) := by
    rw [← hsplit]
    nlinarith [mul_le_mul_of_nonneg_left hlogc hQ₂0, mul_le_mul_of_nonneg_right htail hlogκ,
      mul_le_mul_of_nonneg_right (show 1 - Q₂ ≤ 1 by linarith) hlogT0]
  rw [hS, vonNeumannEntropy_eq hX.1, ← Finset.sum_div, Real.logb, Real.logb, div_le_iff₀ hl]
  have e : (1 + Real.log K / Real.log 2 + frobeniusNorm (M - N) ^ 2 *
      (Real.log (Fintype.card κ) / Real.log 2)) * Real.log 2 =
      Real.log 2 + Real.log K + frobeniusNorm (M - N) ^ 2 * Real.log (Fintype.card κ) := by
    rw [add_mul, add_mul, div_mul_cancel₀ _ hl.ne', mul_assoc, div_mul_cancel₀ _ hl.ne', one_mul]
  rw [e]
  exact hdiag.trans hsum

end LowRankApproximation

section Product

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}

omit [Fintype ι] in
theorem matricization_sub (u v : (∀ i, Fin (D i)) → ℂ) (A : Finset ι) :
    matricization (u - v) A = matricization u A - matricization v A :=
  rfl

theorem matricization_sum_productVector {K : ℕ} (u : Fin K → ∀ i, Fin (D i) → ℂ)
    (A : Finset ι) :
    matricization (∑ k, productVector (u k)) A =
      (Matrix.of fun (y : ∀ i : {i // i ∈ A}, Fin (D i)) (k : Fin K) =>
        ∏ i : {i // i ∈ A}, u k i (y i)) *
      Matrix.of fun (k : Fin K) (z : ∀ i : {i // i ∉ A}, Fin (D i)) =>
        ∏ i : {i // i ∉ A}, u k i (z i) := by
  ext y z
  simp only [matricization, Matrix.mul_apply, Matrix.of_apply, Finset.sum_apply, productVector]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ A)]
  congr 1
  · refine Finset.prod_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun i _ => ?_
    rw [Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_left i.2]
  · refine Finset.prod_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun i _ => ?_
    rw [Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_right i.2]

theorem rank_matricization_sum_productVector_le {K : ℕ} (u : Fin K → ∀ i, Fin (D i) → ℂ)
    (A : Finset ι) : (matricization (∑ k, productVector (u k)) A).rank ≤ K := by
  rw [matricization_sum_productVector]
  exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans (Fintype.card_fin K).le)

theorem frobeniusNorm_matricization (y : (∀ i, Fin (D i)) → ℂ) (A : Finset ι) :
    frobeniusNorm (matricization y A) = euclideanNorm y := by
  rw [frobeniusNorm, euclideanNorm,
    ← (Equiv.piEquivPiSubtypeProd (· ∈ A) (fun i => Fin (D i))).symm.sum_comp,
    Fintype.sum_prod_type]
  rfl

theorem vonNeumannEntropy_reducedState_le_of_sum {ψ : (∀ i, Fin (D i)) → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) {K : ℕ} (u : Fin K → ∀ i, Fin (D i) → ℂ) (A : Finset ι) :
    vonNeumannEntropy (reducedState ψ A) ≤ 1 + Real.logb 2 K +
      euclideanNorm (ψ - ∑ k, productVector (u k)) ^ 2 *
        Real.logb 2 (Fintype.card (∀ i : {i // i ∈ A}, Fin (D i))) := by
  have hM : (matricization ψ A * (matricization ψ A)ᴴ).trace = 1 := by
    rw [← reducedState_eq_mul_conjTranspose, trace_reducedState, hψ]
  have h := vonNeumannEntropy_le_of_rank (matricization ψ A)
    (matricization (∑ k, productVector (u k)) A) hM (rank_matricization_sum_productVector_le u A)
  rw [← matricization_sub, frobeniusNorm_matricization, ← reducedState_eq_mul_conjTranspose] at h
  exact h

theorem logb_card_le {d : ℕ} (hd : 1 ≤ d) (hD : ∀ i, 1 ≤ D i ∧ D i ≤ d) (A : Finset ι) :
    Real.logb 2 (Fintype.card (∀ i : {i // i ∈ A}, Fin (D i))) ≤
      Fintype.card ι * Real.logb 2 d := by
  have hcard : Fintype.card (∀ i : {i // i ∈ A}, Fin (D i)) ≤ d ^ Fintype.card ι := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    calc ∏ i : {i // i ∈ A}, D i ≤ d ^ Fintype.card {i // i ∈ A} := by
          have h := Finset.prod_le_pow_card (Finset.univ : Finset {i // i ∈ A}) (fun i => D i) d
            fun i _ => (hD i).2
          rwa [Finset.card_univ] at h
      _ ≤ d ^ Fintype.card ι := Nat.pow_le_pow_right hd (Fintype.card_subtype_le _)
  have hpos : 0 < Fintype.card (∀ i : {i // i ∈ A}, Fin (D i)) := by
    rw [Fintype.card_pi]
    exact Finset.prod_pos fun i _ => by rw [Fintype.card_fin]; exact (hD i).1
  calc Real.logb 2 (Fintype.card (∀ i : {i // i ∈ A}, Fin (D i)))
      ≤ Real.logb 2 ((d : ℝ) ^ Fintype.card ι) :=
        Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast hpos) (by exact_mod_cast hcard)
    _ = _ := by rw [Real.logb_pow]

end Product

end B0077
