module

public import B0174.Linear.Distance
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

namespace B0174

open Matrix Module Statements ComplexOrder

noncomputable section

variable {n : Type*} [Fintype n]

theorem re_star_mul_self (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.star_def, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  ring

theorem hsSq_eq_re_trace (L : Matrix n n ℂ) : hsSq L = (trace (Lᴴ * L)).re := by
  unfold hsSq
  rw [trace, Complex.re_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [conjTranspose_apply, re_star_mul_self]

theorem hsSq_nonneg (L : Matrix n n ℂ) : 0 ≤ hsSq L :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem hsSq_mul_unitary [DecidableEq n] (L U : Matrix n n ℂ) (hU : U * Uᴴ = 1) :
    hsSq (L * U) = hsSq L := by
  rw [hsSq_eq_re_trace, hsSq_eq_re_trace]
  have e : (L * U)ᴴ * (L * U) = Uᴴ * (Lᴴ * L * U) := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [e, trace_mul_comm]
  simp only [Matrix.mul_assoc, hU, Matrix.mul_one]

theorem hsSq_unitary_mul [DecidableEq n] (U L : Matrix n n ℂ) (hU : Uᴴ * U = 1) :
    hsSq (U * L) = hsSq L := by
  rw [hsSq_eq_re_trace, hsSq_eq_re_trace]
  have e : (U * L)ᴴ * (U * L) = Lᴴ * L := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul]
  rw [e]

def basisMatrix (W : Submodule ℂ (n → ℂ)) : Matrix n (Fin (finrank ℂ W)) ℂ :=
  Matrix.of fun x j => (Module.finBasis ℂ W j : n → ℂ) x

theorem range_basisMatrix (W : Submodule ℂ (n → ℂ)) :
    LinearMap.range (basisMatrix W).mulVecLin = W := by
  rw [Matrix.range_mulVecLin]
  have h : Set.range (basisMatrix W).col =
      W.subtype '' Set.range (Module.finBasis ℂ W) := by
    rw [← Set.range_comp]
    rfl
  rw [h, Submodule.span_image, (Module.finBasis ℂ W).span_eq, Submodule.map_top,
    Submodule.range_subtype]

theorem rank_basisMatrix (W : Submodule ℂ (n → ℂ)) :
    (basisMatrix W).rank = finrank ℂ W := by
  unfold Matrix.rank
  rw [range_basisMatrix]

variable {m : Type*} [Fintype m] [DecidableEq m]

def projOnto (N : Matrix n m ℂ) : Matrix n n ℂ := N * (Nᴴ * N)⁻¹ * Nᴴ

theorem isUnit_det_gram (N : Matrix n m ℂ) (hN : N.rank = Fintype.card m) :
    IsUnit (Nᴴ * N).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hv0⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr h0
  have hr := rank_conjTranspose_mul_self N
  rw [hN] at hr
  have h1 := LinearMap.finrank_range_add_finrank_ker (Nᴴ * N).mulVecLin
  have h2 : finrank ℂ ↥(LinearMap.range (Nᴴ * N).mulVecLin) = Fintype.card m := hr
  rw [h2, Module.finrank_fintype_fun_eq_card] at h1
  have h3 : LinearMap.ker (Nᴴ * N).mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have : v ∈ LinearMap.ker (Nᴴ * N).mulVecLin := by
    simpa [LinearMap.mem_ker] using hv0
  rw [h3, Submodule.mem_bot] at this
  exact hv this

variable (N : Matrix n m ℂ) (hN : N.rank = Fintype.card m)
include hN

omit hN in
theorem projOnto_conjTranspose : (projOnto N)ᴴ = projOnto N := by
  simp [projOnto, conjTranspose_mul, conjTranspose_nonsing_inv, Matrix.mul_assoc]

theorem projOnto_mul_self : projOnto N * projOnto N = projOnto N := by
  have hG := isUnit_det_gram N hN
  calc projOnto N * projOnto N = N * ((Nᴴ * N)⁻¹ * (Nᴴ * N)) * (Nᴴ * N)⁻¹ * Nᴴ := by
        simp only [projOnto, Matrix.mul_assoc]
    _ = projOnto N := by rw [nonsing_inv_mul _ hG, Matrix.mul_one, projOnto]

theorem projOnto_mul : projOnto N * N = N := by
  have hG := isUnit_det_gram N hN
  calc projOnto N * N = N * ((Nᴴ * N)⁻¹ * (Nᴴ * N)) := by simp only [projOnto, Matrix.mul_assoc]
    _ = N := by rw [nonsing_inv_mul _ hG, Matrix.mul_one]

theorem trace_projOnto : trace (projOnto N) = Fintype.card m := by
  have hG := isUnit_det_gram N hN
  rw [projOnto, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, nonsing_inv_mul _ hG,
    trace_one]

omit hN [Fintype n] in
theorem range_mul_le {o p : Type*} [Fintype o] [Fintype p] (A : Matrix n o ℂ)
    (B : Matrix o p ℂ) :
    LinearMap.range (A * B).mulVecLin ≤ LinearMap.range A.mulVecLin := by
  rw [Matrix.mulVecLin_mul]
  exact LinearMap.range_comp_le_range _ _

theorem range_projOnto :
    LinearMap.range (projOnto N).mulVecLin = LinearMap.range N.mulVecLin := by
  apply le_antisymm
  · have : projOnto N = N * ((Nᴴ * N)⁻¹ * Nᴴ) := by rw [projOnto, Matrix.mul_assoc]
    rw [this]
    exact range_mul_le _ _
  · conv_lhs => rw [← projOnto_mul N hN]
    exact range_mul_le _ _

omit hN [Fintype n] in
theorem mul_eq_of_forall_mulVec {o : Type*} [Fintype o] [DecidableEq o] (A B : Matrix n o ℂ)
    (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := by
  ext i j
  have := congr_fun (h (Pi.single j 1)) i
  simpa [mulVec_single] using this

end

section

variable {n : Type*} [Fintype n]

theorem hsSq_le_rank [DecidableEq n] (L R : Matrix n n ℂ) (hL : Lᴴ = L) (hR : Rᴴ = R)
    (h : L * L + R * R = 1) : hsSq L ≤ L.rank := by
  set W := LinearMap.range L.mulVecLin with hW
  set N := basisMatrix W with hNdef
  have hN : N.rank = Fintype.card (Fin (finrank ℂ W)) := by
    rw [rank_basisMatrix, Fintype.card_fin]
  set S := projOnto N with hS
  have hSh : Sᴴ = S := projOnto_conjTranspose N
  have hSS : S * S = S := projOnto_mul_self N hN
  have hrange : LinearMap.range S.mulVecLin = W := by
    rw [hS, range_projOnto N hN, hNdef, range_basisMatrix]
  have hSL : S * L = L := by
    apply mul_eq_of_forall_mulVec
    intro v
    have hv : L *ᵥ v ∈ LinearMap.range S.mulVecLin := by
      rw [hrange, hW]
      exact ⟨v, rfl⟩
    obtain ⟨z, hz⟩ := hv
    simp only [Matrix.mulVecLin_apply] at hz
    rw [← Matrix.mulVec_mulVec, ← hz, Matrix.mulVec_mulVec, hSS]
  have hLS : L * S = L := by
    have := congrArg conjTranspose hSL
    rwa [conjTranspose_mul, hL, hSh] at this
  have hLL : L * L = S - (R * S)ᴴ * (R * S) := by
    calc L * L = (S * L) * (L * S) := by rw [hSL, hLS]
      _ = S * (L * L) * S := by simp only [Matrix.mul_assoc]
      _ = S * (1 - R * R) * S := by rw [← h, add_sub_cancel_right]
      _ = S * S - S * R * (R * S) := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = S - (R * S)ᴴ * (R * S) := by
        rw [hSS, conjTranspose_mul, hR, hSh]
  have htr : (trace S).re = finrank ℂ W := by
    rw [hS, trace_projOnto N hN, Fintype.card_fin]
    simp
  rw [hsSq_eq_re_trace, hL, hLL, trace_sub, Complex.sub_re, htr, ← hsSq_eq_re_trace]
  have := hsSq_nonneg (R * S)
  have hrk : L.rank = finrank ℂ W := rfl
  rw [hrk]
  linarith

theorem sub_mul_sub_add_eq_one [DecidableEq n] (P Q : Matrix n n ℂ) (hP : P * P = P)
    (hQ : Q * Q = Q) :
    (P - Q) * (P - Q) + (1 - P - Q) * (1 - P - Q) = 1 := by
  have e : (P - Q) * (P - Q) + (1 - P - Q) * (1 - P - Q) =
      1 + 2 • (P * P - P) + 2 • (Q * Q - Q) := by noncomm_ring
  rw [e, hP, hQ]
  simp

theorem hsSq_sub_le_rank [DecidableEq n] (P Q : Matrix n n ℂ) (hP : Pᴴ = P) (hP2 : P * P = P)
    (hQ : Qᴴ = Q)
    (hQ2 : Q * Q = Q) : hsSq (P - Q) ≤ (P - Q).rank := by
  refine hsSq_le_rank (P - Q) (1 - P - Q) ?_ ?_ (sub_mul_sub_add_eq_one P Q hP2 hQ2)
  · rw [conjTranspose_sub, hP, hQ]
  · rw [conjTranspose_sub, conjTranspose_sub, conjTranspose_one, hP, hQ]

theorem star_dotProduct_mulVec_self (P : Matrix n n ℂ) (hP : Pᴴ = P) (hP2 : P * P = P)
    (v : n → ℂ) : star v ⬝ᵥ (P *ᵥ v) = star (P *ᵥ v) ⬝ᵥ (P *ᵥ v) := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hP, hP2]

theorem ker_add_le (P Q : Matrix n n ℂ) (hP : Pᴴ = P) (hP2 : P * P = P) (hQ : Qᴴ = Q)
    (hQ2 : Q * Q = Q) :
    LinearMap.ker (P + Q).mulVecLin ≤ LinearMap.ker P.mulVecLin ⊓ LinearMap.ker Q.mulVecLin := by
  intro v hv
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, add_mulVec] at hv
  have h0 : star v ⬝ᵥ (P *ᵥ v) + star v ⬝ᵥ (Q *ᵥ v) = 0 := by
    rw [← dotProduct_add, hv, dotProduct_zero]
  rw [star_dotProduct_mulVec_self P hP hP2, star_dotProduct_mulVec_self Q hQ hQ2] at h0
  have h1 := (add_eq_zero_iff_of_nonneg (dotProduct_star_self_nonneg _)
    (dotProduct_star_self_nonneg _)).1 h0
  refine ⟨?_, ?_⟩
  · simpa [LinearMap.mem_ker] using dotProduct_star_self_eq_zero.mp h1.1
  · simpa [LinearMap.mem_ker] using dotProduct_star_self_eq_zero.mp h1.2

theorem mulVec_eq_self_of_mem_range (P : Matrix n n ℂ) (hP2 : P * P = P) (v : n → ℂ)
    (hv : v ∈ LinearMap.range P.mulVecLin) : P *ᵥ v = v := by
  obtain ⟨z, rfl⟩ := hv
  simp only [Matrix.mulVecLin_apply, mulVec_mulVec, hP2]

theorem rank_sub_le_symDim (P Q : Matrix n n ℂ) (hP : Pᴴ = P) (hP2 : P * P = P) (hQ : Qᴴ = Q)
    (hQ2 : Q * Q = Q) :
    (P - Q).rank ≤ symDim (LinearMap.range P.mulVecLin) (LinearMap.range Q.mulVecLin) := by
  set U₁ := LinearMap.range P.mulVecLin with hU₁
  set U₂ := LinearMap.range Q.mulVecLin with hU₂
  set Z := LinearMap.ker P.mulVecLin ⊓ LinearMap.ker Q.mulVecLin with hZ
  set K := LinearMap.ker (P - Q).mulVecLin with hK
  have hle : U₁ ⊓ U₂ ⊔ Z ≤ K := by
    refine sup_le ?_ ?_
    · intro v hv
      simp only [hK, LinearMap.mem_ker, Matrix.mulVecLin_apply, sub_mulVec,
        mulVec_eq_self_of_mem_range P hP2 v hv.1, mulVec_eq_self_of_mem_range Q hQ2 v hv.2,
        sub_self]
    · intro v hv
      have h1 : P *ᵥ v = 0 := hv.1
      have h2 : Q *ᵥ v = 0 := hv.2
      simp only [hK, LinearMap.mem_ker, Matrix.mulVecLin_apply, sub_mulVec, h1, h2, sub_self]
  have hdisj : U₁ ⊓ U₂ ⊓ Z = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    have h1 := mulVec_eq_self_of_mem_range P hP2 v hv.1.1
    have h2 : P *ᵥ v = 0 := hv.2.1
    rw [Submodule.mem_bot, ← h1, h2]
  have hZge : LinearMap.ker (P + Q).mulVecLin ≤ Z := ker_add_le P Q hP hP2 hQ hQ2
  have hrangePQ : LinearMap.range (P + Q).mulVecLin ≤ U₁ ⊔ U₂ := by
    rintro _ ⟨v, rfl⟩
    simp only [Matrix.mulVecLin_apply, add_mulVec]
    exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  have e1 := LinearMap.finrank_range_add_finrank_ker (P + Q).mulVecLin
  have e2 := LinearMap.finrank_range_add_finrank_ker (P - Q).mulVecLin
  have e3 := Submodule.finrank_mono hZge
  have e4 := Submodule.finrank_mono hrangePQ
  have e5 := Submodule.finrank_sup_add_finrank_inf_eq U₁ U₂
  have e6 := Submodule.finrank_sup_add_finrank_inf_eq (U₁ ⊓ U₂) Z
  rw [hdisj, finrank_bot] at e6
  have e7 := Submodule.finrank_mono hle
  have e8 := finrank_inf_le_left U₁ U₂
  have e9 := finrank_inf_le_right U₁ U₂
  rw [Module.finrank_fintype_fun_eq_card] at e1 e2
  rw [← hK] at e2
  have hr : (P - Q).rank = finrank ℂ ↥(LinearMap.range (P - Q).mulVecLin) := rfl
  have key : (P - Q).rank + 2 * finrank ℂ ↥(U₁ ⊓ U₂) ≤ finrank ℂ ↥U₁ + finrank ℂ ↥U₂ := by
    omega
  exact Nat.le_sub_of_add_le key

end

end B0174
