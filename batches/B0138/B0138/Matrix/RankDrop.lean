module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Coeff

@[expose] public section

namespace B0138

open Matrix Polynomial Finset Module

variable {F : Type*} [Field F]

theorem exists_linearIndependent_col {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β F)
    (r : ℕ) (hr : A.rank = r) :
    ∃ f : Fin r → β, Function.Injective f ∧ LinearIndependent F fun j => A.col (f j) := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' F A.col
  have : Fintype κ := Fintype.ofInjective a ha
  have hcard : Fintype.card κ = r := by
    rw [← hr, rank_eq_finrank_span_cols, ← hspan, finrank_span_eq_card hli]
  let eqv : Fin r ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  exact ⟨a ∘ eqv, ha.comp eqv.injective, hli.comp eqv eqv.injective⟩

theorem exists_submatrix_det_ne_zero {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n F) :
    ∃ e : Fin A.rank → m, ∃ f : Fin A.rank → n, (A.submatrix e f).det ≠ 0 := by
  obtain ⟨f, _, hlif⟩ := exists_linearIndependent_col A A.rank rfl
  have hB : (A.submatrix id f)ᵀ.rank = A.rank := by
    rw [rank_transpose, rank_eq_finrank_span_cols]
    have hc : (A.submatrix id f).col = fun j => A.col (f j) := rfl
    rw [hc, finrank_span_eq_card hlif, Fintype.card_fin]
  obtain ⟨e, _, hlie⟩ := exists_linearIndependent_col (A.submatrix id f)ᵀ A.rank hB
  refine ⟨e, f, ?_⟩
  have hu : IsUnit (A.submatrix e f) := linearIndependent_row_iff_isUnit.1 hlie
  exact ((isUnit_iff_isUnit_det _).1 hu).ne_zero

theorem det_map {R S : Type*} [CommRing R] [CommRing S] {n : Type*} [Fintype n] [DecidableEq n]
    (f : R →+* S) (M : Matrix n n R) : (M.map f).det = f M.det :=
  (RingHom.map_det f M).symm

theorem natDegree_det_le {γ : Type*} [Fintype γ] [DecidableEq γ] {α : ℕ} (N : Matrix γ γ F[X])
    (h : ∀ i j, (N i j).natDegree ≤ α) : N.det.natDegree ≤ Fintype.card γ * α := by
  rw [det_apply']
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine (natDegree_mul_le).trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i, (N (σ i) i).natDegree ≤ ∑ _i : γ, α := sum_le_sum fun i _ => h _ _
    _ = Fintype.card γ * α := by rw [sum_const, card_univ, smul_eq_mul]

theorem X_sub_C_pow_dvd_det {γ : Type*} [Fintype γ] [DecidableEq γ] (N : Matrix γ γ F[X])
    (a : F) : (X - C a) ^ (Fintype.card γ - (N.map (eval a)).rank) ∣ N.det := by
  classical
  set N₀ := N.map (eval a)
  obtain ⟨V, U, e, hV, hU, hVU⟩ := exists_rank_normal_form N₀
  have hUdet : IsUnit U.det := (isUnit_iff_isUnit_det U).1 hU
  have hVN : V * N₀ = (fromBlocks 1 0 0 0).submatrix e e * U⁻¹ := by
    rw [← hVU, Matrix.mul_assoc, mul_nonsing_inv U hUdet, Matrix.mul_one]
  have hrow : ∀ i j, (∃ k, e i = Sum.inr k) → (V * N₀) i j = 0 := by
    rintro i j ⟨k, hk⟩
    rw [hVN, Matrix.mul_apply]
    refine sum_eq_zero fun l _ => ?_
    rw [submatrix_apply, hk]
    rcases h : e l with l' | l' <;> simp
  set NV := V.map C * N
  have hNV : ∀ i j, (NV i j).eval a = (V * N₀) i j := fun i j => by
    simp [NV, N₀, Matrix.mul_apply, eval_finsetSum]
  have hroot : ∀ i j, (∃ k, e i = Sum.inr k) → (NV i j).IsRoot a := fun i j hi => by
    rw [IsRoot.def, hNV, hrow i j hi]
  let d : γ → F[X] := fun i => Sum.elim (fun _ => 1) (fun _ => X - C a) (e i)
  let N' : Matrix γ γ F[X] := fun i j =>
    Sum.elim (fun _ => NV i j) (fun _ => NV i j /ₘ (X - C a)) (e i)
  have hfac : NV = diagonal d * N' := by
    refine Matrix.ext fun i j => ?_
    rw [diagonal_mul]
    simp only [d, N']
    rcases hi : e i with k | k
    · simp
    · simp only [Sum.elim_inr]
      exact ((mul_divByMonic_eq_iff_isRoot).2 (hroot i j ⟨k, hi⟩)).symm
  have hdet : C V.det * N.det = (X - C a) ^ (Fintype.card γ - N₀.rank) * N'.det := by
    have h1 : NV.det = C V.det * N.det := by
      simp only [NV]
      rw [det_mul, det_map]
    rw [← h1, hfac, det_mul, det_diagonal]
    congr 1
    rw [← e.symm.prod_comp d, Fintype.prod_sum_type]
    simp [d]
  have hVu : IsUnit (C V.det) := (isUnit_iff_isUnit_det V).1 hV |>.map C
  obtain ⟨u, hu⟩ := hVu
  refine ⟨↑u⁻¹ * N'.det, ?_⟩
  calc N.det = ↑u⁻¹ * (C V.det * N.det) := by rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]
    _ = _ := by rw [hdet]; ring

theorem rank_mul_card_le {m n : Type*} [Fintype m] [Fintype n] (L : Matrix m n F[X])
    (Δ : Finset F) {α β : ℕ} (hdeg : ∀ i j, (L i j).natDegree ≤ α)
    (hrank : ∀ a ∈ Δ, (L.map (eval a)).rank ≤ β) :
    (L.map (algebraMap F[X] (RatFunc F))).rank * Δ.card ≤
      β * Δ.card + α * (L.map (algebraMap F[X] (RatFunc F))).rank := by
  classical
  set γ := (L.map (algebraMap F[X] (RatFunc F))).rank
  by_cases hγ : γ ≤ β
  · exact (Nat.mul_le_mul_right _ hγ).trans (Nat.le_add_right _ _)
  push Not at hγ
  obtain ⟨e, f, hef⟩ := exists_submatrix_det_ne_zero (L.map (algebraMap F[X] (RatFunc F)))
  set N := L.submatrix e f
  have hN : N.det ≠ 0 := by
    intro h0
    apply hef
    rw [submatrix_map, det_map, h0, map_zero]
  have hra : ∀ a ∈ Δ, (N.map (eval a)).rank ≤ β := fun a ha =>
    (rank_submatrix_le (L.map (eval a)) e f).trans (hrank a ha)
  have hdvd : (∏ a ∈ Δ, (X - C a) ^ (γ - (N.map (eval a)).rank)) ∣ N.det := by
    refine Finset.prod_dvd_of_coprime ?_ fun a _ => ?_
    · intro a _ b _ hab
      exact (pairwise_coprime_X_sub_C (s := fun x : F => x) Function.injective_id hab).pow
    · have h := X_sub_C_pow_dvd_det N a
      rwa [Fintype.card_fin] at h
  have hmonic : (∏ a ∈ Δ, (X - C a) ^ (γ - (N.map (eval a)).rank)).Monic :=
    monic_prod_of_monic _ _ fun a _ => (monic_X_sub_C a).pow _
  have hdeg1 : ∑ a ∈ Δ, (γ - (N.map (eval a)).rank) ≤ N.det.natDegree := by
    have h := Polynomial.natDegree_le_of_dvd hdvd hN
    rwa [natDegree_prod_of_monic _ _ fun a _ => (monic_X_sub_C a).pow _,
      sum_congr rfl fun a _ => by
        rw [(monic_X_sub_C a).natDegree_pow, natDegree_X_sub_C, mul_one]] at h
  have hdeg2 : N.det.natDegree ≤ γ * α := by
    have h := natDegree_det_le N (α := α) fun i j => hdeg _ _
    rwa [Fintype.card_fin] at h
  have hsum : ∑ _a ∈ Δ, (γ - β) ≤ ∑ a ∈ Δ, (γ - (N.map (eval a)).rank) :=
    sum_le_sum fun a ha => Nat.sub_le_sub_left (hra a ha) γ
  rw [sum_const, smul_eq_mul] at hsum
  have h3 : Δ.card * (γ - β) ≤ γ * α := (hsum.trans hdeg1).trans hdeg2
  have h4 : Δ.card * (γ - β) + Δ.card * β = Δ.card * γ := by
    rw [← mul_add, Nat.sub_add_cancel hγ.le]
  nlinarith

end B0138
