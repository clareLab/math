module

public import B0060.Separation.I3
public import B0127.Gadget.QaModel
public import B0127.Separation.SystemK

@[expose] public section

namespace B0127

open B0060 B0060.Statements Matrix
open scoped ComplexOrder

universe u

section MatrixUnits

noncomputable def matrixUnit (a b : Fin 2) : M₂ := CStarMatrix.ofMatrix (Matrix.single a b 1)

theorem matrixUnit_mul (a b c e : Fin 2) :
    matrixUnit a b * matrixUnit c e = if b = c then matrixUnit a e else 0 := by
  by_cases h : b = c
  · subst h
    rw [ite_eq_left rfl]
    exact congrArg CStarMatrix.ofMatrix
      ((Matrix.single_mul_single_same (1 : ℂ) a b e (1 : ℂ)).trans (by rw [mul_one]))
  · rw [ite_eq_right h]
    exact congrArg CStarMatrix.ofMatrix
      (Matrix.single_mul_single_of_ne (1 : ℂ) a b c h (1 : ℂ))

theorem matrixUnit_add : matrixUnit 0 0 + matrixUnit 1 1 = 1 := by
  refine M₂_ext ?_ ?_ ?_ ?_ <;> simp [matrixUnit]

theorem star_matrixUnit (a b : Fin 2) : star (matrixUnit a b) = matrixUnit b a := by
  show CStarMatrix.ofMatrix (Matrix.single a b (1 : ℂ))ᴴ = _
  rw [Matrix.conjTranspose_single, star_one]
  rfl

variable {R 𝒞 : Type*} [CStarAlgebra R] [CStarAlgebra 𝒞] (ι : R →⋆ₐ[ℂ] 𝒞) (μ : M₂ →⋆ₐ[ℂ] 𝒞)
  (hc : ∀ r x, Commute (ι r) (μ x))

noncomputable def matrixUnitsSum (M : Matrix (Fin 2) (Fin 2) R) : 𝒞 :=
  ∑ a, ∑ b, μ (matrixUnit a b) * ι (M a b)

include hc in
theorem matrixUnits_term (a b c e : Fin 2) (x y : R) :
    μ (matrixUnit a b) * ι x * (μ (matrixUnit c e) * ι y) =
      if b = c then μ (matrixUnit a e) * ι (x * y) else 0 := by
  have h1 : μ (matrixUnit a b) * ι x * (μ (matrixUnit c e) * ι y) =
      μ (matrixUnit a b * matrixUnit c e) * ι (x * y) := by
    rw [map_mul, map_mul]
    calc μ (matrixUnit a b) * ι x * (μ (matrixUnit c e) * ι y) =
          μ (matrixUnit a b) * (ι x * μ (matrixUnit c e)) * ι y := by simp only [mul_assoc]
      _ = μ (matrixUnit a b) * (μ (matrixUnit c e) * ι x) * ι y := by rw [(hc x _).eq]
      _ = μ (matrixUnit a b) * μ (matrixUnit c e) * (ι x * ι y) := by simp only [mul_assoc]
  rw [h1, matrixUnit_mul]
  split_ifs
  · rfl
  · rw [map_zero, zero_mul]

include hc in
theorem star_matrixUnits_term (a b : Fin 2) (x : R) :
    star (μ (matrixUnit a b) * ι x) = μ (matrixUnit b a) * ι (star x) := by
  rw [star_mul, ← map_star, ← map_star, star_matrixUnit, (hc _ _).eq]

include hc in
theorem matrixUnitsSum_mul (M N : Matrix (Fin 2) (Fin 2) R) :
    matrixUnitsSum ι μ (M * N) = matrixUnitsSum ι μ M * matrixUnitsSum ι μ N := by
  simp only [matrixUnitsSum, Fin.sum_univ_two, add_mul, mul_add, matrixUnits_term ι μ hc,
    Matrix.mul_apply, map_add]
  simp only [show (0 : Fin 2) ≠ 1 from by decide, show (1 : Fin 2) ≠ 0 from by decide,
    ite_false, ite_true, add_zero, zero_add]
  abel

theorem matrixUnitsSum_one : matrixUnitsSum ι μ (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  simp only [matrixUnitsSum, Fin.sum_univ_two, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), map_one, map_zero, mul_one, mul_zero,
    add_zero, zero_add]
  rw [← map_add, matrixUnit_add, map_one]

theorem matrixUnitsSum_add (M N : Matrix (Fin 2) (Fin 2) R) :
    matrixUnitsSum ι μ (M + N) = matrixUnitsSum ι μ M + matrixUnitsSum ι μ N := by
  simp only [matrixUnitsSum, Matrix.add_apply, map_add, mul_add, Finset.sum_add_distrib]

include hc in
theorem matrixUnitsSum_star (M : Matrix (Fin 2) (Fin 2) R) :
    matrixUnitsSum ι μ (star M) = star (matrixUnitsSum ι μ M) := by
  simp only [matrixUnitsSum, Fin.sum_univ_two, star_add, star_matrixUnits_term ι μ hc,
    Matrix.star_apply]
  abel

noncomputable def matrixUnitsHom : Matrix (Fin 2) (Fin 2) R →+* 𝒞 where
  toFun := matrixUnitsSum ι μ
  map_one' := matrixUnitsSum_one ι μ
  map_mul' := matrixUnitsSum_mul ι μ hc
  map_zero' := by simp [matrixUnitsSum]
  map_add' := matrixUnitsSum_add ι μ

end MatrixUnits

section Realization

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]

def realization (X : KBase → R) : KVar → Matrix (Fin 2) (Fin 2) R
  | .base v => !![X v, 0; 0, X v]
  | .aux κ l => conjY (X (conjI κ)) (X (conjJ κ)) (signedK X κ) l

variable {X : KBase → R}

omit [Algebra ℂ R] [StarModule ℂ R] in
theorem KRelations.conjData (h : KRelations X) (hc : ∀ κ, Commute (X (conjJ κ)) (X (conjK κ)))
    (κ : Fin 11) : ConjData (X (conjI κ)) (X (conjJ κ)) (signedK X κ) := by
  have hk : IsSelfAdjoint (signedK X κ) ∧ signedK X κ * signedK X κ = 1 ∧
      Commute (X (conjJ κ)) (signedK X κ) := by
    unfold signedK
    split_ifs
    · exact ⟨(h.sa _).neg, by rw [neg_mul_neg, h.sq], (hc κ).neg_right⟩
    · exact ⟨h.sa _, h.sq _, hc κ⟩
  exact ⟨h.sa _, h.sa _, hk.1, h.sq _, h.sq _, hk.2.1, h.conj κ, hk.2.2.eq⟩

omit [Algebra ℂ R] [StarModule ℂ R] in
theorem KRelations.realization_sa_sq (h : KRelations X)
    (hc : ∀ κ, Commute (X (conjJ κ)) (X (conjK κ))) (v : KVar) :
    IsSelfAdjoint (realization X v) ∧ realization X v * realization X v = 1 := by
  cases v with
  | base v => exact ⟨diag_two_sa (h.sa v), diag_two_sq (h.sq v)⟩
  | aux κ l => exact ⟨(h.conjData hc κ).conjY_sa l, (h.conjData hc κ).conjY_sq l⟩

omit [Algebra ℂ R] [StarModule ℂ R] in
theorem KRelations.commutingTriple (h : KRelations X)
    (hc : ∀ κ, Commute (X (conjJ κ)) (X (conjK κ))) (γ : KCon) :
    CommutingTriple (realization X (γ.scope 0)) (realization X (γ.scope 1))
      (realization X (γ.scope 2)) (if γ.parity then -1 else 1) := by
  cases γ with
  | lin l =>
    have hl := h.lin l
    show CommutingTriple !![X (linScope l 0), 0; 0, X (linScope l 0)]
      !![X (linScope l 1), 0; 0, X (linScope l 1)] !![X (linScope l 2), 0; 0, X (linScope l 2)] 1
    refine ⟨diag_two_commute hl.ab, diag_two_commute hl.ac, diag_two_commute hl.bc, ?_⟩
    rw [diag_two_mul, diag_two_mul, hl.prod, one_fin_two]
  | conj κ r =>
    have hd := h.conjData hc κ
    fin_cases r
    · exact hd.t₀
    · exact hd.t₁
    · exact hd.t₂
    · exact hd.t₃
    · exact hd.t₄
    · by_cases hκ : κ = 4
      · subst hκ
        have hk : signedK X 4 = -X .a := ite_eq_left rfl
        rw [hk] at hd
        exact commutingTriple_of_neg hd.t₅.1 hd.sq₇ hd.sq₆ (hd.t₅.2.trans (diag_two_neg _))
      · have hk : signedK X κ = X (conjK κ) := ite_eq_right hκ
        simp only [KCon.parity, hκ, decide_false, Bool.and_false, Bool.false_eq_true, ite_false]
        show CommutingTriple !![X (conjJ κ), 0; 0, signedK X κ]
          !![X (conjJ κ) * signedK X κ, 0; 0, 1] !![X (conjK κ), 0; 0, X (conjK κ)] 1
        rw [hk] at hd ⊢
        exact commutingTriple_of hd.t₅.1 hd.sq₇ hd.sq₆ hd.t₅.2

theorem KRelations.isSolution (h : KRelations X)
    (hc : ∀ κ, Commute (X (conjJ κ)) (X (conjK κ))) :
    IsSolution systemK fun v b => halfProj (realization X v) b := by
  have hss := h.realization_sa_sq hc
  have htr := h.commutingTriple hc
  have hcomm : ∀ (γ : KCon) (i j : Fin 3),
      Commute (realization X (γ.scope i)) (realization X (γ.scope j)) := by
    intro γ i j
    have t := htr γ
    fin_cases i <;> fin_cases j
    all_goals first
      | exact Commute.refl _ | exact t.ab | exact t.ac | exact t.bc
      | exact t.ab.symm | exact t.ac.symm | exact t.bc.symm
  have key : ∀ (γ : KCon) (t : Fin 3 → Bool), t ∉ KCon.allowed γ →
      (List.ofFn fun i => halfProj (realization X (γ.scope i)) (t i)).prod = 0 := by
    intro γ t ht
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
      List.prod_cons, List.prod_cons, List.prod_nil, mul_one]
    exact halfProj_prod_eq_zero (fun k => realization X (γ.scope k)) (fun k l => hcomm γ k l)
      (fun _ => (hss _).2) γ.parity (htr γ).prod (t 0) (t 1) (t 2)
      fun hx => ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
  refine ⟨fun v b => halfProj_proj (hss v).1 (hss v).2 b, fun v => ?_,
    fun γ i j a b => halfProj_commute_halfProj (hcomm γ i j) a b, fun γ t ht => key γ t ht⟩
  show ∑ b : Bool, halfProj (realization X v) b = 1
  rw [Fintype.sum_bool, add_comm, halfProj_add]

end Realization

theorem solvable_qa_of_krelations {R : Type u} [CStarAlgebra R] (hR : Statements.qaModel R)
    {X : KBase → R}
    (h : KRelations X) (hc : ∀ κ, Commute (X (conjJ κ)) (X (conjK κ))) :
    SolvableIn Statements.qaModel.{u} systemK := by
  obtain ⟨𝒞, _, ι, μ, h𝒞, hcomm⟩ := qaModel.exists_commCopies_m₂ hR
  exact ⟨𝒞, inferInstance, h𝒞, _, isSolution_map (φ := matrixUnitsHom ι μ hcomm)
    (matrixUnitsSum_star ι μ hcomm) (h.isSolution hc)⟩

end B0127
