module

public import B0166.Cone.Dependence
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

noncomputable section

namespace B0166

open MvPolynomial Finset Matrix

variable {F : Type*} [Field F] {d e r : ℕ}

abbrev MonomialIndex (d D : ℕ) : Type := {s : Fin d →₀ ℕ // s ∈ finsuppAntidiag univ D}

abbrev ColIndex (d M i r : ℕ) : Type := MonomialIndex d (M - i) × Fin r

theorem mem_degreeMonomials {D : ℕ} {s : Fin d →₀ ℕ} :
    s ∈ finsuppAntidiag univ D ↔ s.degree = D := by
  rw [mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  simp

theorem degree_of_coeff_ne_zero {D : ℕ} {p : MvPolynomial (Fin d) F} (hp : p.IsHomogeneous D)
    {s : Fin d →₀ ℕ} (hs : p.coeff s ≠ 0) : s.degree = D := by
  have := hp hs
  rw [Finsupp.degree_eq_weight_one]
  exact this

theorem homogeneous_eq_sum {D : ℕ} {p : MvPolynomial (Fin d) F} (hp : p.IsHomogeneous D) :
    p = ∑ γ ∈ finsuppAntidiag univ D, p.coeff γ • monomial γ 1 := by
  conv_lhs => rw [p.as_sum]
  rw [← sum_subset (s₁ := p.support) (s₂ := finsuppAntidiag univ D) ?h1 ?h2]
  · exact sum_congr rfl fun γ _ => by rw [smul_monomial, smul_eq_mul, mul_one]
  · intro γ hγ
    exact mem_degreeMonomials.mpr (degree_of_coeff_ne_zero hp (mem_support_iff.mp hγ))
  · intro γ _ hγ
    rw [notMem_support_iff.mp hγ, zero_smul]

theorem exists_monomial_combination [IsAlgClosed F] {i : ℕ} (hi : 1 ≤ i)
    (f : Fin r → MvPolynomial (Fin d) F) (hf : ∀ j, (f j).IsHomogeneous i)
    (H : ∀ y : Fin d → F, (∀ j, eval y (f j) = 0) → y = 0) :
    ∃ M : ℕ, i ≤ M ∧ ∀ δ ∈ finsuppAntidiag univ M, ∃ g : Fin r → MvPolynomial (Fin d) F,
      (∀ j, (g j).IsHomogeneous (M - i)) ∧ monomial δ 1 = ∑ j, g j * f j := by
  classical
  obtain ⟨M0, hM0, hdegM, hdec⟩ := exists_power_decomposition (∅ : Finset (MvPolynomial (Fin d) F))
    (by simp) f (fun _ => i) hf (fun x _ => H x)
  have hpoly : ∀ k : Fin d, ∃ g : Fin r → MvPolynomial (Fin d) F,
      (∀ j, (g j).IsHomogeneous (M0 - i)) ∧ X k ^ M0 = ∑ j, g j * f j := by
    intro k
    obtain ⟨g, -, hg⟩ := hdec k
    have hfun : X k ^ M0 = ∑ j, g j * f j := by
      refine MvPolynomial.funext fun y => ?_
      have := congrFun hg ⟨y, fun e he => absurd he (notMem_empty e)⟩
      simpa [restrictPoly_apply] using this
    refine ⟨fun j => homogeneousComponent (M0 - i) (g j), fun j =>
      homogeneousComponent_isHomogeneous _ _, ?_⟩
    have := congrArg (homogeneousComponent M0) hfun
    rw [homogeneousComponent_eq_self (isHomogeneous_X_pow k M0), map_sum] at this
    rw [this]
    refine sum_congr rfl fun j _ => ?_
    rw [homogeneousComponent_mul_homogeneous _ _ (hf j), ite_eq_left (hdegM j)]
  choose g hg hgeq using hpoly
  refine ⟨d * M0 + i, by omega, fun δ hδ => ?_⟩
  rw [mem_degreeMonomials, Finsupp.degree_eq_sum] at hδ
  by_cases hd : d = 0
  · subst hd
    simp at hδ
    omega
  have hiM0 : i ≤ M0 := by
    by_cases hr : r = 0
    · exfalso
      have h0 := H (Pi.single ⟨0, by omega⟩ 1) (fun j => absurd j.2 (by omega))
      have := congrFun h0 ⟨0, by omega⟩
      simp at this
    · exact hdegM ⟨0, by omega⟩
  have hdM0 : M0 ≤ d * M0 := Nat.le_mul_of_pos_left M0 (by omega)
  obtain ⟨k, hk⟩ : ∃ k, M0 ≤ δ k := by
    by_contra hno
    push Not at hno
    have : ∑ k, δ k < ∑ _k : Fin d, M0 := sum_lt_sum_of_nonempty (univ_nonempty_iff.mpr
      ⟨⟨0, by omega⟩⟩) fun k _ => hno k
    simp at this
    nlinarith
  obtain ⟨δ', hδ'def⟩ : ∃ δ' : Fin d →₀ ℕ, δ' = δ - Finsupp.single k M0 := ⟨_, rfl⟩
  have hsplit : (monomial δ 1 : MvPolynomial (Fin d) F) = X k ^ M0 * monomial δ' 1 := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    rw [hδ'def]
    rw [add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr hk)]
  have hδ'deg : δ'.degree = d * M0 + i - M0 := by
    have e1 := Finset.add_sum_erase univ (fun l => δ' l) (mem_univ k)
    have e2 := Finset.add_sum_erase univ (fun l => δ l) (mem_univ k)
    beta_reduce at e1 e2
    have h1 : ∑ l ∈ univ.erase k, δ' l = ∑ l ∈ univ.erase k, δ l := sum_congr rfl fun l hl => by
      simp [hδ'def, Ne.symm (ne_of_mem_erase hl)]
    have h2 : δ' k = δ k - M0 := by simp [hδ'def]
    rw [Finsupp.degree_eq_sum]
    omega
  refine ⟨fun j => g k j * monomial δ' 1, fun j => ?_, ?_⟩
  · have := (hg k j).mul (isHomogeneous_monomial (1 : F) hδ'deg)
    convert this using 1
    have := hiM0
    have := hdM0
    omega
  · rw [hsplit, hgeq k, sum_mul]
    exact sum_congr rfl fun j _ => by ring

theorem isHomogeneous_map_eval {i : ℕ} {p : MvPolynomial (Fin d) (MvPolynomial (Fin e) F)}
    (hp : p.IsHomogeneous i) (u : Fin e → F) : (map (eval u) p).IsHomogeneous i := by
  intro s hs
  rw [coeff_map] at hs
  exact hp fun h => hs (by rw [h, map_zero])

theorem forms_open [IsAlgClosed F] {i : ℕ} (hi : 1 ≤ i)
    (f : Fin r → MvPolynomial (Fin d) (MvPolynomial (Fin e) F)) (hf : ∀ j, (f j).IsHomogeneous i)
    (u0 : Fin e → F) (hu0 : ∀ y : Fin d → F, (∀ j, eval y (map (eval u0) (f j)) = 0) → y = 0) :
    ∃ q : MvPolynomial (Fin e) F, eval u0 q ≠ 0 ∧ ∀ u : Fin e → F, eval u q ≠ 0 →
      ∀ y : Fin d → F, (∀ j, eval y (map (eval u) (f j)) = 0) → y = 0 := by
  classical
  obtain ⟨M, hiM, hcomb⟩ := exists_monomial_combination hi (fun j => map (eval u0) (f j))
    (fun j => isHomogeneous_map_eval (hf j) u0) hu0
  choose! g hg hgeq using hcomb
  let A : Matrix (MonomialIndex d M) (ColIndex d M i r) (MvPolynomial (Fin e) F) := fun δ γj =>
    (monomial γj.1.val 1 * f γj.2).coeff δ.val
  have hA : ∀ (u : Fin e → F) (δ : MonomialIndex d M) (γj : ColIndex d M i r),
      (A.map (eval u)) δ γj =
      (monomial γj.1.val 1 * map (eval u) (f γj.2)).coeff δ.val := by
    intro u δ γj
    show eval u ((monomial γj.1.val 1 * f γj.2).coeff δ.val) = _
    rw [← coeff_map, map_mul, map_monomial, map_one]
  let B : Matrix (ColIndex d M i r) (MonomialIndex d M) F := fun γj δ =>
    (g δ.val γj.2).coeff γj.1.val
  have hmul : ∀ (u : Fin e → F) (c : (ColIndex d M i r) → F) (δ : MonomialIndex d M),
      (A.map (eval u) *ᵥ c) δ = (∑ γj : (ColIndex d M i r), c γj • (monomial γj.1.val 1 *
        map (eval u) (f γj.2))).coeff δ.val := by
    intro u c δ
    simp only [Matrix.mulVec, dotProduct, hA, coeff_sum, coeff_smul, smul_eq_mul]
    exact sum_congr rfl fun γj _ => mul_comm _ _
  have hAB : A.map (eval u0) * B = 1 := by
    ext δ1 δ
    have hcol : (A.map (eval u0) * B) δ1 δ = (A.map (eval u0) *ᵥ fun γj => B γj δ) δ1 := rfl
    rw [hcol, hmul]
    have hsum : ∑ γj : (ColIndex d M i r), B γj δ • (monomial γj.1.val 1 * map (eval u0) (f γj.2)) =
        monomial δ.val 1 := by
      rw [hgeq δ.val δ.2, Fintype.sum_prod_type, sum_comm]
      refine sum_congr rfl fun j _ => ?_
      conv_rhs => rw [homogeneous_eq_sum (hg δ.val δ.2 j), sum_mul]
      rw [← Finset.sum_coe_sort (finsuppAntidiag univ (M - i))]
      exact sum_congr rfl fun γ _ => by simp only [B, smul_mul_assoc]
    rw [hsum, coeff_monomial, Matrix.one_apply]
    by_cases h : δ = δ1
    · rw [ite_eq_left (congrArg Subtype.val h), ite_eq_left h.symm]
    · rw [ite_eq_right (fun h' => h (Subtype.ext h')), ite_eq_right (Ne.symm h)]
  let q : MvPolynomial (Fin e) F := (A * B.map C).det
  have hq : ∀ u, eval u q = (A.map (eval u) * B).det := by
    intro u
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul]
    congr 2
    ext γj δ
    simp
  refine ⟨q, by rw [hq, hAB, Matrix.det_one]; exact one_ne_zero, fun u hu y hy => ?_⟩
  rw [hq] at hu
  set P := A.map (eval u) * B
  have hP : IsUnit P.det := isUnit_iff_ne_zero.mpr hu
  funext k
  let δk : MonomialIndex d M :=
    ⟨Finsupp.single k M, mem_degreeMonomials.mpr (Finsupp.degree_single k M)⟩
  let c : (ColIndex d M i r) → F := B *ᵥ (P⁻¹ *ᵥ Pi.single δk 1)
  have hc : A.map (eval u) *ᵥ c = Pi.single δk 1 := by
    show A.map (eval u) *ᵥ (B *ᵥ (P⁻¹ *ᵥ Pi.single δk 1)) = _
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      show A.map (eval u) * B = P from rfl, Matrix.mul_nonsing_inv P hP, Matrix.one_mulVec]
  let Q : MvPolynomial (Fin d) F :=
    ∑ γj : (ColIndex d M i r), c γj • (monomial γj.1.val 1 * map (eval u) (f γj.2))
  have hQhom : Q.IsHomogeneous M := by
    refine IsHomogeneous.sum _ _ _ fun γj _ => ?_
    have h1 := (isHomogeneous_monomial (1 : F) (mem_degreeMonomials.mp γj.1.2)).mul
      (isHomogeneous_map_eval (hf γj.2) u)
    rw [Nat.sub_add_cancel hiM] at h1
    rw [smul_eq_C_mul]
    simpa using (isHomogeneous_C (Fin d) (c γj)).mul h1
  have hQcoeff : ∀ δ1 : MonomialIndex d M, Q.coeff δ1.val = if δ1 = δk then 1 else 0 := by
    intro δ1
    rw [← hmul, hc, Pi.single_apply]
  have hQeval : eval y Q = 0 := by
    simp only [Q, map_sum, smul_eval, eval_mul, hy, mul_zero, sum_const_zero]
  rw [homogeneous_eq_sum hQhom, ← Finset.sum_coe_sort] at hQeval
  simp only [map_sum, smul_eval, hQcoeff] at hQeval
  rw [sum_eq_single δk] at hQeval
  · rw [ite_eq_left rfl, one_mul, eval_monomial, Finsupp.prod_single_index (by simp), one_mul]
      at hQeval
    exact pow_eq_zero_iff (by omega) |>.mp hQeval
  · intro δ1 _ hne
    rw [ite_eq_right hne, zero_mul]
  · simp

end B0166
