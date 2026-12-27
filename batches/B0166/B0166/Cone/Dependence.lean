module

public import B0166.Cone.Relation

@[expose] public section

noncomputable section

namespace B0166

open MvPolynomial Finset Module

variable {F : Type*} [Field F] {N : ℕ} {Z : Set (Fin N → F)} {r : ℕ}
  {f : Fin r → MvPolynomial (Fin N) F} {deg : Fin r → ℕ} {M : ℕ}

open scoped Classical in
def spanStepGenerators (Z : Set (Fin N → F)) (f : Fin r → MvPolynomial (Fin N) F) (M t : ℕ) :
    Finset (Z → F) :=
  (univ : Finset ((Fin N → Fin M) × (Fin r → Fin (t + 1)))).image fun ab =>
    restrictPoly Z (monomialProduct f (fun i => (ab.1 i : ℕ)) (fun j => (ab.2 j : ℕ)))

theorem spanStep_le_generators (hdeg : ∀ j, 1 ≤ deg j) (t : ℕ) :
    spanStep Z f deg M t ≤ Submodule.span F (spanStepGenerators Z f M t : Set (Z → F)) := by
  classical
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨α, β, hα, hw, rfl⟩
  refine Submodule.subset_span ?_
  simp only [spanStepGenerators, coe_image, coe_univ, Set.image_univ, Set.mem_range]
  have hβ : ∀ j, β j < t + 1 := by
    intro j
    have h1 : β j * deg j ≤ ∑ j, β j * deg j :=
      single_le_sum (f := fun j => β j * deg j) (fun _ _ => Nat.zero_le _) (mem_univ j)
    have h2 : β j ≤ β j * deg j := Nat.le_mul_of_pos_right _ (hdeg j)
    unfold productWeight at hw
    omega
  exact ⟨(fun i => ⟨α i, hα i⟩, fun j => ⟨β j, hβ j⟩), rfl⟩

theorem finrank_generators_le (t : ℕ) :
    finrank F (Submodule.span F (spanStepGenerators Z f M t : Set (Z → F))) ≤
      M ^ N * (t + 1) ^ r := by
  classical
  refine (finrank_span_finset_le_card _).trans ?_
  refine (card_image_le).trans ?_
  simp [Fintype.card_prod]

theorem eval_sum_monomial {K : Type*} [Fintype K] [DecidableEq K] {s : ℕ}
    (g : (K → Fin (s + 1)) → F) (y : K → F) :
    eval y (∑ κ, g κ • monomial (Finsupp.equivFunOnFinite.symm fun k => (κ k : ℕ)) (1 : F)) =
      ∑ κ, g κ * ∏ k, y k ^ (κ k : ℕ) := by
  rw [map_sum]
  refine sum_congr rfl fun κ _ => ?_
  rw [smul_eval, eval_monomial, one_mul, Finsupp.prod_fintype]
  · rfl
  · intro k; rw [pow_zero]

theorem coeff_sum_monomial {K : Type*} [Fintype K] [DecidableEq K] {s : ℕ}
    (g : (K → Fin (s + 1)) → F) (κ₀ : K → Fin (s + 1)) :
    (∑ κ, g κ • monomial (Finsupp.equivFunOnFinite.symm fun k => (κ k : ℕ)) (1 : F)).coeff
      (Finsupp.equivFunOnFinite.symm fun k => (κ₀ k : ℕ)) = g κ₀ := by
  classical
  rw [coeff_sum, sum_eq_single κ₀]
  · rw [coeff_smul, coeff_monomial, ite_eq_left rfl, smul_eq_mul, mul_one]
  · intro κ _ hκ
    rw [coeff_smul, coeff_monomial, ite_eq_right, smul_zero]
    intro h
    apply hκ
    funext k
    have := congrArg (fun e => e k) (Finsupp.equivFunOnFinite.symm.injective h)
    exact Fin.ext this
  · simp

theorem exists_polynomial_relation [IsAlgClosed F] (E : Finset (MvPolynomial (Fin N) F))
    (hE : ∀ e ∈ E, ∃ k, e.IsHomogeneous k) (f : Fin r → MvPolynomial (Fin N) F)
    (deg : Fin r → ℕ) (hf : ∀ j, (f j).IsHomogeneous (deg j)) (hdeg : ∀ j, 1 ≤ deg j)
    (H : ∀ x ∈ zeroSet E, (∀ j, eval x (f j) = 0) → x = 0)
    (h : Fin (r + 1) → MvPolynomial (Fin N) F) :
    ∃ P : MvPolynomial (Fin (r + 1)) F, P ≠ 0 ∧
      ∀ x ∈ zeroSet E, eval (fun k => eval x (h k)) P = 0 := by
  classical
  obtain ⟨M, hM1, hdegM, hdec⟩ := exists_power_decomposition E hE f deg hf H
  set Z := zeroSet E
  set D := ∑ k, (h k).totalDegree + 1
  have hD : ∀ k, (h k).totalDegree ≤ D := fun k => by
    have := single_le_sum (f := fun k => (h k).totalDegree) (fun _ _ => Nat.zero_le _)
      (mem_univ k)
    beta_reduce at this
    omega
  set s := M ^ N * (D * (r + 1) + 1) ^ r
  set T := D * (r + 1) * s
  let v : (Fin (r + 1) → Fin (s + 1)) → (Z → F) := fun κ =>
    restrictPoly Z (∏ k, h k ^ (κ k : ℕ))
  have hv : ∀ κ, v κ ∈ spanStep Z f deg M T := by
    intro κ
    refine restrict_mem_spanStep hdeg hM1 hdegM hdec T _ ?_
    refine (totalDegree_prod_le _ _).trans ?_
    calc ∑ k, (h k ^ (κ k : ℕ)).totalDegree ≤ ∑ _k : Fin (r + 1), s * D := by
          refine sum_le_sum fun k _ => (totalDegree_pow _ _).trans ?_
          exact Nat.mul_le_mul (Nat.lt_succ_iff.mp (κ k).2) (hD k)
      _ = T := by simp [T]; ring
  by_contra hno
  push Not at hno
  have hli : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let P : MvPolynomial (Fin (r + 1)) F :=
      ∑ κ, g κ • monomial (Finsupp.equivFunOnFinite.symm fun k => (κ k : ℕ)) (1 : F)
    have hP : P = 0 := by
      by_contra hP0
      obtain ⟨x, hx, hne⟩ := hno P hP0
      apply hne
      rw [eval_sum_monomial]
      have := congrFun hg ⟨x, hx⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v, restrictPoly_apply,
        map_prod, map_pow, Pi.zero_apply] at this
      exact this
    intro κ₀
    have := coeff_sum_monomial (K := Fin (r + 1)) g κ₀
    rw [← this]
    change P.coeff _ = 0
    rw [hP]
    simp
  have hle : Submodule.span F (Set.range v) ≤
      Submodule.span F (spanStepGenerators Z f M T : Set (Z → F)) :=
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr hv)).trans
      (spanStep_le_generators hdeg T)
  have hcard := finrank_span_eq_card hli
  have : FiniteDimensional F (Submodule.span F (spanStepGenerators Z f M T : Set (Z → F))) :=
    FiniteDimensional.span_finset F _
  have hfin := Submodule.finrank_mono hle
  rw [hcard, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hfin
  have hgen := finrank_generators_le (Z := Z) (f := f) (M := M) T
  have h1 : T + 1 ≤ (D * (r + 1) + 1) * (s + 1) := by
    simp only [T]
    nlinarith [Nat.zero_le (D * (r + 1)), Nat.zero_le s]
  have h2 : (T + 1) ^ r ≤ (D * (r + 1) + 1) ^ r * (s + 1) ^ r := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left h1 r
  have h3 : M ^ N * (T + 1) ^ r ≤ s * (s + 1) ^ r :=
    calc M ^ N * (T + 1) ^ r ≤ M ^ N * ((D * (r + 1) + 1) ^ r * (s + 1) ^ r) :=
          Nat.mul_le_mul_left _ h2
      _ = s * (s + 1) ^ r := by simp only [s]; ring
  have h4 : (s + 1) ^ (r + 1) ≤ s * (s + 1) ^ r := hfin.trans (hgen.trans h3)
  have h5 : s * (s + 1) ^ r < (s + 1) ^ (r + 1) := by
    rw [pow_succ, mul_comm s]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self s) (pow_pos (Nat.succ_pos s) r)
  omega

theorem le_of_forms_trivial_zero [IsAlgClosed F] (f : Fin r → MvPolynomial (Fin N) F)
    (deg : Fin r → ℕ) (hf : ∀ j, (f j).IsHomogeneous (deg j)) (hdeg : ∀ j, 1 ≤ deg j)
    (H : ∀ x : Fin N → F, (∀ j, eval x (f j) = 0) → x = 0) : N ≤ r := by
  by_contra hlt
  push Not at hlt
  obtain ⟨P, hP, hPx⟩ := exists_polynomial_relation (∅ : Finset (MvPolynomial (Fin N) F))
    (by simp) f deg hf hdeg (fun x _ => H x) (fun k => X ⟨k.val, by omega⟩)
  apply hP
  refine MvPolynomial.funext fun y => ?_
  rw [map_zero]
  let x : Fin N → F := fun i => if h : i.val < r + 1 then y ⟨i.val, h⟩ else 0
  have hy : (fun k : Fin (r + 1) => x ⟨k.val, by omega⟩) = y := by
    funext k
    show (if h : k.val < r + 1 then y ⟨k.val, h⟩ else 0) = y k
    rw [dite_eq_left k.isLt]
  have hmem : x ∈ zeroSet (∅ : Finset (MvPolynomial (Fin N) F)) :=
    fun e he => absurd he (Finset.notMem_empty e)
  have := hPx x hmem
  simp only [eval_X] at this
  calc eval y P = eval (fun k : Fin (r + 1) => x ⟨k.val, by omega⟩) P := by rw [hy]
    _ = 0 := this

end B0166
