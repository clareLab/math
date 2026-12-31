module

public import B0197.Flatness.Constant
public import B0197.Product.ProductEstimate
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology

noncomputable section

variable {k : ℕ}

abbrev horizontalBasis (k : ℕ) := stdOrthonormalBasis ℝ (HorizontalSpace k)

abbrev FieldIndex (k N : ℕ) := Fin N × Fin (Module.finrank ℝ (HorizontalSpace k))

def fieldCoordinates (hk : 0 < k) {N : ℕ} (b : Fin N → Test k) (x : Heis k) :
    FieldIndex k N → ℝ :=
  fun i => inner ℝ (gradientField hk (b i.1) x) (horizontalBasis k i.2)

theorem exists_list_field_bound (hk : 0 < k) {N : ℕ} (l : List (FieldIndex k N))
    (s : Fin (Module.finrank ℝ (HorizontalSpace k))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : Fin N → Test k, (∀ q, b q ∈ testBall k) → ∀ a : Test k,
      a ∈ testBall k → ∀ J : Finset ℤ, (∀ q, (b q).support ⊆ J) → a.support ⊆ J →
      ∃ G : HorizontalFields k, (∀ x, G x = ((l.map (fieldCoordinates hk b x)).prod *
        inner ℝ (gradientField hk a x) (horizontalBasis k s)) • horizontalBasis k s) ∧
        ∀ Λ : StrongDual ℝ (HorizontalFields k),
          |Λ G| ≤ C * √(auxiliaryEnergy hk J Λ) := by
  set B := horizontalBasis k
  set m := l.length
  set p' : Fin (m + 1) → (Fin k → ℝ) × (Fin k → ℝ) :=
    Fin.snoc (fun t : Fin m => (horizontalEquiv k).symm (B (l[t.1]).2))
      ((horizontalEquiv k).symm (B s))
  obtain ⟨C₁, -, hC₁⟩ := exists_monomial_lift hk m p'
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_monomial_bound hk m p'
  refine ⟨C₂ * ‖B s‖, by positivity, fun b hb a ha J hJ haJ => ?_⟩
  set b' : Fin (m + 1) → Test k := Fin.snoc (fun t : Fin m => b (l[t.1]).1) a
  have hb' : ∀ t, b' t ∈ testBall k := fun t => by
    refine Fin.lastCases ?_ (fun t => ?_) t
    · simp only [b', Fin.snoc_last]
      exact ha
    · simp only [b', Fin.snoc_castSucc]
      exact hb _
  have hJ' : ∀ t, (b' t).support ⊆ J := fun t => by
    refine Fin.lastCases ?_ (fun t => ?_) t
    · simp only [b', Fin.snoc_last]
      exact haJ
    · simp only [b', Fin.snoc_castSucc]
      exact hJ _
  obtain ⟨A, hA, -⟩ := hC₁ b' hb' J hJ' (B s)
  have hprod : ∀ x, ∏ t, inner ℝ (gradientField hk (b' t) x) (horizontalEquiv k (p' t)) =
      (l.map (fieldCoordinates hk b x)).prod * inner ℝ (gradientField hk a x) (B s) := by
    intro x
    rw [Fin.prod_univ_castSucc]
    simp only [b', p', Fin.snoc_castSucc, Fin.snoc_last, ContinuousLinearEquiv.apply_symm_apply]
    rw [← Fin.prod_univ_fun_getElem l (fieldCoordinates hk b x)]
    rfl
  set G := ∑ j ∈ J, (auxiliaryField hk j).synthesis hk (A j)
  have hG : ∀ x, G x = ((l.map (fieldCoordinates hk b x)).prod *
      inner ℝ (gradientField hk a x) (B s)) • B s := fun x => by
    rw [sum_apply_fields, hA, hprod]
  refine ⟨G, hG, fun Λ => ?_⟩
  have h := hC₂ b' hb' J hJ' (B s) G (fun x => by rw [hG, hprod]) Λ
  exact h

theorem prod_map_toList_fieldCoordinates (hk : 0 < k) {N : ℕ} (b : Fin N → Test k) (x : Heis k)
    (u : FieldIndex k N →₀ ℕ) :
    (u.toMultiset.toList.map (fieldCoordinates hk b x)).prod =
      u.prod fun i e => fieldCoordinates hk b x i ^ e := by
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList, Finsupp.toMultiset_map,
    Finsupp.prod_toMultiset,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]

theorem exists_polynomial_field (hk : 0 < k) {N : ℕ} (P : MvPolynomial (FieldIndex k N) ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : Fin N → Test k, (∀ q, b q ∈ testBall k) → ∀ a : Test k,
      a ∈ testBall k → ∀ J : Finset ℤ, (∀ q, (b q).support ⊆ J) → a.support ⊆ J →
      ∃ G : HorizontalFields k,
        (∀ x, G x = MvPolynomial.eval (fieldCoordinates hk b x) P • gradientField hk a x) ∧
        ∀ Λ : StrongDual ℝ (HorizontalFields k),
          |Λ G| ≤ C * √(auxiliaryEnergy hk J Λ) := by
  set B := horizontalBasis k
  induction P using MvPolynomial.induction_on' with
  | monomial u c =>
    choose C hC0 hC using fun s => exists_list_field_bound hk u.toMultiset.toList s
    refine ⟨|c| * ∑ s, C s, mul_nonneg (abs_nonneg c) (Finset.sum_nonneg fun s _ => hC0 s),
      fun b hb a ha J hJ haJ => ?_⟩
    choose G hG hGb using fun s => hC s b hb a ha J hJ haJ
    refine ⟨c • ∑ s, G s, fun x => ?_, fun Λ => ?_⟩
    · rw [smul_apply, finset_sum_apply_fields, MvPolynomial.eval_monomial,
        ← prod_map_toList_fieldCoordinates hk b x u]
      simp only [hG]
      conv_rhs => rw [← B.sum_repr' (gradientField hk a x)]
      rw [Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [smul_smul, smul_smul, real_inner_comm (B s) (gradientField hk a x)]
      congr 1
      ring
    · rw [map_smul, map_sum, smul_eq_mul, abs_mul]
      have h1 : |∑ s, Λ (G s)| ≤ (∑ s, C s) * √(auxiliaryEnergy hk J Λ) := by
        rw [Finset.sum_mul]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => hGb s Λ)
      calc |c| * |∑ s, Λ (G s)| ≤ |c| * ((∑ s, C s) * √(auxiliaryEnergy hk J Λ)) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg c)
        _ = |c| * ∑ s, C s * √(auxiliaryEnergy hk J Λ) := by rw [Finset.sum_mul]
        _ = _ := by rw [← Finset.sum_mul]; ring
  | add p q hp hq =>
    obtain ⟨Cp, hCp0, hCp⟩ := hp
    obtain ⟨Cq, hCq0, hCq⟩ := hq
    refine ⟨Cp + Cq, add_nonneg hCp0 hCq0, fun b hb a ha J hJ haJ => ?_⟩
    obtain ⟨Gp, hGp, hGpb⟩ := hCp b hb a ha J hJ haJ
    obtain ⟨Gq, hGq, hGqb⟩ := hCq b hb a ha J hJ haJ
    refine ⟨Gp + Gq, fun x => ?_, fun Λ => ?_⟩
    · rw [add_apply, hGp, hGq, map_add, add_smul]
    · rw [map_add, add_mul]
      exact (abs_add_le _ _).trans (add_le_add (hGpb Λ) (hGqb Λ))

theorem exists_polynomial_field_bound (hk : 0 < k) {N : ℕ}
    (P : MvPolynomial (FieldIndex k N) ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : Fin N → Test k, (∀ q, b q ∈ testBall k) → ∀ a : Test k,
      a ∈ testBall k → ∀ J : Finset ℤ, (∀ q, (b q).support ⊆ J) → a.support ⊆ J →
      ∀ G : HorizontalFields k,
        (∀ x, G x = MvPolynomial.eval (fieldCoordinates hk b x) P • gradientField hk a x) →
        ∀ Λ : StrongDual ℝ (HorizontalFields k), |Λ G| ≤ C * √(auxiliaryEnergy hk J Λ) := by
  obtain ⟨C, hC0, hC⟩ := exists_polynomial_field hk P
  refine ⟨C, hC0, fun b hb a ha J hJ haJ G hG Λ => ?_⟩
  obtain ⟨G', hG', hG'b⟩ := hC b hb a ha J hJ haJ
  have e : G = G' := ZeroAtInftyContinuousMap.ext fun x => by rw [hG, hG']
  rw [e]
  exact hG'b Λ

end

end B0197
