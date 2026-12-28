module

public import B0176.Series.FieldExtension
public import B0176.Series.ProjectedRelations

@[expose] public section

noncomputable section

namespace B0176

open Matrix

universe u v w

namespace Series

variable {K : Type u} [Field K] {X : Type w} {a b r : ℕ} {A : Mat (Series K X) a b}
  {J₀ : Finset X}

variable {M T : Set (Fin a → Series K X)}

def IndependentModulo (T : Set (Fin a → Series K X))
    {l : ℕ} (u : Fin l → Fin a → Series K X) : Prop :=
  ∀ c : Fin l → K, (fun i => ∑ j, u j i * C (c j)) ∈ T → c = 0

theorem exists_maximal_family
    (hr : ∀ {l : ℕ} (u : Fin l → Fin a → Series K X), (∀ j, u j ∈ M) → r < l →
      ∃ c ≠ (0 : Fin l → K), (fun i => ∑ j, u j i * C (c j)) ∈ T) :
    ∃ (l : ℕ) (u : Fin l → Fin a → Series K X), l ≤ r ∧
      (∀ j, u j ∈ M) ∧ IndependentModulo T u ∧
      ∀ y ∈ M, ¬ IndependentModulo T (Fin.cons y u) := by
  classical
  let S : Set ℕ := {l | ∃ u : Fin l → Fin a → Series K X,
    (∀ j, u j ∈ M) ∧ IndependentModulo T u}
  have hbound : ∀ l ∈ S, l ≤ r := by
    rintro l ⟨u, hu, hi⟩
    by_contra! h
    obtain ⟨c, hc, hmem⟩ := hr u hu h
    exact hc (hi c hmem)
  have h0 : 0 ∈ S := ⟨fun _ => 0, fun j => Fin.elim0 j, fun _ _ => Subsingleton.elim _ _⟩
  have hb : BddAbove S := ⟨r, fun {l} hl => hbound l hl⟩
  have hl := Nat.sSup_mem (s := S) ⟨0, h0⟩ hb
  obtain ⟨u, hu, hi⟩ := hl
  refine ⟨sSup S, u, hbound _ ⟨u, hu, hi⟩, hu, hi, fun y hy h => ?_⟩
  have hs : sSup S + 1 ∈ S := by
    refine ⟨Fin.cons y u, fun j => ?_, h⟩
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa using hy
    · simpa using hu i
  exact Nat.not_succ_le_self _ (le_csSup hb hs)

theorem exists_generators_of_relations
    (hmul : ∀ {y}, y ∈ T → ∀ c : K, (fun i => y i * C c) ∈ T)
    (htail : ∀ {y}, y ∈ T → coeffVec y [] = 0 ∧ ∀ x, (fun i => rightQuotient x (y i)) ∈ M)
    (hr : ∀ {l : ℕ} (u : Fin l → Fin a → Series K X), (∀ j, u j ∈ M) → r < l →
      ∃ c ≠ (0 : Fin l → K), (fun i => ∑ j, u j i * C (c j)) ∈ T) :
    ∃ (l : ℕ) (U : Mat (Series K X) a l), l ≤ r ∧
      ∀ y ∈ M, ∃ f, y = U *ᵥ f := by
  obtain ⟨l, u, hl, -, hi, hmax⟩ := exists_maximal_family hr
  let U : Mat (Series K X) a l := Matrix.of fun i j => u j i
  refine ⟨l, U, hl, fun y hy => exists_eq_mulVec _ U (fun z hz => ?_) hy⟩
  have hn := hmax z hz
  unfold IndependentModulo at hn
  push Not at hn
  obtain ⟨c, hc, hc0⟩ := hn
  have h0 : c 0 ≠ 0 := by
    intro he
    have htail : Fin.tail c = 0 := by
      apply hi
      simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, he, C_zero, mul_zero,
        zero_add, Fin.tail] using hc
    apply hc0
    funext j
    exact Fin.cases he (fun i => congrFun htail i) j
  let d : Fin l → K := fun j => -(c j.succ * (c 0)⁻¹)
  have ht : z - U *ᵥ (fun j => C (d j)) ∈ T := by
    have he : z - U *ᵥ (fun j => C (d j)) =
        fun i => (∑ j, (Fin.cons z u : Fin (l + 1) → Fin a → Series K X) j i * C (c j)) *
          C (c 0)⁻¹ := by
      funext i
      ext w
      simp only [Pi.sub_apply, coeff_sub, coeff_add, Matrix.mulVec, dotProduct, U, Matrix.of_apply,
        coeff_sum,
        coeff_mul_C, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, d]
      rw [add_mul, mul_inv_cancel_right₀ h0, Finset.sum_mul]
      simp only [mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add, mul_assoc]
    rw [he]
    exact hmul hc _
  refine ⟨d, ?_, (htail ht).2⟩
  have he := (htail ht).1
  rwa [coeffVec_sub, coeffVec_mulVec_C, sub_eq_zero] at he

theorem finiteSubalphabetRank : FiniteSubalphabetRank K X := by
  intro a b A
  obtain ⟨J, r, hr⟩ := exists_maximal_restriction A
  refine ⟨J, le_antisymm (innerRank_map_le (restrictRingHom J) A) ?_⟩
  rw [hr J (Finset.Subset.refl _)]
  obtain ⟨l, U, hl, hgen⟩ := exists_generators_of_relations
    (M := projectedColumns A r) (T := rightQuotientSet A r) (r := r)
    (fun h => rightQuotientSet_mul h) (fun h => h) (fun u => exists_rightQuotient_relation hr u)
  choose f hf using fun t => hgen _ (mem_projectedColumns hr t)
  exact (innerRank_le_of_eq_mul U (Matrix.of fun j t => f t j)
    (Matrix.ext fun i t => congrFun (hf t) i)).trans hl

end Series

theorem principalSeries : Statements.PrincipalSeries.{u, v, w} :=
  principalSeries_of fun _ _ _ => Series.finiteSubalphabetRank

end B0176
