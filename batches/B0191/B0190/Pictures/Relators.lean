module

public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Union

@[expose] public section

namespace B0190

noncomputable section

variable {H : Type*} [Group H]

structure IsInvariantLength (L : H → ℝ) : Prop where
  one : L 1 = 0
  inv : ∀ x, L x⁻¹ = L x
  mul : ∀ x y, L (x * y) ≤ L x + L y
  conj : ∀ x y, L (x * y * x⁻¹) = L y

def consequences (R : Set H) : Subgroup H where
  carrier := {x | ∃ E : Finset H, (E : Set H) ⊆ R ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ L : H → ℝ, IsInvariantLength L → ∀ δ : ℝ, 0 ≤ δ → (∀ r ∈ E, L r ≤ δ) → L x ≤ C * δ}
  one_mem' := by
    refine ⟨∅, by simp, 0, le_rfl, ?_⟩
    intro L hL δ _ _
    rw [hL.one, zero_mul]
  inv_mem' := by
    rintro x ⟨E, hE, C, hC, h⟩
    refine ⟨E, hE, C, hC, fun L hL δ hδ hh => ?_⟩
    rw [hL.inv]
    exact h L hL δ hδ hh
  mul_mem' := by
    classical
    rintro x y ⟨E, hE, C, hC, h⟩ ⟨F, hF, D, hD, k⟩
    refine ⟨E ∪ F, ?_, C + D, add_nonneg hC hD, fun L hL δ hδ hh => ?_⟩
    · exact fun _ hr => (Finset.mem_union.mp hr).elim (@hE _) (@hF _)
    rw [add_mul]
    exact (hL.mul x y).trans (add_le_add
      (h L hL δ hδ (fun r hr => hh r (Finset.mem_union_left _ hr)))
      (k L hL δ hδ (fun r hr => hh r (Finset.mem_union_right _ hr))))

theorem consequences_normal (R : Set H) : (consequences R).Normal := by
  constructor
  rintro x ⟨E, hE, C, hC, h⟩ y
  refine ⟨E, hE, C, hC, fun L hL δ hδ hh => ?_⟩
  rw [hL.conj]
  exact h L hL δ hδ hh

theorem normalClosure_le_consequences (R : Set H) :
    Subgroup.normalClosure R ≤ consequences R := by
  let : (consequences R).Normal := consequences_normal R
  apply Subgroup.normalClosure_le_normal
  intro r hr
  refine ⟨{r}, ?_, 1, zero_le_one, ?_⟩
  · simpa
  · intro L _ δ _ h
    rw [one_mul]
    exact h r (Finset.mem_singleton_self _)

theorem finite_consequences {R : Set H} (F : Finset H)
    (hF : ∀ x ∈ F, x ∈ Subgroup.normalClosure R) :
    ∃ E : Finset H, (E : Set H) ⊆ R ∧ ∃ C : ℝ, 1 ≤ C ∧
      ∀ L : H → ℝ, IsInvariantLength L → ∀ δ : ℝ, 0 ≤ δ → (∀ r ∈ E, L r ≤ δ) →
        ∀ x ∈ F, L x ≤ C * δ := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨∅, by simp, 1, le_rfl, by simp⟩
  | insert x F hx ih =>
    obtain ⟨E, he, C, _, hc⟩ := normalClosure_le_consequences R
      (hF x (Finset.mem_insert_self _ _))
    obtain ⟨E', he', C', hC', hc'⟩ := ih (fun y hy => hF y (Finset.mem_insert_of_mem hy))
    refine ⟨E ∪ E', ?_, max C C', hC'.trans (le_max_right _ _), ?_⟩
    · exact fun _ hr => (Finset.mem_union.mp hr).elim (@he _) (@he' _)
    intro L hL δ hδ hr y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact (hc L hL δ hδ (fun r h => hr r (Finset.mem_union_left _ h))).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ)
    · exact (hc' L hL δ hδ (fun r h => hr r (Finset.mem_union_right _ h)) y hy).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ)

variable {X : Type*} {R : Set (FreeGroup X)}

theorem finite_relators (S : Subgroup (PresentedGroup R)) (s : S → FreeGroup X)
    (hs : ∀ x, PresentedGroup.mk R (s x) = x.val) (F : Finset S) :
    ∃ E : Finset (FreeGroup X), (E : Set (FreeGroup X)) ⊆ R ∧ ∃ C : ℝ, 1 ≤ C ∧
      ∀ L : FreeGroup X → ℝ, IsInvariantLength L → ∀ δ : ℝ, 0 ≤ δ → (∀ r ∈ E, L r ≤ δ) →
        ∀ x ∈ F, ∀ y ∈ F, L (s x * s y * (s (x * y))⁻¹) ≤ C * δ := by
  classical
  let t (p : S × S) := s p.1 * s p.2 * (s (p.1 * p.2))⁻¹
  have ht (w) (hw : w ∈ (F ×ˢ F).image t) : w ∈ Subgroup.normalClosure R := by
    obtain ⟨⟨x, y⟩, _, rfl⟩ := Finset.mem_image.mp hw
    have hh : PresentedGroup.mk R (t (x, y)) = 1 := by simp [t, hs]
    exact QuotientGroup.eq_one_iff _ |>.mp hh
  obtain ⟨E, he, C, hC, hc⟩ := finite_consequences _ ht
  exact ⟨E, he, C, hC, fun L hL δ hδ hr x hx y hy => hc L hL δ hδ hr _
    (Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩)⟩

end

end B0190
