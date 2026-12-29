module

public import B0190.Pictures.FiniteLabels
public import B0190.Pictures.LabelGroups
public import B0190.Groups.PermutationRank

@[expose] public section

namespace B0190

noncomputable section

open Statements
open scoped Classical

variable {H K : Type*} [Group H] [Group K]

def discreteLength (φ : H →* K) (x : H) : ℝ := if φ x = 1 then 0 else 1

theorem isInvariantLength_discrete (φ : H →* K) : IsInvariantLength (discreteLength φ) where
  one := by simp [discreteLength]
  inv x := by simp [discreteLength]
  mul x y := by
    by_cases h : φ x = 1
    · simp [discreteLength, h]
    by_cases k : φ y = 1
    · simp [discreteLength, k]
    simp only [discreteLength, h, k, ↓reduceIte]
    split <;> norm_num
  conj x y := by
    have he : φ (x * y * x⁻¹) = 1 ↔ φ y = 1 := by
      rw [map_mul, map_mul, map_inv, mul_inv_eq_one]
      exact ⟨fun h => mul_left_cancel (h.trans (mul_one _).symm), fun h => by rw [h, mul_one]⟩
    simp only [discreteLength, he]

theorem discreteLength_nonpos {φ : H →* K} {x : H} :
    discreteLength φ x ≤ 0 ↔ φ x = 1 := by
  by_cases h : φ x = 1 <;> simp [discreteLength, h]

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {g : Geometry} {a : List α}

theorem locallyEmbeddable_pictureProduct (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ [])
    (hl : ∀ r, (P.lhs r).length = (P.rhs r).length)
    (hs : ∀ c x, ReachableWord P g a c → x ∈ c → IsLocallyEmbeddableInFiniteGroups (G x)) :
    IsLocallyEmbeddableInFiniteGroups (pictureProduct P G g a) := by
  obtain ⟨s, h1, he, hd⟩ := exists_picture_section P G g a hn
  apply locallyEmbeddable_of_separating
  intro F x hx
  obtain ⟨L, hL, hsl⟩ := hd x hx
  obtain ⟨E, hE, C, _, hr⟩ := finite_relators _ s he F
  obtain ⟨T, ht⟩ := Diagram.exists_label_test E hE
  obtain ⟨Q, hQ, hfin, f, hf, hi⟩ := Diagram.exists_finite_labels hL hs T
  obtain ⟨V, hV, hI, M, hM⟩ := Diagram.exists_finite_action_relabel hn hL hl f hi
  let φ : FreeGroup (Diagram P G a a) →* Equiv.Perm (Fin a.length → V) :=
    (FreeGroup.lift M.generatorAction).comp (FreeGroup.map (Diagram.relabel f))
  have hz : ∀ r ∈ E, discreteLength φ r ≤ 0 :=
    fun r h => discreteLength_nonpos.mpr (M.lift_eq_one _ (ht Q f hf r h))
  refine ⟨_, inferInstance, inferInstance, φ ∘ s, ⟨by simp [h1], ?_⟩, ?_⟩
  · intro y hy z hz'
    have hh := hr _ (isInvariantLength_discrete φ) 0 le_rfl hz y hy z hz'
    rw [mul_zero, discreteLength_nonpos, map_mul, map_mul, map_inv, mul_inv_eq_one] at hh
    exact hh.symm
  · rw [Function.comp_apply, hsl]
    simp [φ]
    rw [M.diagramAction_of] at hM
    exact hM

theorem localEmbeddingsOfPictureProducts : LocalEmbeddingsOfPictureProducts := by
  intro α P G _ g a hn hl
  refine ⟨⟨?_, locallyEmbeddable_pictureProduct hn hl⟩, ?_⟩
  · intro h c x hc hx
    obtain ⟨f, hf⟩ := (pictureBaseChange.{_, _, 0} α P G g a c hn hc).2.1
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
    exact locallyEmbeddable_of_injective (f.comp (labelAt G c i))
      (hf.comp (labelAt_injective G c i)) h
  · intro h
    have hs := sofic_of_locallyEmbeddable h
    exact ⟨hs, fun k _ => isLinearSofic_of_isSofic k hs⟩

end

end B0190
