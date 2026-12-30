module

public import B0194.Rank.AbelianFolner
public import B0194.Groups.SemidirectExtension

@[expose] public noncomputable section

namespace B0194

open SemidirectProduct
open scoped Classical

variable {N G : Type*} [CommGroup N] [Group G]

theorem card_symmDiff_le_of_subset {α : Type*} {P Q U : Finset α}
    (hp : P ⊆ U) (hq : Q ⊆ U) (he : P.card = Q.card) :
    ((symmDiff Q P).card : ℝ) ≤ 2 * ((U.card : ℝ) - P.card) := by
  have hs : symmDiff Q P ⊆ U \ P ∪ U \ Q := by
    intro x h
    rcases Finset.mem_symmDiff.mp h with ⟨hx, hx'⟩ | ⟨hx, hx'⟩
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hq hx, hx'⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hp hx, hx'⟩)
  have hl := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  have ha := Finset.card_sdiff_add_card_eq_card hp
  have hb := Finset.card_sdiff_add_card_eq_card hq
  have hh : (symmDiff Q P).card + 2 * P.card ≤ 2 * U.card := by omega
  have ht : ((symmDiff Q P).card : ℝ) + 2 * P.card ≤ 2 * U.card := by exact_mod_cast hh
  linarith

theorem card_union_translate_le {P : Finset G} {s : G} {δ : ℝ}
    (h : ((symmDiff (P.image (s * ·)) P).card : ℝ) ≤ δ * P.card) :
    ((P.image (s * ·) ∪ P).card : ℝ) ≤ (1 + δ) * P.card := by
  have hs : P.image (s * ·) \ P ⊆ symmDiff (P.image (s * ·)) P :=
    fun _ hx => Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hx))
  have hl : ((P.image (s * ·) \ P).card : ℝ) ≤ δ * P.card :=
    (Nat.cast_le.mpr (Finset.card_le_card hs)).trans h
  rw [← Finset.card_sdiff_add_card, Nat.cast_add]
  linarith

def semidirectPair (φ : G →* MulAut N) (x : G × N) : N ⋊[φ] G :=
  ⟨φ x.1 x.2, x.1⟩

theorem semidirectPair_injective (φ : G →* MulAut N) : Function.Injective (semidirectPair φ) := by
  rintro ⟨a, x⟩ ⟨b, y⟩ h
  have he : a = b := congrArg SemidirectProduct.right h
  subst b
  exact Prod.ext rfl ((φ a).injective (congrArg SemidirectProduct.left h))

theorem mul_semidirectPair (φ : G →* MulAut N) (s : N ⋊[φ] G) (a : G) (b : N) :
    s * semidirectPair φ (a, b) =
      semidirectPair φ (s.right * a, (φ (s.right * a)).symm s.left * b) := by
  refine SemidirectProduct.ext ?_ rfl
  change s.left * φ s.right (φ a b) = φ (s.right * a) ((φ (s.right * a)).symm s.left * b)
  rw [map_mul, MulEquiv.apply_symm_apply, map_mul]
  rfl

theorem IsAmenable.semidirect (ha : IsAmenable G) (φ : G →* MulAut N) :
    IsAmenable (N ⋊[φ] G) := by
  intro S η hη
  let : DecidableEq (N ⋊[φ] G) := fun a b => Classical.propDecidable (a = b)
  let δ := min (η / 6) 1
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨P, hp, hs⟩ := ha (S.image SemidirectProduct.right) δ hδ
  let f (z : (N ⋊[φ] G) × G) := (φ (z.1.right * z.2)).symm z.1.left
  obtain ⟨B, U, hb, hbu, hu, hm⟩ := abelian_folner ((S ×ˢ P).image f) hδ
  let F := (P ×ˢ B).image (semidirectPair φ)
  refine ⟨F, (hp.product hb).image _, fun s h => ?_⟩
  let Q := P.image (s.right * ·) ∪ P
  let V := (Q ×ˢ U).image (semidirectPair φ)
  have hf : F ⊆ V := by
    rintro x hx
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ha', hb'⟩ := Finset.mem_product.mp hab
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr
      ⟨Finset.mem_union_right _ ha', hbu hb'⟩, rfl⟩
  have hg : F.image (s * ·) ⊆ V := by
    intro x hx
    obtain ⟨_, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨ha', hb'⟩ := Finset.mem_product.mp hab
    refine Finset.mem_image.mpr ⟨(s.right * a, f (s, a) * b), Finset.mem_product.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha'), ?_⟩,
      (mul_semidirectPair φ s a b).symm⟩
    exact hm _ (Finset.mem_image_of_mem f (Finset.mem_product.mpr ⟨h, ha'⟩)) b hb'
  have he := card_symmDiff_le_of_subset hf hg
    (Finset.card_image_of_injective F (mul_right_injective s)).symm
  refine he.trans ?_
  have hq : (Q.card : ℝ) ≤ (1 + δ) * P.card :=
    card_union_translate_le (hs _ (Finset.mem_image_of_mem _ h))
  have hle : 2 * ((1 + δ) * (1 + δ) - 1) ≤ η := by
    have h1 : δ ≤ 1 := min_le_right _ _
    have h2 : δ ≤ η / 6 := min_le_left _ _
    nlinarith
  have hv := mul_le_mul hq hu (Nat.cast_nonneg _) (by positivity)
  unfold V F
  rw [Finset.card_image_of_injective _ (semidirectPair_injective _),
    Finset.card_image_of_injective _ (semidirectPair_injective _),
    Finset.card_product, Finset.card_product, Nat.cast_mul, Nat.cast_mul]
  linarith [mul_le_mul_of_nonneg_right hle (show 0 ≤ (P.card : ℝ) * B.card by positivity)]

end B0194
