module

public import B0194.Rank.Twisting

@[expose] public noncomputable section

namespace B0194

open scoped Classical
open Finset

variable {G : Type*} [Group G] (H : Subgroup G)

def rightCoset (x : G) : G ⧸ H := ↑x⁻¹

theorem rightCoset_mul (s : H) (x : G) : rightCoset H (s.val * x) = rightCoset H x := by
  apply QuotientGroup.eq.mpr
  rw [inv_inv, mul_assoc, mul_inv_cancel, mul_one]
  exact s.property

theorem IsAmenable.subgroup (h : IsAmenable G) : IsAmenable H := by
  intro S η hη
  let δ := η / ((S.card : ℝ) + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨P, hp, hs⟩ := h (S.image H.subtype) δ hδ
  let π := rightCoset H
  let T := P.image π
  let F (z) := P.filter (fun x => π x = z)
  let D (s : H) := symmDiff (P.image (s.val * ·)) P
  let E (s : H) (z) := symmDiff ((F z).image (s.val * ·)) (F z)
  have he (s : H) (z) : E s z = (D s).filter (fun x => π x = z) := by
    have hi : (F z).image (s.val * ·) = (P.image (s.val * ·)).filter (fun x => π x = z) := by
      ext y
      simp only [F, mem_filter, mem_image]
      constructor
      · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, (rightCoset_mul H s x).trans hx'⟩
      rintro ⟨⟨x, hx, rfl⟩, hx'⟩
      exact ⟨x, ⟨hx, (rightCoset_mul H s x).symm.trans hx'⟩, rfl⟩
    unfold E D
    rw [hi]
    ext x
    simp only [mem_symmDiff, mem_filter, F]
    tauto
  have hd (s : H) (h' : s ∈ S) : ∑ z ∈ T, ((E s z).card : ℝ) ≤ δ * P.card := by
    have hh : ∑ z ∈ T, (E s z).card ≤ (D s).card := by
      simp_rw [he]
      rw [sum_card_fiberwise_eq_card_filter]
      exact card_filter_le _ _
    rw [← Nat.cast_sum]
    exact (Nat.cast_le.mpr hh).trans (hs _ (mem_image_of_mem H.subtype h'))
  have ht : ∑ z ∈ T, ((F z).card : ℝ) = P.card := by
    rw [← Nat.cast_sum]
    exact congrArg Nat.cast (card_eq_sum_card_fiberwise
      (f := π) (t := T) (s := P) (fun _ hx => mem_image_of_mem π hx)).symm
  have hu : ∑ z ∈ T, ∑ s ∈ S, ((E s z).card : ℝ) < ∑ z ∈ T, η * (F z).card := by
    rw [sum_comm, ← Finset.mul_sum, ht]
    refine lt_of_le_of_lt (sum_le_sum hd) ?_
    rw [sum_const, nsmul_eq_mul, ← mul_assoc]
    refine mul_lt_mul_of_pos_right ?_ (by exact_mod_cast hp.card_pos)
    have h1 : δ * (S.card + (1 : ℝ)) = η := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨z, _, hz⟩ := exists_lt_of_sum_lt hu
  have hn : (F z).Nonempty := by
    by_contra hh
    rw [not_nonempty_iff_eq_empty.mp hh, card_empty, Nat.cast_zero, mul_zero] at hz
    exact (not_lt_of_ge (sum_nonneg fun _ _ => Nat.cast_nonneg _)) hz
  let a := z.out
  let Q := ((F z).image (· * a)).subtype (· ∈ H)
  have hq : Q.image H.subtype = (F z).image (· * a) := by
    ext x
    constructor
    · rintro hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      exact mem_subtype.mp hy
    intro hx
    have hxh : x ∈ H := by
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      have hh : (↑y⁻¹ : G ⧸ H) = ↑a :=
        (mem_filter.mp hy).2.trans (QuotientGroup.out_eq' z).symm
      simpa using QuotientGroup.eq.mp hh
    exact mem_image.mpr ⟨⟨x, hxh⟩, mem_subtype.mpr hx, rfl⟩
  have hne : (Q.image H.subtype).Nonempty := hq.symm ▸ hn.image (· * a)
  refine ⟨Q, Finset.image_nonempty.mp hne, ?_⟩
  intro s h'
  have hi : (Q.image (s * ·)).image H.subtype =
      ((F z).image (s.val * ·)).image (· * a) := by
    rw [show (Q.image (s * ·)).image H.subtype = (Q.image H.subtype).image (s.val * ·)
      from by rw [image_image, image_image]; rfl, hq, image_image, image_image]
    simp [Function.comp_def, mul_assoc]
  have hinj : Function.Injective (· * a) := fun _ _ h => mul_right_cancel h
  have heq : (symmDiff (Q.image (s * ·)) Q).card = (E s z).card := by
    calc
      _ = ((symmDiff (Q.image (s * ·)) Q).image H.subtype).card :=
        (card_image_of_injective _ H.subtype_injective).symm
      _ = (symmDiff ((Q.image (s * ·)).image H.subtype) (Q.image H.subtype)).card :=
        congrArg Finset.card (image_symmDiff _ _ H.subtype_injective)
      _ = ((E s z).image (· * a)).card := by
        rw [hi, hq]
        exact congrArg Finset.card (image_symmDiff _ _ hinj).symm
      _ = _ := card_image_of_injective _ hinj
  have heq' : Q.card = (F z).card := by
    rw [← card_image_of_injective Q H.subtype_injective, hq, card_image_of_injective _ hinj]
  rw [heq']
  have heq2 : ((symmDiff (Q.image (s * ·)) Q).card : ℝ) ≤ η * (F z).card := by
    rw [heq]
    exact (single_le_sum (f := fun t => ((E t z).card : ℝ)) (fun _ _ => by positivity) h').trans
      hz.le
  convert heq2 using 1
  congr!

end B0194
