module

public import B0194.Groups.AbelianQuotient
public import B0194.Rank.AbelianFolner

@[expose] public noncomputable section

namespace B0194

open Filter
open scoped Classical

variable {H I L : Type*} [Group H] [CommGroup L]
  {B : I → Type*} [∀ i, CommGroup (B i)]

def HasLocalHeight {A : Type*} [Group A] (p : H →* A) (χ : H →* Multiplicative ℤ)
    (F : Finset H) (δ : ℝ) : Prop :=
  ∃ (S U : Finset A) (b : A → Multiplicative ℤ), S.Nonempty ∧ S ⊆ U ∧
    (U.card : ℝ) ≤ (1 + δ) * S.card ∧
    ∀ g ∈ F, ∀ x ∈ S, p g * x ∈ U ∧ b (p g * x) = χ g * b x

theorem eventually_hasLocalHeight (p : ∀ i, H →* B i) (l : Filter I)
    (q : H →* L) (hq : Function.Surjective q)
    (he : ∀ T : Finset H, ∀ᶠ i in l, ∀ x ∈ T, ∀ y ∈ T, p i x = p i y ↔ q x = q y)
    (χ : L →* Multiplicative ℤ) (F : Finset H) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ i in l, HasLocalHeight (p i) (χ.comp q) F δ := by
  obtain ⟨S, U, hn, hsu, hu, hm⟩ := abelian_folner (F.image q) hd
  choose r hr using hq
  let T := U.image r ∪ (F ×ˢ S).image (fun z => z.1 * r z.2)
  have ht (x : L) (hx : x ∈ U) : r x ∈ T :=
    Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ hx))
  filter_upwards [he T] with i hi
  let f := fun x => p i (r x)
  have hf : Set.InjOn f U := by
    intro x hx y hy h
    simpa only [hr] using (hi _ (ht x hx) _ (ht y hy)).mp h
  let b := fun y => if hy : ∃ x ∈ U, f x = y then χ hy.choose else 1
  have hb (x : L) (hx : x ∈ U) : b (f x) = χ x := by
    have hh : ∃ y ∈ U, f y = f x := ⟨x, hx, rfl⟩
    unfold b
    rw [dite_eq_left hh]
    exact congrArg χ (hf hh.choose_spec.1 hx hh.choose_spec.2)
  refine ⟨S.image f, U.image f, b, hn.image _, Finset.image_mono f hsu, ?_, ?_⟩
  · rwa [Finset.card_image_of_injOn hf,
      Finset.card_image_of_injOn (hf.mono (show (S : Set L) ⊆ U from hsu))]
  intro g hg y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  have hx' := hm _ (Finset.mem_image_of_mem q hg) x hx
  have hg' : g * r x ∈ T := Finset.mem_union.mpr (Or.inr
    (Finset.mem_image.mpr ⟨(g, x), Finset.mem_product.mpr ⟨hg, hx⟩, rfl⟩))
  have he' : p i g * f x = f (q g * x) := by
    unfold f
    rw [← map_mul]
    exact (hi _ hg' _ (ht _ hx')).mpr (by rw [map_mul, hr, hr])
  rw [he', hb _ hx', hb _ (hsu hx), map_mul]
  exact ⟨Finset.mem_image_of_mem _ hx', rfl⟩

universe u

theorem exists_local_height {H I : Type u} [Group H] [Group.FG H]
    {B : I → Type u} [∀ i, CommGroup (B i)] [∀ i, Finite (B i)]
    (p : ∀ i, H →* B i) (hp : ∀ i, Function.Surjective (p i)) (ω : Ultrafilter I)
    (ht : Tendsto (fun i => Nat.card (B i)) ω atTop) :
    ∃ χ : H →* Multiplicative ℤ, Function.Surjective χ ∧
      ∀ (F : Finset H) (δ : ℝ), 0 < δ → ∀ᶠ i in (ω : Filter I), HasLocalHeight (p i) χ F δ := by
  obtain ⟨L, _, _, _, q, χ, hq, hc, he⟩ := abelianQuotientLimit H I B p hp ω ht
  exact ⟨χ.comp q, hc.comp hq, fun F _ hd => eventually_hasLocalHeight p ω q hq he χ F hd⟩

end B0194
