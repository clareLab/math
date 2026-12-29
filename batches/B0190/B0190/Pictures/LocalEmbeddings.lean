module

public import B0190.Statements.Criteria
public import B0190.Pictures.FiniteTests
public import B0190.Pictures.FiniteQuotients

@[expose] public section

namespace B0190

noncomputable section

open Statements B0062

variable {H K : Type*} [Group H] [Group K]

def IsPartialHom (F : Finset H) (f : H → K) : Prop :=
  f 1 = 1 ∧ ∀ x ∈ F, ∀ y ∈ F, f (x * y) = f x * f y

theorem locallyEmbeddable_of_injective (f : H →* K) (hf : Function.Injective f)
    (h : IsLocallyEmbeddableInFiniteGroups K) : IsLocallyEmbeddableInFiniteGroups H := by
  classical
  intro F
  obtain ⟨Q, hQ, hfin, g, hg, hm, hi⟩ := h (F.image f)
  have he (x) (hx : x ∈ F) := Finset.mem_image_of_mem f hx
  refine ⟨Q, hQ, hfin, g ∘ f, by simp [hg], ?_,
    fun _ hx _ hy heq => hf (hi (he _ hx) (he _ hy) heq)⟩
  intro x hx y hy
  simp only [Function.comp_apply, map_mul, hm _ (he _ hx) _ (he _ hy)]

theorem sofic_of_locallyEmbeddable (h : IsLocallyEmbeddableInFiniteGroups H) :
    B0062.Statements.IsSofic H := by
  classical
  apply isSofic_of_separating
  intro F g hg hne
  obtain ⟨Q, hQ, hfin, f, h1, hm, hi⟩ := h (insert 1 F)
  let : Fintype Q := Fintype.ofFinite _
  let e := Fintype.equivFin Q
  let σ : H → Equiv.Perm (Fin (Fintype.card Q)) := fun x => e.permCongr (Equiv.mulLeft (f x))
  refine ⟨1, one_pos, fun ε hε => ⟨_, σ, ⟨Fintype.card_pos, ?_, ?_⟩, ?_⟩⟩
  · apply Equiv.ext
    intro i
    change e (f 1 * e.symm i) = i
    rw [h1, one_mul, Equiv.apply_symm_apply]
  · intro x hx y hy
    have he : σ (x * y) = σ x * σ y := by
      unfold σ
      rw [← Equiv.permCongr_mul, hm x (Finset.mem_insert_of_mem hx) y
        (Finset.mem_insert_of_mem hy)]
      congr 1
      exact Equiv.ext fun z => mul_assoc (f x) (f y) z
    rw [he, hammingDist_self, Nat.cast_zero]
    positivity
  · have hn : f g ≠ 1 := fun he => hne (hi (Finset.mem_insert_of_mem hg)
      (Finset.mem_insert_self _ _) (he.trans h1.symm))
    unfold σ
    rw [fixCount_permCongr, fixCount_mulLeft_eq_zero hn]
    simp

theorem locallyEmbeddable_of_separating
    (h : ∀ F : Finset H, ∀ x : H, x ≠ 1 →
      ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (f : H → Q), IsPartialHom F f ∧ f x ≠ 1) :
    IsLocallyEmbeddableInFiniteGroups H := by
  classical
  intro F
  let E := F ∪ F.image Inv.inv
  have aux (T : Finset H) : ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (f : H → Q),
      IsPartialHom E f ∧ ∀ x ∈ T, x ≠ 1 → f x ≠ 1 := by
    induction T using Finset.induction_on with
    | empty => exact ⟨Unit, inferInstance, inferInstance, fun _ => 1,
        ⟨rfl, by simp⟩, by simp⟩
    | @insert x T hx ih =>
      obtain ⟨Q, hQ, hfin, f, hf, hs⟩ := ih
      by_cases he : x = 1
      · exact ⟨Q, hQ, hfin, f, hf, by simpa [he] using hs⟩
      obtain ⟨R, hR, hfin', g, hg, ht⟩ := h E x he
      refine ⟨Q × R, inferInstance, inferInstance, fun y => (f y, g y),
        ⟨Prod.ext hf.1 hg.1, fun a ha b hb =>
          Prod.ext (hf.2 a ha b hb) (hg.2 a ha b hb)⟩, ?_⟩
      intro y hy hn heq
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact ht (congrArg Prod.snd heq)
      · exact hs y hy hn (congrArg Prod.fst heq)
  obtain ⟨Q, hQ, hfin, f, hf, hs⟩ := aux ((F ×ˢ F).image fun p => p.1 * p.2⁻¹)
  have hF (x) (hx : x ∈ F) : x ∈ E := Finset.mem_union_left _ hx
  have hm := fun x hx y hy => hf.2 x (hF x hx) y (hF y hy)
  refine ⟨Q, hQ, hfin, f, hf.1, hm, ?_⟩
  intro x hx y hy he
  have hi : y⁻¹ ∈ E := Finset.mem_union_right _ (Finset.mem_image_of_mem Inv.inv hy)
  by_contra hne
  apply hs (x * y⁻¹) (Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩)
    (mt mul_inv_eq_one.mp hne)
  rw [hf.2 x (hF x hx) _ hi, he, ← hf.2 y (hF y hy) _ hi, mul_inv_cancel, hf.1]

end

end B0190
