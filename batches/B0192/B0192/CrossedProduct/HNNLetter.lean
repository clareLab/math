module

public import B0192.CrossedProduct.AlphabetPartition
public import B0192.CrossedProduct.ExtensionClosure
public import B0192.GraphRing.HNN
public import B0192.Tree.HNNBasis

@[expose] public section

namespace B0192

universe u

variable {ι : Type u} (t : ι)

abbrev complementarySubgroup := letterSubgroup ({t}ᶜ : Set ι)

theorem isHNN_freeGroup :
    IsHNN (complementarySubgroup t).subtype (FreeGroup.of t) (fun _ _ => False) := by
  classical
  let A := complementarySubgroup t
  constructor
  · simp
  · intro S h1 hl ht hi g
    have hh (w : FreeGroup ι) : ∀ p, S p → S (p * w) := by
      induction w with
      | one => simp
      | of i =>
        by_cases he : i = t
        · subst i; exact ht
        exact fun p => hl p ⟨_, Subgroup.subset_closure ⟨i, he, rfl⟩⟩
      | inv_of i _ =>
        by_cases he : i = t
        · subst i; exact hi
        exact fun p => hl p ⟨_, A.inv_mem (Subgroup.subset_closure ⟨i, he, rfl⟩)⟩
      | mul x y hx hy =>
        intro p hp
        rw [← mul_assoc]
        exact hy _ (hx _ hp)
    simpa only [one_mul] using hh g 1 h1
  intro G _ p s _
  let f := FreeGroup.lift fun i =>
    if h : i = t then s else p ⟨_, Subgroup.subset_closure ⟨i, h, rfl⟩⟩
  refine ⟨f, letterSubgroup_ext _ f p ?_, by simp [f]⟩
  intro i hi
  unfold f
  rw [FreeGroup.lift_apply_of, dite_eq_right (show i ≠ t from hi)]

theorem isHereditarilyHughesFreeEmbeddable_complementarySubgroup :
    IsHereditarilyHughesFreeEmbeddable (complementarySubgroup t) :=
  isHereditarilyHughesFreeEmbeddable_of_injective (complementarySubgroup t).subtype
    Subtype.coe_injective (isHereditarilyHughesFreeEmbeddable_freeGroup ι)

theorem isLewin_conjugacy_quotient {a b : complementarySubgroup t} (ha : a ≠ 1) (hb : b ≠ 1) :
    IsLewin (FreeGroup ι ⧸ Subgroup.normalClosure
      {conjugacyRelator (complementarySubgroup t).subtype (FreeGroup.of t) a b}) := by
  let A := complementarySubgroup t
  let w := conjugacyRelator A.subtype (FreeGroup.of t) a b
  let q := QuotientGroup.mk' (Subgroup.normalClosure {w})
  have h := (isHNN_freeGroup t).quotient a b
  have hi := h.injective (isHereditarilyHughesFreeEmbeddable_freeGroup ι A).1 ha hb
  apply h.lewin_of_free hi A.subtype A.subtype_injective (Subgroup.zpowers (q a.val))
  rintro _ _ ⟨rfl, rfl⟩
  exact Subgroup.mem_zpowers _

end B0192
