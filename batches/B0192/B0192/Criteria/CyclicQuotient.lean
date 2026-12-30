module

public import B0192.Criteria.Transfer

public section

namespace B0192

universe u

theorem isHereditarilyHughesFreeEmbeddable_of_cyclic_quotient
    (n : ℕ) {G Q : Type u} [Group G] [Group Q] [Fintype Q] [IsCyclic Q]
    (ht : IsTorsionFreeGroup G) (p : G →* Q) (hp : Function.Surjective p)
    (hc : ∀ a b : p.ker, a * b = b * a) (hn : Fintype.card Q ≤ n) :
    IsHereditarilyHughesFreeEmbeddable G := by
  classical
  induction n using Nat.strong_induction_on generalizing G Q with
  | ind n ih =>
    cases subsingleton_or_nontrivial Q with
    | inl h =>
      apply isHereditarilyHughesFreeEmbeddable_of_commutative ht
      intro a b
      let i (x : G) : p.ker := ⟨x, Subsingleton.elim (p x) 1⟩
      exact congrArg (fun x : p.ker => x.val) (hc (i a) (i b))
    | inr h =>
      obtain ⟨t, he⟩ := exists_transfer_of_abelian_kernel p hp hc
      have hs := not_surjective_on_transfer_kernel ht p hc t he
      refine isHereditarilyHughesFreeEmbeddable_of_ker t ?_
        (isHereditarilyHughesFreeEmbeddable_of_commutative
          (isTorsionFreeGroup_subgroup ht p.ker) hc)
      let f := p.comp t.ker.subtype
      have hl : Fintype.card f.range < Fintype.card Q :=
        Fintype.card_lt_of_injective_not_surjective f.range.subtype
          f.range.subtype_injective (by
            intro h'
            apply hs
            intro q
            obtain ⟨x, rfl⟩ := h' q
            exact x.2)
      refine ih _ (hl.trans_le hn) (isTorsionFreeGroup_subgroup ht t.ker)
        f.rangeRestrict f.rangeRestrict_surjective ?_ le_rfl
      intro a b
      let i (x : f.rangeRestrict.ker) : p.ker :=
        ⟨x.val.val, congrArg (fun y : f.range => y.val)
          (show f.rangeRestrict x.val = 1 from x.2)⟩
      exact Subtype.ext (Subtype.ext
        (congrArg (fun x : p.ker => x.val) (hc (i a) (i b))))

theorem isHereditarilyHughesFreeEmbeddable_of_cyclic_image
    {G Q : Type u} [Group G] [Group Q] [IsCyclic Q]
    (ht : IsTorsionFreeGroup G) (p : G →* Q) (hp : Function.Surjective p)
    (hc : ∀ a b : p.ker, a * b = b * a) :
    IsHereditarilyHughesFreeEmbeddable G := by
  cases finite_or_infinite Q with
  | inl h =>
    let _ := Fintype.ofFinite Q
    exact isHereditarilyHughesFreeEmbeddable_of_cyclic_quotient _ ht p hp hc le_rfl
  | inr h =>
    let e : Q ≃* Multiplicative ℤ := intCyclicMulEquiv.symm
    let χ := e.toMonoidHom.comp p
    have he : χ.ker = p.ker := by
      ext x
      change e (p x) = 1 ↔ p x = 1
      rw [← map_one e, e.injective.eq_iff]
    apply isHereditarilyHughesFreeEmbeddable_of_character χ
    rw [he]
    exact isHereditarilyHughesFreeEmbeddable_of_commutative
      (isTorsionFreeGroup_subgroup ht p.ker) hc


end B0192
