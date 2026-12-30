module

public import B0192.CrossedProduct.AlternatingReduction

@[expose] public section

namespace B0192

universe u

variable {ι : Type u} (t : ι) (L : List (letterPairs t))

def firstSyllable (i : ℕ) : FreeGroup ι :=
  if h : i < L.length then L[i].1.val else 1

def secondSyllable (i : ℕ) : FreeGroup ι :=
  if h : i < L.length then L[i].2.val else 1

def letterPrefix : ℕ × Bool → FreeGroup ι :=
  syllablePrefix (firstSyllable t L) fun i => letterProduct t (L.take i)

theorem letterProduct_take_succ {i : ℕ} (hi : i < L.length) :
    letterProduct t (L.take (i + 1)) =
      letterProduct t (L.take i) * firstSyllable t L i * secondSyllable t L i := by
  rw [List.take_succ_eq_append_getElem hi, firstSyllable, secondSyllable,
    dite_eq_left hi, dite_eq_left hi, letterProduct, alternatingProduct_append,
    alternatingProduct_cons, alternatingProduct_nil, mul_one, mul_assoc]
  rfl

theorem letterProduct_ne_one (hn : 0 < L.length)
    (hm : ∀ M, IsConj (letterProduct t L) (letterProduct t M) → L.length ≤ M.length) :
    letterProduct t L ≠ 1 := by
  intro he
  exact hn.not_ge (hm [] (by rw [he]; exact IsConj.refl _))

theorem isCoherent_letterProduct_power (k : Type u) [Field k] (hn : 0 < L.length)
    (hw : letterProduct t L ≠ 1)
    (hs : ∃ (s : (FreeGroup ι ⧸ Subgroup.normalClosure {letterProduct t L}) → FreeGroup ι)
      (e : FreeGroup (FreeGroup ι ⧸ Subgroup.normalClosure {letterProduct t L}) ≃*
        Subgroup.normalClosure {letterProduct t L}),
      (∀ g, QuotientGroup.mk' (Subgroup.normalClosure {letterProduct t L}) (s g) = g) ∧
        ∀ g, (e (FreeGroup.of g)).val = s g * letterProduct t L * (s g)⁻¹)
    (hg : IsHereditarilyHughesFreeEmbeddable
      (FreeGroup ι ⧸ Subgroup.normalClosure {letterProduct t L}))
    (hi : Set.InjOn (QuotientGroup.mk' (Subgroup.normalClosure {letterProduct t L}) ∘
      letterPrefix t L) ↑(Finset.range L.length ×ˢ (Finset.univ : Finset Bool)))
    (n : ℕ) (hp : 0 < n) :
    IsCoherent (MonoidAlgebra k
      (FreeGroup ι ⧸ Subgroup.normalClosure {letterProduct t L ^ n})) := by
  obtain ⟨s, e, hq, he⟩ := hs
  refine isCoherent_of_alternating_power k {t} (firstSyllable t L) (secondSyllable t L)
    (fun i => letterProduct t (L.take i)) L.length hn rfl ?_ ?_
    (fun _ h => letterProduct_take_succ t L h) _ ?_ hw e
    (fun g => isConj_iff.mpr ⟨s g, (he g).symm⟩)
    (conjugate_basis_orbit s e hq he) hg hi n hp
  · intro i h
    rw [firstSyllable, dite_eq_left h]
    exact L[i].1.2
  · intro i h
    rw [secondSyllable, dite_eq_left h]
    exact L[i].2.2
  rw [List.take_length]

end B0192
