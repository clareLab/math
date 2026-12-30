module

public import B0192.Tree.AlternatingEdges
public import Mathlib.Data.List.Nodup

public section

namespace B0192

universe u

variable {A B P G : Type u} [Group A] [Group B] [Group P] [Group G]
  (l : A →* P) (r : B →* P) (q : P →* G)

theorem alternatingEdges_get (L : List (A × B)) (g : G) (i : ℕ) (hi : i < L.length)
    (b : Bool) :
    ((alternatingEdges (q.comp l) (q.comp r) g L).map Prod.fst)[2 * i + b.toNat]? =
      some (g * q (if b then alternatingProduct l r (L.take (i + 1))
        else alternatingProduct l r (L.take i) * l L[i].1)) := by
  induction L generalizing i g with
  | nil => simp at hi
  | cons x L ih =>
    cases i with
    | zero =>
      cases b <;> simp [alternatingEdges, alternatingProduct, mul_assoc]
    | succ i =>
      have he : 2 * (i + 1) + b.toNat = (2 * i + b.toNat) + 1 + 1 := by omega
      rw [he, alternatingEdges, List.map_cons, List.map_cons, List.getElem?_cons_succ,
        List.getElem?_cons_succ, ih _ i (by simpa using hi)]
      cases b <;> simp [alternatingProduct, mul_assoc]

theorem injOn_of_alternatingEdges (L : List (A × B)) (f : ℕ × Bool → G)
    (hn : ((alternatingEdges (q.comp l) (q.comp r) 1 L).map Prod.fst).Nodup)
    (hf : ∀ i, ∀ hi : i < L.length, ∀ b : Bool, f (i, b) =
      q (if b then alternatingProduct l r (L.take (i + 1))
        else alternatingProduct l r (L.take i) * l L[i].1)) :
    Set.InjOn f ↑(Finset.range L.length ×ˢ (Finset.univ : Finset Bool)) := by
  let T := (alternatingEdges (q.comp l) (q.comp r) 1 L).map Prod.fst
  have he (i : ℕ) (hi : i < L.length) (b : Bool) :
      ∃ h : 2 * i + b.toNat < T.length, T[2 * i + b.toNat] = f (i, b) := by
    apply List.getElem?_eq_some_iff.mp
    rw [hf i hi]
    simpa only [one_mul] using alternatingEdges_get l r q L 1 i hi b
  rintro ⟨i, b⟩ hi ⟨j, c⟩ hj h
  obtain ⟨hi', he₁⟩ := he i (Finset.mem_range.mp (Finset.mem_product.mp hi).1) b
  obtain ⟨hj', he₂⟩ := he j (Finset.mem_range.mp (Finset.mem_product.mp hj).1) c
  have hh : 2 * i + b.toNat = 2 * j + c.toNat :=
    (hn.getElem_inj_iff (hi := hi') (hj := hj')).mp (he₁.trans (h.trans he₂.symm))
  cases b <;> cases c <;> simp at hh ⊢ <;> omega

end B0192
