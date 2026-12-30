module

public import B0192.Tree.AlternatingEdges

@[expose] public section

namespace B0192

universe u

variable {A B P : Type u} [Group A] [Group B] [Group P] (l : A →* P) (r : B →* P)

def alternatingPrefixes (g : P) (L : List (A × B)) : List P :=
  (alternatingEdges l r g L).map Prod.fst

theorem alternatingPrefixes_cons (g : P) (x : A × B) (L : List (A × B)) :
    alternatingPrefixes l r g (x :: L) = (g * l x.1) :: (g * l x.1 * r x.2) ::
      alternatingPrefixes l r (g * l x.1 * r x.2) L := rfl

theorem alternatingPrefixes_append (g : P) (L M : List (A × B)) :
    alternatingPrefixes l r g (L ++ M) = alternatingPrefixes l r g L ++
      alternatingPrefixes l r (g * alternatingProduct l r L) M := by
  induction L generalizing g with
  | nil => rw [alternatingProduct_nil, mul_one]; rfl
  | cons x L ih =>
    rw [List.cons_append, alternatingPrefixes_cons, alternatingPrefixes_cons,
      ih, alternatingProduct_cons]
    simp only [List.cons_append, mul_assoc]

theorem alternatingPrefixes_translate (g k : P) (L : List (A × B)) :
    alternatingPrefixes l r (g * k) L = (alternatingPrefixes l r k L).map (g * ·) := by
  unfold alternatingPrefixes
  rw [alternatingEdges_translate, List.map_map, List.map_map]
  rfl

theorem alternatingPrefixes_chain {V : Type*} (e : P → V) (he : Function.Injective e)
    (g : P) (L : List (A × B)) (h : ∀ x ∈ L, l x.1 ≠ 1 ∧ r x.2 ≠ 1) :
    List.IsChain (· ≠ ·) (e g :: (alternatingPrefixes l r g L).map e) := by
  induction L generalizing g with
  | nil => exact List.isChain_singleton _
  | cons x L ih =>
    have hx := h x List.mem_cons_self
    rw [alternatingPrefixes_cons, List.map_cons, List.map_cons, List.isChain_cons_cons,
      List.isChain_cons_cons]
    exact ⟨fun h' => hx.1 (mul_eq_left.mp (he h').symm),
      fun h' => hx.2 (mul_eq_left.mp (he h').symm),
      ih _ fun z hz => h z (List.mem_cons_of_mem _ hz)⟩

end B0192
