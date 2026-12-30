module

public import B0192.Tree.AlternatingWord
public import B0192.Tree.PrefixValues

@[expose] public section

namespace B0192

universe u

variable {A B G : Type u} [Group A] [Group B] [Group G] (l : A →* G) (r : B →* G)

def alternatingEdges (g : G) : List (A × B) → List (G × Bool)
  | [] => []
  | x :: L => (g * l x.1, true) :: (g * l x.1 * r x.2, false) ::
      alternatingEdges (g * l x.1 * r x.2) L

theorem alternatingEdges_translate (a g : G) (L : List (A × B)) :
    alternatingEdges l r (a * g) L =
      (alternatingEdges l r g L).map (fun p => (a * p.1, p.2)) := by
  induction L generalizing g with
  | nil => rfl
  | cons x L ih => simp only [alternatingEdges, List.map_cons, mul_assoc, ih]

theorem alternatingEdges_last (g : G) (L : List (A × B)) (h : L ≠ []) :
    (alternatingEdges l r g L).getLast? = some (g * alternatingProduct l r L, false) := by
  induction L generalizing g with
  | nil => contradiction
  | cons x L ih =>
    rw [alternatingEdges, alternatingProduct_cons]
    cases L with
    | nil => simp [alternatingEdges, alternatingProduct, mul_assoc]
    | cons y L =>
      have hh := ih (g * l x.1 * r x.2) (List.cons_ne_nil _ _)
      simpa only [alternatingEdges, List.getLast?_cons_cons, mul_assoc] using hh

theorem alternatingEdges_reduced (g : G) (L : List (A × B))
    (h : ∀ x ∈ L, l x.1 ≠ 1 ∧ r x.2 ≠ 1) :
    FreeGroup.IsReduced ((g, false) :: alternatingEdges l r g L) := by
  induction L generalizing g with
  | nil => exact FreeGroup.IsReduced.singleton
  | cons x L ih =>
    have hx := h x List.mem_cons_self
    rw [alternatingEdges, FreeGroup.isReduced_cons_cons, FreeGroup.isReduced_cons_cons]
    refine ⟨fun he => (hx.1 (mul_eq_left.mp he.symm)).elim,
      fun he => (hx.2 (mul_eq_left.mp he.symm)).elim,
      ih _ (fun y hy => h y (List.mem_cons_of_mem _ hy))⟩

theorem alternatingEdges_cyclicallyReduced (g : G) (L : List (A × B))
    (h : ∀ x ∈ L, l x.1 ≠ 1 ∧ r x.2 ≠ 1) (hw : alternatingProduct l r L = 1) :
    FreeGroup.IsCyclicallyReduced (alternatingEdges l r g L) := by
  refine ⟨List.IsChain.tail (alternatingEdges_reduced l r g L h), ?_⟩
  intro a ha b hb
  have hn : L ≠ [] := by rintro rfl; simp [alternatingEdges] at ha
  rw [alternatingEdges_last l r g L hn, hw, mul_one, Option.mem_def, Option.some.injEq] at ha
  obtain ⟨x, L, rfl⟩ := List.exists_cons_of_ne_nil hn
  rw [alternatingEdges, List.head?_cons, Option.mem_def, Option.some.injEq] at hb
  subst a b
  exact fun he => ((h x List.mem_cons_self).1 (mul_eq_left.mp he.symm)).elim

end B0192
