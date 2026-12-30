module

public import B0192.Tree.AlternatingEdges

public section

namespace B0192

open FreeGroup (mk mul_mk mk_eq_inv_of mk_eq_of)

universe u

variable {A B G H : Type u} [Group A] [Group B] [Group G] [Group H]
  (l : A →* G) (r : B →* G) (q : FreeGroup G →* H) (f : G → H)

theorem alternatingEdges_prefix (hl : ∀ g a, f (g * l a) = f g)
    (hr : ∀ g b, f (g * r b) = f g * q (FreeGroup.of g) * (q (FreeGroup.of (g * r b)))⁻¹)
    (L : List (A × B)) (g : G) (U V : List (G × Bool)) (x : G) (b : Bool)
    (he : alternatingEdges l r g L = U ++ (x, b) :: V) :
    f g * q (mk U) = if b then f x else f x * q (FreeGroup.of x) := by
  induction L generalizing g U with
  | nil => simp [alternatingEdges] at he
  | cons a L ih =>
    rw [alternatingEdges] at he
    cases U with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at he
      obtain ⟨⟨rfl, rfl⟩, _⟩ := he
      rw [show mk ([] : List (G × Bool)) = 1 from rfl, map_one, mul_one, hl]
      rfl
    | cons p U =>
      rw [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, he⟩ := he
      cases U with
      | nil =>
        simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at he
        obtain ⟨⟨rfl, rfl⟩, _⟩ := he
        rw [mk_eq_of, hr, hl, inv_mul_cancel_right]
        rfl
      | cons p U =>
        rw [List.cons_append, List.cons.injEq] at he
        obtain ⟨rfl, he⟩ := he
        have hh := ih _ U he
        rw [← hh, hr, hl]
        rw [show mk ((g * l a.1, true) :: (g * l a.1 * r a.2, false) :: U) =
          mk [(g * l a.1, true)] * (mk [(g * l a.1 * r a.2, false)] * mk U) from rfl,
          mk_eq_of, mk_eq_inv_of, map_mul, map_mul, map_inv]
        simp only [mul_assoc]

end B0192
