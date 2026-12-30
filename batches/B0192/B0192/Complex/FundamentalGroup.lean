module

public import B0192.Complex.Homotopy

public section

namespace B0192.PolygonalComplex.PathClass

universe u

variable {X : PolygonalComplex.{u}} {x y : X.V} {S : Set X.D}

theorem loop_evaluation (X : PolygonalComplex.{u}) (S : Set X.D) (x : X.V) :
    ∃ r : X.Presentation S →* X.PathClass S x x,
      ∀ p : X.Path x x, r (X.projection S p.word) = mk S p := by
  classical
  let u (y : X.V) (h : Nonempty (X.Path x y)) : X.PathClass S x y :=
    if e : y = x then e.symm ▸ (mk S (.nil x) : X.PathClass S x x) else mk S h.some
  let F (e : X.E) : X.PathClass S x x :=
    if h : Nonempty (X.Path x (X.source e)) then
      comp (comp (u _ h) (mk S (.edge e)))
        (inv (u _ ((path_endpoint (.edge e : X.Path _ _) x).mp h)))
    else 1
  let f := FreeGroup.lift F
  have hh {a b : X.V} (p : X.Path a b) :
      f p.word = if h : Nonempty (X.Path x a) then
        comp (comp (u _ h) (mk S p)) (inv (u _ ((path_endpoint p x).mp h))) else 1 := by
    induction p with
    | nil a =>
      rw [EdgePath.word, map_one]
      split
      · exact (nil_path _).symm
      rfl
    | edge i => exact FreeGroup.lift_apply_of
    | reverse p ih =>
      rw [EdgePath.word, map_inv, ih]
      split
      · next h => rw [dite_eq_left ((path_endpoint p x).mp h)]; exact inv_path _ _ _
      · next h => rw [dite_eq_right (mt (path_endpoint p x).mpr h), inv_one]
    | append p t ih ik =>
      rw [EdgePath.word, map_mul, ih, ik]
      split
      · next h =>
          rw [dite_eq_left ((path_endpoint p x).mp h)]
          exact mul_paths _ _ _ _ _
      · next h => rw [dite_eq_right (mt (path_endpoint p x).mpr h), one_mul]
  obtain ⟨r, hr⟩ := projection_lift (S := S) f (by
    intro d hd
    rw [hh]
    split
    · have he : mk S (X.boundary d) = mk S (.nil (X.start d)) :=
        Quotient.sound (Homotopic.disk d hd)
      rw [he, nil_path]
    rfl)
  refine ⟨r, fun p => ?_⟩
  have hx : Nonempty (X.Path x x) := ⟨.nil x⟩
  have hu : u x hx = mk S (.nil x) := by simp [u]
  rw [hr, hh, dite_eq_left hx, hu]
  change ((1 : X.PathClass S x x) * mk S p) * 1⁻¹ = _
  simp

theorem homotopic_iff_projection_eq (S : Set X.D) (p q : X.Path x y) :
    X.Homotopic S p q ↔ X.projection S p.word = X.projection S q.word := by
  refine ⟨Homotopic.projection_eq, fun h => ?_⟩
  obtain ⟨r, hr⟩ := loop_evaluation X S x
  have he : comp (mk S p) (inv (mk S q)) = mk S (.nil x) := by
    change mk S (p.append q.reverse) = mk S (EdgePath.nil x : X.Path x x)
    rw [← hr, ← hr, EdgePath.word, EdgePath.word, EdgePath.word, map_mul, map_inv,
      h, mul_inv_cancel, map_one, map_one, map_one]
  have hu : mk S p = mk S q := by
    have hh := congrArg (fun a => comp a (mk S q)) he
    simpa only [assoc, cancel, right, left] using hh
  exact Quotient.exact hu


theorem exists_equiv_loops (X : PolygonalComplex.{u}) (S : Set X.D) (x : X.V) :
    ∃ e : X.loops S x ≃* X.PathClass S x x,
      ∀ p : X.Path x x, e ⟨X.projection S p.word, p, rfl⟩ = mk S p := by
  obtain ⟨r, hr⟩ := loop_evaluation X S x
  let f := r.comp (X.loops S x).subtype
  have hi : Function.Injective f := by
    rintro ⟨_, p, rfl⟩ ⟨_, q, rfl⟩ h
    change r (X.projection S p.word) = r (X.projection S q.word) at h
    rw [hr, hr] at h
    exact Subtype.ext ((homotopic_iff_projection_eq S p q).mp (Quotient.exact h))
  have hs : Function.Surjective f := by
    intro a
    obtain ⟨p, rfl⟩ := Quotient.exists_rep a
    exact ⟨⟨_, p, rfl⟩, hr p⟩
  exact ⟨MulEquiv.ofBijective f ⟨hi, hs⟩, hr⟩


end B0192.PolygonalComplex.PathClass
