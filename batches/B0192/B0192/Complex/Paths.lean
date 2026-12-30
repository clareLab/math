module

public import B0192.Propositions
public import Mathlib.GroupTheory.QuotientGroup.Basic

public section

namespace B0192.PolygonalComplex

universe u

variable {X : PolygonalComplex.{u}} {x y : X.V} {S T : Set X.D}

theorem projection_surjective (X : PolygonalComplex.{u}) (S : Set X.D) :
    Function.Surjective (X.projection S) := QuotientGroup.mk_surjective

theorem projection_boundary {d : X.D} (h : d ∈ S) :
    X.projection S (X.boundary d).word = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨d, h, rfl⟩)

theorem projection_lift {G : Type u} [Group G] (f : FreeGroup X.E →* G)
    (h : ∀ d ∈ S, f (X.boundary d).word = 1) :
    ∃ r : X.Presentation S →* G, ∀ w, r (X.projection S w) = f w := by
  have hh : X.relations S ≤ f.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨d, hd, rfl⟩
    exact h d hd
  exact ⟨QuotientGroup.lift _ f hh, fun _ => rfl⟩

theorem projection_factor (h : S ⊆ T) :
    ∃ r : X.Presentation S →* X.Presentation T,
      ∀ w, r (X.projection S w) = X.projection T w :=
  projection_lift _ (fun _ hd => projection_boundary (h hd))

theorem path_endpoint (p : X.Path x y) (z : X.V) :
    Nonempty (X.Path z x) ↔ Nonempty (X.Path z y) :=
  ⟨fun ⟨q⟩ => ⟨q.append p⟩, fun ⟨q⟩ => ⟨q.append p.reverse⟩⟩

theorem exists_paths (X : PolygonalComplex.{u}) (x : X.V) :
    ∃ u : X.V → FreeGroup X.E, u x = 1 ∧
      ∀ y, Nonempty (X.Path x y) → ∃ p : X.Path x y, u y = p.word := by
  classical
  have h (y : X.V) : ∃ w : FreeGroup X.E, (y = x → w = 1) ∧
      (Nonempty (X.Path x y) → ∃ p : X.Path x y, w = p.word) := by
    by_cases he : y = x
    · subst y
      exact ⟨1, fun _ => rfl, fun _ => ⟨.nil _, rfl⟩⟩
    by_cases hp : Nonempty (X.Path x y)
    · exact ⟨hp.some.word, fun hy => (he hy).elim, fun _ => ⟨hp.some, rfl⟩⟩
    exact ⟨1, fun _ => rfl, fun hy => (hp hy).elim⟩
  choose u hu hv using h
  exact ⟨u, hu x rfl, hv⟩

theorem exists_loop_retraction (X : PolygonalComplex.{u}) (S : Set X.D) (x : X.V) :
    ∃ f : X.Presentation S →* X.Presentation S,
      (∀ g, f g ∈ X.loops S x) ∧ ∀ g ∈ X.loops S x, f g = g := by
  classical
  obtain ⟨u, hu, hv⟩ := X.exists_paths x
  let q := X.projection S
  let F (e : X.E) := if Nonempty (X.Path x (X.source e)) then
    q (u (X.source e) * FreeGroup.of e * (u (X.target e))⁻¹) else 1
  let f := FreeGroup.lift F
  have hh {a b : X.V} (p : X.Path a b) :
      f p.word = if Nonempty (X.Path x a) then q (u a * p.word * (u b)⁻¹) else 1 := by
    induction p with
    | nil a => simp [EdgePath.word]
    | edge e => exact FreeGroup.lift_apply_of
    | reverse p ih =>
      rw [EdgePath.word, map_inv, ih, path_endpoint p x]
      split <;> simp [mul_assoc]
    | append p r ih ik =>
      rw [EdgePath.word, map_mul, ih, ik, path_endpoint p x]
      split <;> simp [mul_assoc]
  obtain ⟨r, hr⟩ := projection_lift (S := S) f (by
    intro d hd
    rw [hh]
    split
    · rw [map_mul, map_mul, map_inv, show q (X.boundary d).word = 1 from
        projection_boundary hd, mul_one, mul_inv_cancel]
    rfl)
  refine ⟨r, fun g => ?_, ?_⟩
  · obtain ⟨w, rfl⟩ := X.projection_surjective S g
    rw [hr]
    have h (e : X.E) : f (FreeGroup.of e) ∈ X.loops S x := by
      rw [show f (FreeGroup.of e) = F e from FreeGroup.lift_apply_of]
      unfold F
      split
      · next h =>
          obtain ⟨a, ha⟩ := hv _ h
          obtain ⟨b, hb⟩ := hv _ ((path_endpoint (.edge e : X.Path _ _) x).mp h)
          rw [ha, hb]
          exact ⟨(a.append (.edge e)).append b.reverse, rfl⟩
      exact (X.loops S x).one_mem
    induction w with
    | one => rw [map_one]; exact (X.loops S x).one_mem
    | of e => exact h e
    | inv_of e _ => rw [map_inv]; exact (X.loops S x).inv_mem (h e)
    | mul a b ha hb => rw [map_mul]; exact (X.loops S x).mul_mem ha hb
  rintro _ ⟨p, rfl⟩
  rw [hr, hh, ite_eq_left (show Nonempty (X.Path x x) from ⟨.nil x⟩), hu]
  simp [q]

theorem HasNoProperPowers.nonpower (h : X.HasNoProperPowers) (d : X.D) (hd : d ∉ S)
    (a : X.Presentation S) (n : ℕ) (hn : 2 ≤ n) :
    X.projection S (X.boundary d).word ≠ a ^ n := by
  intro he
  obtain ⟨r, hr⟩ := projection_factor (show S ⊆ {d}ᶜ from fun _ hm he => hd (he ▸ hm))
  let T : Set X.D := {d}ᶜ
  obtain ⟨f, hf, hg⟩ := X.exists_loop_retraction T (X.start d)
  obtain ⟨p, hp⟩ := hf (r a)
  apply h d p n hn
  rw [hp, ← map_pow, ← map_pow, ← he, hr]
  exact (hg _ ⟨X.boundary d, rfl⟩).symm

end B0192.PolygonalComplex
