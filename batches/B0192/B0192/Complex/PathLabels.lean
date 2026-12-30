module

public import B0192.Complex.EdgeDeletion

public section

namespace B0192.PolygonalComplex

universe u

variable {X : PolygonalComplex.{u}} {x y : X.V} {S : Set X.D} {e : X.E}

theorem constant_on_paths (F : X.Presentation S → X.V → ℤ)
    (h : ∀ g i, F (g * X.projection S (FreeGroup.of i)) (X.target i) = F g (X.source i))
    (p : X.Path x y) (g : X.Presentation S) :
    F (g * X.projection S p.word) y = F g x := by
  induction p generalizing g with
  | nil => rw [EdgePath.word, map_one, mul_one]
  | edge i => exact h g i
  | reverse p ih =>
    rw [EdgePath.word, map_inv, ← ih (g * (X.projection S p.word)⁻¹), inv_mul_cancel_right]
  | append a b ha hb => rw [EdgePath.word, map_mul, ← mul_assoc, hb, ha]

theorem exists_path_avoiding (h : ∀ a ∈ S, e ∉ (X.boundary a).edges)
    (p : X.Path x y) (hp : X.projection S p.word ∈ X.edgeSubgroup S e) :
    ∃ r : X.Path x y, e ∉ r.edges ∧ X.projection S r.word = X.projection S p.word := by
  classical
  let G := X.Presentation S
  let A := X.edgeSubgroup S e
  let q := X.projection S
  let t := q (FreeGroup.of e)
  let W (g : G) (v : X.V) := ∃ r : X.Path x v, e ∉ r.edges ∧ q r.word = g
  let I (g : G) (v : X.V) : ℤ := if W g v then 1 else 0
  let c (g : G) := I (g * t) (X.target e) - I g (X.source e)
  obtain ⟨P, hP⟩ := (isHNN_of_avoids h).potential c (by simp)
  let F (g : G) (v : X.V) := I g v - P ↑g
  have hh (g : G) (i : X.E) : F (g * q (FreeGroup.of i)) (X.target i) = F g (X.source i) := by
    by_cases hi : i = e
    · subst i
      unfold F
      rw [hP]
      unfold c t q
      omega
    have he : W (g * q (FreeGroup.of i)) (X.target i) ↔ W g (X.source i) := by
      constructor
      · rintro ⟨r, hr, he⟩
        refine ⟨r.append (.reverse (.edge i)), fun h => ?_, ?_⟩
        · exact h.elim hr (fun h => hi (Eq.symm h))
        rw [EdgePath.word, EdgePath.word, EdgePath.word, map_mul, map_inv, he,
          mul_inv_cancel_right]
      rintro ⟨r, hr, he⟩
      refine ⟨r.append (.edge i), fun h => ?_, ?_⟩
      · exact h.elim hr (fun h => hi (Eq.symm h))
      rw [EdgePath.word, EdgePath.word, map_mul, he]
    have hm : q (FreeGroup.of i) ∈ A.subtype.range := ⟨⟨_, edge_mem S hi⟩, rfl⟩
    unfold F I
    rw [QuotientGroup.mk_mul_of_mem g hm, he]
  have hv := constant_on_paths F hh p 1
  rw [one_mul] at hv
  have he : (↑(q p.word) : G ⧸ A.subtype.range) = ↑(1 : G) := by
    apply QuotientGroup.eq.mpr
    rw [Subgroup.range_subtype, mul_one]
    exact A.inv_mem hp
  have h1 : W 1 x := ⟨.nil _, fun h => h, map_one _⟩
  change I (q p.word) y - P ↑(q p.word) = I 1 x - P ↑(1 : G) at hv
  rw [he, sub_left_inj] at hv
  unfold I at hv
  rw [ite_eq_left h1] at hv
  by_contra hn
  rw [ite_eq_right hn] at hv
  exact zero_ne_one hv

end B0192.PolygonalComplex
