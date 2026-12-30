module

public import B0192.LocallyIndicable.ProductsOfFreeGroups
public import B0192.Tree.GroupPushout
public import B0192.Tree.HNNStabilizer

public section

namespace B0192

open MulAction

universe u

variable {G A B C : Type u} [Group G] [Group A] [Group B] [Group C]

theorem commutative_image (f : A →* G) (hc : ∀ x y : A, x * y = y * x) :
    ∀ x y : f.range, x * y = y * x := by
  rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
  exact Subtype.ext (show f a * f b = f b * f a by rw [← map_mul, ← map_mul, hc])

theorem commutative_map (L : Subgroup G) (hc : ∀ x y : L, x * y = y * x) (f : G →* G) :
    ∀ x y : L.map f, x * y = y * x := by
  rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩
  apply Subtype.ext
  change f a * f b = f b * f a
  rw [← map_mul, ← map_mul]
  exact congrArg f (congrArg Subtype.val (hc ⟨a, ha⟩ ⟨b, hb⟩))

theorem IsGroupPushout.hereditarily_embeddable_of_abelian
    {i : C →* A} {j : C →* B} {l : A →* G} {r : B →* G}
    (h : IsGroupPushout i j l r) (hi : Function.Injective i) (hj : Function.Injective j)
    (hc : ∀ a b : C, a * b = b * a)
    (ha : EmbedsInProductOfFreeGroups A) (hb : EmbedsInProductOfFreeGroups B) :
    IsHereditarilyHughesFreeEmbeddable G := by
  obtain ⟨hl, hr⟩ := h.injective hi hj
  let L := l.range
  let R := r.range
  have he (g : G) : ∀ a b : ↥(stabilizer G (leftVertex L R g) ⊓
      stabilizer G (rightVertex L R g)), a * b = b * a := by
    rw [stabilizer_leftVertex, stabilizer_rightVertex,
      ← Subgroup.map_inf _ _ (MulAut.conj g).toMonoidHom (MulAut.conj g).injective]
    apply commutative_map
    rw [show L ⊓ R = (l.comp i).range from h.intersection]
    exact commutative_image _ hc
  apply (cosetTreeAction L R h.isTree).hereditarily_embeddable_of_abelian_edges
  · exact cosetTree_stabilizer h.isTree (P := @EmbedsInProductOfFreeGroups)
      EmbedsInProductOfFreeGroups.of_equiv
      (ha.of_equiv (MonoidHom.ofInjective hl)) (hb.of_equiv (MonoidHom.ofInjective hr))
  change ∀ x y, (cosetGraph L R).Adj x y →
    ∀ a b : ↥(stabilizer G x ⊓ stabilizer G y), a * b = b * a
  rintro x y ⟨g, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact he g
  rw [inf_comm]
  exact he g

theorem IsHNN.hereditarily_embeddable_of_abelian {l : A →* G} {t : G} {R : A → A → Prop}
    (h : IsHNN l t R) (hi : Function.Injective l) (ha : EmbedsInProductOfFreeGroups A)
    (L : Subgroup G) (hl : ∀ a b : L, a * b = b * a) (hr : ∀ a b, R a b → l b ∈ L) :
    IsHereditarilyHughesFreeEmbeddable G := by
  let K := stabilizer G (↑(1 : G) : G ⧸ l.range) ⊓ stabilizer G (↑t : G ⧸ l.range)
  let M := L.map (MulAut.conj t).toMonoidHom
  have hk : K ≤ M := by
    apply h.stabilizer_inf_le
    intro a b hab
    refine ⟨l b, hr a b hab, ?_⟩
    change t * l b * t⁻¹ = l a
    rw [← h.eq a b hab, mul_inv_cancel_right]
  have hc (a b : K) : a * b = b * a := by
    apply Subgroup.inclusion_injective hk
    rw [map_mul, map_mul]
    exact commutative_map L hl _ _ _
  have he (g : G) :
      ∀ a b : ↥(stabilizer G (↑g : G ⧸ l.range) ⊓
        stabilizer G (↑(g * t) : G ⧸ l.range)), a * b = b * a := by
    have hg : (↑g : G ⧸ l.range) = g • (↑(1 : G) : G ⧸ l.range) := by
      change (↑g : G ⧸ l.range) = ↑(g * 1)
      rw [mul_one]
    change ∀ a b : ↥(stabilizer G (↑g : G ⧸ l.range) ⊓
      stabilizer G (g • (↑t : G ⧸ l.range))), a * b = b * a
    rw [hg, stabilizer_smul_eq_stabilizer_map_conj, stabilizer_smul_eq_stabilizer_map_conj,
      ← Subgroup.map_inf _ _ (MulAut.conj g).toMonoidHom (MulAut.conj g).injective]
    exact commutative_map _ hc _
  apply h.treeAction.hereditarily_embeddable_of_abelian_edges
  · intro x
    obtain ⟨e⟩ := h.stabilizer_equiv hi x
    exact ha.of_equiv e
  change ∀ x y, h.cosetGraph.Adj x y →
    ∀ a b : ↥(stabilizer G x ⊓ stabilizer G y), a * b = b * a
  rintro x y ⟨g, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact he g
  rw [inf_comm]
  exact he g

end B0192
