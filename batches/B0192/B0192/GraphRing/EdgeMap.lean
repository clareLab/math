module

public import B0192.GraphRing.VertexTwist
public import B0192.GraphRing.Potential

public section

namespace B0192.CrossedProduct

universe u

open MulAction

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  {T : TreeAction G} {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}
  (U : DivRep (X.treeRing T i))

theorem exists_edgeMap (v : T.V) (E : Subgroup (⊤ : Subgroup G))
    (he : E ≤ stabilizer (⊤ : Subgroup G) v) :
    ∃ l : unitClosure (X.degree ⊤) (X.unitHom (X.treeRep T i U)) E →+* (i v).D,
      ∀ a, U.map (X.vertexMap T i v (l a)) = a.val := by
  let F := unitClosure (X.degree ⊤) (X.unitHom (X.treeRep T i U)) E
  let p := U.map.comp (X.vertexMap T i v)
  have hl (a : F) : ∃ b, p b = a.val := by
    induction a using unitClosure_induction with
    | gen u hu =>
      have hm : X.homogeneousValue u ∈ X.sub (stabilizer G v) := by
        rw [X.homogeneousValue_eq]
        exact mul_mem (X.coeff_mem_sub _ _) (X.unit_mem_sub (he hu))
      let b : X.sub (stabilizer G v) := ⟨_, hm⟩
      refine ⟨(i v).map b, ?_⟩
      change U.map (X.vertexMap T i v ((i v).map b)) = U.map (X.treeRingOf T i b)
      rw [X.vertexMap_apply]
    | one => exact ⟨1, map_one p⟩
    | add _ _ h h' =>
      obtain ⟨b, hb⟩ := h
      obtain ⟨c, hc⟩ := h'
      exact ⟨b + c, by rw [map_add, hb, hc]; rfl⟩
    | mul _ _ h h' =>
      obtain ⟨b, hb⟩ := h
      obtain ⟨c, hc⟩ := h'
      exact ⟨b * c, by rw [map_mul, hb, hc]; rfl⟩
    | neg _ h =>
      obtain ⟨b, hb⟩ := h
      exact ⟨-b, by rw [map_neg, hb]; rfl⟩
    | inv _ h =>
      obtain ⟨b, hb⟩ := h
      exact ⟨b⁻¹, by rw [map_inv₀, hb]; rfl⟩
  choose l hl' using hl
  let k : F →+* (i v).D :=
    { toFun := l
      map_zero' := p.injective ((hl' 0).trans (map_zero p).symm)
      map_one' := p.injective ((hl' 1).trans (map_one p).symm)
      map_add' := fun a b => p.injective (by rw [hl', map_add, hl', hl']; rfl)
      map_mul' := fun a b => p.injective (by rw [hl', map_mul, hl', hl']; rfl) }
  exact ⟨k, hl'⟩

end B0192.CrossedProduct
