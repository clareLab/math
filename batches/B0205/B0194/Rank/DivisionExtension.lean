module

public import B0194.Rank.DivisionGraph

@[expose] public noncomputable section

namespace B0194

variable {R D S : Type*} [Ring R] [DivisionRing D] [Ring S]
  (φ : R →+* D) (ψ : R →+* S)

theorem eq_of_mem_divisionClosure_prod (f : D →+* S) (hf : f.comp φ = ψ)
    {x : D} {y : S} (h : (x, y) ∈ divisionClosure (φ.prod ψ).range) : f x = y := by
  let T : Subring (D × S) := (f.comp (RingHom.fst D S)).eqLocus (RingHom.snd D S)
  have ht : divisionClosure (φ.prod ψ).range ≤ T := by
    refine sInf_le ⟨?_, ?_⟩
    · rintro _ ⟨a, rfl⟩
      exact DFunLike.congr_fun hf a
    · rintro ⟨a, b⟩ ⟨c, d⟩ hab huv hvu
      change f a = b at hab
      have hac : c * a = 1 := congrArg Prod.fst hvu
      have hbd : b * d = 1 := congrArg Prod.snd huv
      change f c = d
      rw [← mul_one (f c), ← hbd, ← mul_assoc, ← hab, ← map_mul, hac, map_one, one_mul]
  exact ht h

theorem divisionRank_extension (hc : Subfield.closure (Set.range φ) = ⊤)
    (r : SylvesterRank S) (hz : ∀ y, r.scalarRank y = 0 → y = 0)
    (hu : ∀ y, r.scalarRank y = 1 → IsUnit y)
    (he : ∀ m n (A : Mat R m n), r.rank (A.map ψ) = rowRank (A.map φ)) :
    ∃! f : D →+* S, f.comp φ = ψ := by
  let T := divisionClosure (φ.prod ψ).range
  have ht (x y) (h : (x, y) ∈ T) (hx : x ≠ 0) : IsUnit y := by
    apply hu
    rw [scalarRank_of_mem_graph φ ψ r he h]
    exact SylvesterRank.scalarRank_eq_one (isUnit_iff_ne_zero.mpr hx)
  have unique (x : D) (y z : S) (hy : (x, y) ∈ T) (hz' : (x, z) ∈ T) : y = z := by
    have hh : (x - x, y - z) ∈ T := T.sub_mem hy hz'
    apply sub_eq_zero.mp
    apply hz
    rw [scalarRank_of_mem_graph φ ψ r he hh, sub_self, SylvesterRank.scalarRank_zero]
  choose g hg using exists_mem_divisionClosure_prod φ ψ hc ht
  let f : D →+* S :=
    { toFun := g
      map_zero' := unique 0 _ _ (hg 0) T.zero_mem
      map_one' := unique 1 _ _ (hg 1) T.one_mem
      map_add' := fun a b => unique (a + b) _ _ (hg _) (T.add_mem (hg a) (hg b))
      map_mul' := fun a b => unique (a * b) _ _ (hg _) (T.mul_mem (hg a) (hg b)) }
  refine ⟨f, RingHom.ext fun a => unique (φ a) _ _ (hg _) ?_, fun f' hf' => ?_⟩
  · exact le_divisionClosure (φ.prod ψ).range ⟨a, rfl⟩
  · exact RingHom.ext fun a => eq_of_mem_divisionClosure_prod φ ψ f' hf' (hg a)

end B0194
