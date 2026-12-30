module

public import B0194.Rank.CosetInduction

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace PPSubspace
open scoped Classical

universe u

variable {G : Type u} [Group G] {H : Subgroup G} [hN : H.Normal]
  (c : G ⧸ H → G) (hc : ∀ x, ((c x : G) : G ⧸ H) = x)
  (P : Finset (G ⧸ H)) (hp : ∀ x, x ∈ P) {ι : Type u} [Fintype ι]

def normalConjugation (H : Subgroup G) [h : H.Normal] (g : G) : H ≃* H where
  toFun x := ⟨g * x * g⁻¹, h.conj_mem _ x.2 _⟩
  invFun x := ⟨g⁻¹ * x * (g⁻¹)⁻¹, h.conj_mem _ x.2 _⟩
  left_inv x := Subtype.ext (by change g⁻¹ * (g * (x : G) * g⁻¹) * (g⁻¹)⁻¹ = x; group)
  right_inv x := Subtype.ext (by change g * (g⁻¹ * (x : G) * (g⁻¹)⁻¹) * g⁻¹ = x; group)
  map_mul' x y := Subtype.ext (by
    change g * ((x : G) * y) * g⁻¹ = g * x * g⁻¹ * (g * y * g⁻¹)
    group)

theorem selection_cosetSpace_invariant (W : InvariantSubspace ι G) (t : ℝ) (g : G) :
    ∀ y ∈ (selection (cosetSpace c hc P hp W) t).1,
      cosetRestrict c hc P ι (rightTranslate g (cosetExtend c hc P ι y)) ∈
        (selection (cosetSpace c hc P hp W) t).1 := by
  let T := (cosetRestrict c hc P ι).comp
    ((rightTranslate g).toContinuousLinearEquiv.toContinuousLinearMap.comp (cosetExtend c hc P ι))
  have he (y) : T y = cosetRestrict c hc P ι (rightTranslate g (cosetExtend c hc P ι y)) := rfl
  refine selection_of_semilinear (e := normalConjugation H g) (X := cosetSpace c hc P hp W)
    (Y := cosetSpace c hc P hp W) T ?_ ?_ ?_ t
  · intro h y
    rw [he, he, cosetExtend_translate c hc P hp, ← cosetRestrict_translate,
      rightTranslate_rightTranslate, rightTranslate_rightTranslate]
    have hm : (normalConjugation H g h : G) * g = g * h :=
      inv_mul_cancel_right (g * (h : G)) g
    rw [hm]
  · intro j
    rw [he]
    have hs {inst : DecidableEq ((P × ι) × H)} :
        cosetExtend c hc P ι (lp.single 2 (j, 1) 1) = lp.single 2 (j.2, c j.1) 1 := by
      rw [cosetExtend, l2Extend_single]
      simp [cosetEmbedding]
    rw [hs, rightTranslate_single]
    have h : (Function.support (lp.single 2 (j.2, c j.1 * g⁻¹) (1 : ℂ) : ι × G → ℂ)).Finite := by
      refine (Set.finite_singleton (j.2, c j.1 * g⁻¹)).subset fun p hx => ?_
      by_contra hn
      exact hx (lp.single_apply_ne _ _ _ (show p ≠ (j.2, c j.1 * g⁻¹) from hn))
    exact h.preimage (cosetEmbedding_injective c hc P ι).injOn
  · intro y hy
    change cosetExtend c hc P ι (T y) ∈ W.1
    rw [he, cosetExtend_cosetRestrict c hc P hp]
    exact W.2.2 g _ hy

theorem selection_cosetSpace (W : InvariantSubspace ι G) (t : ℝ) :
    selection (cosetSpace c hc P hp W) t = cosetSpace c hc P hp (selection W t) := by
  obtain ⟨Z, hz⟩ := exists_cosetSpace_of_invariant c hc P hp _
    (selection_cosetSpace_invariant c hc P hp W t)
  have hZ := (ppClosure_cosetSpace_iff c hc P hp Z).mp (by rw [hz]; exact selection_mem _ _)
  have hs := (selection_mem W t).coset c hc P hp
  have hn : (0 : ℝ) < P.card := by
    exact_mod_cast Finset.card_pos.mpr (show P.Nonempty from ⟨((1 : G) : G ⧸ H), hp _⟩)
  have h1 := objective_le (cosetSpace c hc P hp W) t hs
  rw [← hz, ← cosetSpace_inf, ← cosetSpace_inf, dim_cosetSpace, dim_cosetSpace,
    dim_cosetSpace, dim_cosetSpace] at h1
  have ha := le_selection W t hZ (le_of_mul_le_mul_left (a := (P.card : ℝ)) (by
    linarith) hn)
  refine le_antisymm (hz.ge.trans ((cosetSpace_le_iff c hc P hp Z _).mpr ha)) ?_
  apply le_selection _ _ hs
  rw [← hz, ← cosetSpace_inf, ← cosetSpace_inf, dim_cosetSpace, dim_cosetSpace,
    dim_cosetSpace, dim_cosetSpace]
  linarith [mul_le_mul_of_nonneg_left (objective_le W t hZ) hn.le]

end B0194
