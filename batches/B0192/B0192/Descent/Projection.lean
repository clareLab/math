module

public import B0192.CrossedProduct.HomogeneousUnits

@[expose] public section

namespace B0192.CrossedProduct

universe u

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  (N : Subgroup G)

noncomputable def coordinates : (G →₀ K) ≃+ X.R :=
  AddEquiv.ofBijective (AddMonoidHom.mk' X.basisMap fun _ _ =>
    Finsupp.sum_add_index' (fun _ => by simp)
      (fun _ _ _ => by rw [map_add, add_mul])) X.basisMap_bijective

noncomputable def projection : X.R →+ X.sub N := by
  classical
  let t (g : G) (a : K) : X.sub N :=
    if h : g ∈ N then X.restrictCoeff N a * (X.restrictUnit N ⟨g, h⟩ : X.sub N) else 0
  let p : (G →₀ K) →+ X.sub N := AddMonoidHom.mk' (fun f => f.sum t) fun _ _ =>
    Finsupp.sum_add_index' (fun g => by simp [t])
      (fun g _ _ => by by_cases h : g ∈ N <;> simp [t, h, add_mul])
  exact p.comp X.coordinates.symm.toAddMonoidHom

open scoped Classical

theorem projection_term (g : G) (a : K) :
    (X.projection N (X.coeff a * X.unit g) : X.R) =
      if g ∈ N then X.coeff a * X.unit g else 0 := by
  classical
  have hh : X.coordinates (Finsupp.single g a) = X.coeff a * X.unit g :=
    X.basisMap_single g a
  unfold projection
  rw [← hh, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply, hh]
  change (((Finsupp.single g a).sum fun k b => if h : k ∈ N then
    X.restrictCoeff N b * (X.restrictUnit N ⟨k, h⟩ : X.sub N) else 0 : X.sub N) : X.R) = _
  rw [Finsupp.sum_single_index (by simp)]
  by_cases h : g ∈ N
  · rw [dite_eq_left h, ite_eq_left h]
    rfl
  · rw [dite_eq_right h, ite_eq_right h]
    rfl

theorem projection_sub (x : X.sub N) : X.projection N x.val = x := by
  obtain ⟨f, hf⟩ := X.sub_subset_termSet N x.2
  apply Subtype.ext
  rw [← hf, map_finsuppSum, ← Subring.subtype_apply, map_finsuppSum]
  refine Finset.sum_congr rfl fun g _ => ?_
  exact (X.projection_term N g (f g)).trans (ite_eq_left g.2)

theorem projection_mul (x : X.R) (y : X.sub N) :
    X.projection N (x * y.val) = X.projection N x * y := by
  obtain ⟨f, rfl⟩ := X.bijective.2 x
  rw [Finsupp.sum_mul, map_finsuppSum, map_finsuppSum, Finsupp.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hg : g ∈ N
  · let z : X.sub N := ⟨_, mul_mem (X.coeff_mem_sub N (f g)) (X.unit_mem_sub hg)⟩
    exact (X.projection_sub N (z * y)).trans (congrArg (· * y) (X.projection_sub N z).symm)
  apply Subtype.ext
  rw [Subring.coe_mul, X.projection_term, ite_eq_right hg, zero_mul]
  obtain ⟨p, hp⟩ := X.sub_subset_termSet N y.2
  dsimp only at hp ⊢
  rw [← hp, Finsupp.mul_sum, map_finsuppSum, ← Subring.subtype_apply, map_finsuppSum]
  refine Finset.sum_eq_zero fun k _ => ?_
  obtain ⟨b, hb⟩ := X.exists_term_mul_term (f g) (p k) g k
  dsimp only
  rw [hb]
  exact (X.projection_term N _ _).trans (ite_eq_right fun hm =>
    hg (by simpa using N.mul_mem hm (N.inv_mem k.2)))

end B0192.CrossedProduct
