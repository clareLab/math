module

public import B0192.Criteria.Powers.Boundary
public import B0192.CrossedProduct.CoherenceReduction
public import B0192.CrossedProduct.FiniteIndexTransfer

public section

namespace B0192

open MonoidAlgebra

universe u

theorem powerPresentationCoherence : PowerPresentationCoherence.{u} := by
  intro I J G Q k _ _ _ p w n hs hn hp F _ _ q ho he π hq h H
  classical
  have ho' (j : J) : orderOf (p (w j)) = n j := by
    apply Nat.dvd_antisymm
    · rw [orderOf_dvd_iff_pow_eq_one, ← map_pow, ← MonoidHom.mem_ker, hp]
      exact Subgroup.subset_normalClosure ⟨j, rfl⟩
    · exact ho j ▸ orderOf_map_dvd q (p (w j))
  let C := fun j => Subgroup.zpowers (p (w j))
  have hc : ∀ j, ∀ c ∈ C j, c ∈ q.ker → c = 1 := by
    intro j c h h'
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp h
    rw [MonoidHom.mem_ker, map_zpow, ← orderOf_dvd_iff_zpow_eq_one, ho] at h'
    rwa [← orderOf_dvd_iff_zpow_eq_one, ho']
  let e (j : J) := finEquivZPowers
    (orderOf_pos_iff.mp ((ho' j).symm ▸ hn j : 0 < orderOf (p (w j))))
  let _ : ∀ j, Fintype (C j) := fun j => Fintype.ofEquiv _ (e j)
  let b := Finsupp.basisSingleOne (ι := I) (R := MonoidAlgebra k G)
  let δ := b.constr k (fun i => of k G (p (FreeGroup.of i)) - 1)
  have hv (i) : δ (b i) = of k G (p (FreeGroup.of i)) - 1 := b.constr_basis _ _ i
  obtain ⟨d, h1, hd', hd⟩ := exists_fox_derivative (k := k) p b
  apply isCoherent_groupAlgebra_of_left
  apply isLeftCoherent_groupAlgebra_subgroup H
  apply isLeftCoherent_groupAlgebra_of_finiteIndex q.ker
  refine isLeftCoherent_of_norm_family q.ker (he.2 k _) b δ
    (mem_range_boundary_iff p b hs δ hv) C hc (d ∘ w) ?_ π hq ?_
  swap
  · intro S hS
    obtain ⟨j, hj, D, hD, hn', hi, h0⟩ := h S hS
    let P := b.constr k fun i => D (FreeGroup.of i)
    have hP : P ∘ d = D := by
      refine fox_derivative_ext (p := p) (k := k) ?_ hD ?_
      · intro x y
        simp only [Function.comp_apply, hd, map_add, map_smul]
      intro i
      rw [Function.comp_apply, hd']
      exact b.constr_basis _ _ i
    refine ⟨j, hj, P, ?_⟩
    have hh (i : J) : P ((d ∘ w) i) = D (w i) := congrFun hP _
    simp only [hh]
    exact ⟨hn', hi, h0⟩
  rw [ker_boundary_eq_span p b δ hv d h1 hd' hd hs hp]
  apply congrArg (Submodule.span (MonoidAlgebra k G))
  rw [← Set.range_comp]
  apply congrArg Set.range
  funext j
  simp only [Function.comp_apply, fox_derivative_pow h1 hd]
  rw [← ho' j, ← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv (e j) (fun i => of k G (p (w j) ^ i.val) • d (w j))
    (fun c : C j => of k G c.val • d (w j)) (fun _ => rfl)


end B0192
