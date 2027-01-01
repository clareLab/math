module

public import B0198.Cohomology.Descent

public section

namespace B0198.Cohomology

open scoped Topology

theorem finiteSplitting {K L M : Type} [Field K] [Field L] [Algebra K L] [Normal K L]
    [AddCommGroup M] [DistribMulAction Gal(L/K) M]
    {c : Gal(L/K) → Gal(L/K) → M} (hc : IsTwoCocycle c) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (π : Gal(L/K) →* Q),
      Function.Surjective π ∧ IsOpen (π.ker : Set Gal(L/K)) ∧ SplitsOver π.ker c := by
  have hn : {p : Gal(L/K) × Gal(L/K) | c p.1 p.2 = c 1 1} ∈ 𝓝 (1, 1) :=
    (hc.1.isOpen_fiber (c 1 1)).mem_nhds rfl
  obtain ⟨U, hU, V, hV, h⟩ := mem_nhds_prod_iff.mp hn
  obtain ⟨E, hE, hN, hf⟩ := (krullTopology_mem_nhds_one_iff_of_normal K L
    (U ∩ V)).mp (Filter.inter_mem hU hV)
  let π : Gal(L/K) →* Gal(E/K) := AlgEquiv.restrictNormalHom E
  have ek : π.ker = E.fixingSubgroup := E.restrictNormalHom_ker
  refine ⟨Gal(E/K), inferInstance, inferInstance, π, AlgEquiv.restrictNormalHom_surjective L,
    ek.symm ▸ E.fixingSubgroup_isOpen, fun _ => c 1 1, IsLocallyConstant.const _, ?_⟩
  have he (g l : π.ker) : c g l = c 1 1 :=
    h (a := (g.val, l.val)) ⟨(hf (ek ▸ g.property)).1, (hf (ek ▸ l.property)).2⟩
  intro g l
  have e := hc.2 g.val 1 1
  have hg : c g 1 = c 1 1 := he g 1
  simp only [mul_one, hg, add_left_inj] at e
  simp only [he, ← e, add_sub_cancel_right]

theorem finiteAnnihilator : Statements.FiniteAnnihilator := by
  intro K L M _ _ _ _ _ _ c hc
  obtain ⟨Q, hQ, hfin, π, hs, ho, hp⟩ := finiteSplitting hc
  have : π.ker.FiniteIndex := by
    constructor
    rw [← MonoidHom.comap_bot, Subgroup.index_comap_of_surjective _ hs]
    exact Subgroup.index_ne_zero
  exact ⟨π.ker.index, Nat.pos_of_ne_zero Subgroup.index_ne_zero,
    transfer _ _ π.ker ho c hc hp⟩

end B0198.Cohomology
