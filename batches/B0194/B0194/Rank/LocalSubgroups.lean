module

public import B0194.Rank.FiniteStabilizers

@[expose] public noncomputable section

namespace B0194

open scoped Classical

variable {G : Type*} [Group G] {d : ℕ}

theorem finiteOrderGroup_mono (H : Subgroup G) : finiteOrderGroup H ≤ finiteOrderGroup G := by
  rw [finiteOrderGroup, AddSubgroup.closure_le]
  rintro _ ⟨K, hK, rfl⟩
  have : Finite (K.map H.subtype) :=
    ((Set.toFinite (K : Set H)).image H.subtype).to_subtype
  rw [← Subgroup.card_subtype H K]
  exact one_div_card_mem _

theorem finiteOrderGroup_eq_zmultiples (hd : IsLcmFiniteSubgroupOrders G d) :
    finiteOrderGroup G = AddSubgroup.zmultiples (1 / (d : ℝ)) := by
  apply le_antisymm
  · rw [finiteOrderGroup, AddSubgroup.closure_le]
    rintro _ ⟨H, hH, rfl⟩
    rw [SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff]
    refine ⟨((d / Nat.card H : ℕ) : ℤ), ?_⟩
    have hn : (Nat.card H : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    have hdp : (d : ℝ) ≠ 0 := by exact_mod_cast hd.1.ne'
    rw [zsmul_eq_mul, Int.cast_natCast, Nat.cast_div (hd.2.1 H hH) hn]
    field_simp
  · rw [AddSubgroup.zmultiples_le]
    exact one_div_mem_of_lcm hd _ fun H hH => one_div_card_mem H

theorem exists_subgroup_entry {R : Type*} [Semiring R] (H : Subgroup G)
    (x : MonoidAlgebra R G) (hx : ∀ g ∈ x.coeff.support, g ∈ H) :
    ∃ y : MonoidAlgebra R H, MonoidAlgebra.mapDomain ((↑) : H → G) y = x := by
  refine ⟨x.coeff.sum fun g c => if h : g ∈ H then MonoidAlgebra.single ⟨g, h⟩ c else 0, ?_⟩
  rw [mapDomain_coe_finsuppSum]
  refine Eq.trans ?_ (MonoidAlgebra.sum_coeff_single x)
  rw [Finsupp.sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [dite_eq_left (hx g hg), MonoidAlgebra.mapDomain_single]

theorem exists_subgroup_matrix {ι κ R : Type*} [Fintype ι] [Fintype κ] [Semiring R]
    (P : Subgroup G → Prop) (h : ∀ S : Finset G, ∃ H : Subgroup G, (∀ g ∈ S, g ∈ H) ∧ P H)
    (A : Matrix ι κ (MonoidAlgebra R G)) :
    ∃ H : Subgroup G, P H ∧ ∃ B : Matrix ι κ (MonoidAlgebra R H),
      B.map (MonoidAlgebra.mapDomain ((↑) : H → G)) = A := by
  obtain ⟨H, hH, hp⟩ := h (Finset.univ.biUnion fun p : ι × κ => (A p.1 p.2).coeff.support)
  have he (i : ι) (j : κ) := exists_subgroup_entry H (A i j) fun g hg =>
    hH g (Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, hg⟩)
  exact ⟨H, hp, fun i j => (he i j).choose, Matrix.ext fun i j => (he i j).choose_spec⟩

theorem vnRank_mem_of_local {ι κ : Type*} [Fintype ι] [Fintype κ]
    (h : ∀ S : Finset G, ∃ H : Subgroup G, (∀ g ∈ S, g ∈ H) ∧
      ∀ B : Matrix ι κ (MonoidAlgebra ℂ H), vnRank B ∈ finiteOrderGroup H)
    (A : Matrix ι κ (MonoidAlgebra ℂ G)) : vnRank A ∈ finiteOrderGroup G := by
  obtain ⟨H, hH, B, rfl⟩ := exists_subgroup_matrix
    (fun H => ∀ B : Matrix ι κ (MonoidAlgebra ℂ H), vnRank B ∈ finiteOrderGroup H) h A
  rw [vnRank_map_subtype]
  exact finiteOrderGroup_mono H (hH B)

theorem rankGroup_eq_of_vnRank_mem
    (h : ∀ (m n : ℕ) (A : Mat (MonoidAlgebra ℂ G) m n), vnRank A ∈ finiteOrderGroup G)
    (k : Subfield ℂ) : rankGroup k G = finiteOrderGroup G := by
  refine le_antisymm ?_ (finiteOrderGroup_le_rankGroup k)
  rw [rankGroup, AddSubgroup.closure_le]
  rintro _ ⟨m, n, A, rfl⟩
  exact h _ _ (A.map (toComplex k))

theorem tau_integral_of_rankGroup_eq (k : Subfield ℂ) (hd : IsLcmFiniteSubgroupOrders G d)
    (h : rankGroup k G = AddSubgroup.zmultiples (1 / (d : ℝ)))
    {m n : ℕ} (A : Mat (MonoidAlgebra k G) m n) : ∃ z : ℤ, (d : ℝ) * tau k A = z := by
  have hm : tau k A ∈ rankGroup k G := AddSubgroup.subset_closure ⟨m, n, A, rfl⟩
  rw [h, AddSubgroup.mem_zmultiples_iff] at hm
  obtain ⟨z, hz⟩ := hm
  have hp : (d : ℝ) ≠ 0 := by exact_mod_cast hd.1.ne'
  refine ⟨z, ?_⟩
  rw [← hz, zsmul_eq_mul]
  field_simp

end B0194
