module

public import B0194.Rank.RankDenominator

@[expose] public noncomputable section

namespace B0194

universe u

variable {G : Type*} [Group G] {d : ℕ}

theorem RankDenominator.rankGroup_eq (h : RankDenominator G d)
    (hd : IsLcmFiniteSubgroupOrders G d) (k : Subfield ℂ) :
    rankGroup k G = AddSubgroup.zmultiples (1 / (d : ℝ)) := by
  apply le_antisymm
  · rw [rankGroup, AddSubgroup.closure_le]
    rintro _ ⟨m, n, A, rfl⟩
    obtain ⟨z, hz⟩ := h m n (A.map (toComplex k))
    have hp : (d : ℝ) ≠ 0 := by exact_mod_cast hd.1.ne'
    rw [SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff]
    refine ⟨z, ?_⟩
    rw [zsmul_eq_mul, ← hz, tau]
    field_simp
  · rw [AddSubgroup.zmultiples_le]
    exact lcm_rank_lower_bound G d hd k

theorem rankDenominator_of_strongAtiyahClassT (h : Statements.StrongAtiyahClassT.{u})
    {G : Type u} [Group G] (hG : ClassT G) (hd : CommonMultiple G d) :
    RankDenominator G d := by
  obtain ⟨c, hc, hcd⟩ := hd.exists_lcm
  apply RankDenominator.of_dvd _ hcd
  intro m n A
  obtain ⟨B, rfl⟩ := SylvesterRank.lift_matrix _ (toComplexHom_surjective G) A
  exact (h G hG c hc ⊤).1 m n B

theorem classT_isoClosed : IsoClosed ClassT.{u} := by
  intro G H _ _ e hG P hiso hf hu ht
  exact hiso G H e (hG P hiso hf hu ht)

theorem classT_unionClosed : UnionClosed ClassT.{u} := by
  intro G _ S hs hc hp P hiso hf hu ht
  exact hu G S hs hc fun H hH => hp H hH P hiso hf hu ht

theorem classT_treeClosed : TreeClosed ClassT.{u} := by
  intro G _ T hT P hiso hf hu ht
  exact ht G T fun x => hT x P hiso hf hu ht

theorem strongAtiyahClassT_iff_treeClosed :
    Statements.StrongAtiyahClassT.{u} ↔ ∀ d : ℕ, TreeClosed.{u}
      (fun G _ => ClassT G ∧ (CommonMultiple G d → RankDenominator G d)) := by
  constructor
  · intro h d G _ T hT
    have hg := classT_treeClosed G T fun x => (hT x).1
    exact ⟨hg, rankDenominator_of_strongAtiyahClassT h hg⟩
  intro ht G _ hG d hd k
  let P : GroupClass.{u} :=
    fun H _ => ClassT H ∧ (CommonMultiple H d → RankDenominator H d)
  have hi : IsoClosed P := by
    intro H K _ _ e h
    exact ⟨classT_isoClosed H K e h.1, fun hK => rankDenominator_isoClosed d H K e
      (h.2 (hK.comap e.toMonoidHom e.injective))⟩
  have hf (H : Type u) [Group H] (h : Finite H) : P H := by
    refine ⟨?_, rankDenominator_finite⟩
    intro Q _ hQ _ _
    exact hQ H h
  have hu : UnionClosed P := by
    intro H _ S hs hc hp
    refine ⟨classT_unionClosed H S hs hc fun K hK => (hp K hK).1, fun hh => ?_⟩
    exact rankDenominator_unionClosed d H S hs hc fun K hK =>
      (hp K hK).2 (hh.comap K.subtype K.subtype_injective)
  have hr := (hG P hi hf hu (ht d)).2 ⟨hd.1, hd.2.1⟩
  exact ⟨fun m n A => hr m n (A.map (toComplex k)), hr.rankGroup_eq hd k⟩

theorem rankDenominator_iff_incidence {G : Type u} [Group G] (T : TreeAction G) :
    RankDenominator G d ↔
      ∀ (ρ ε : Type u) (κ : Type) [Fintype ρ] [Fintype κ] [Fintype ε] (row : ρ → T.V)
        (loc : κ → T.V) (edge : ε → T.V × T.V) (M : Matrix ρ (κ ⊕ ε) (MonoidAlgebra ℂ G)),
        IsIncidence T row loc edge M → ∃ z : ℤ, (d : ℝ) * vnRank M = z := by
  constructor
  · intro h ρ ε κ _ _ _ row loc edge M _
    have he := vnRank_submatrix_equiv M (Fintype.equivFin ρ).symm
      (Fintype.equivFin (κ ⊕ ε)).symm
    rw [← he]
    exact h _ _ _
  · intro h m n A
    classical
    obtain ⟨o⟩ := T.isTree.connected.nonempty
    obtain ⟨z, hz⟩ := h _ _ _ _ _ _ _ (isIncidence_linearMatrix T o A)
    rw [vnRank_linearMatrix, mul_add] at hz
    refine ⟨z - (d : ℤ) * Fintype.card (LinearAux T o A), ?_⟩
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
    linarith

end B0194
