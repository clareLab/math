module

public import B0194.Analysis.IntegralStarRegularClosure
public import B0194.Rank.DiscreteRegularRing
public import B0194.Rank.StarRegularRank
public import B0194.Rank.StrongAtiyah

@[expose] public noncomputable section

namespace B0194.GroupVonNeumannAlgebra

universe u

variable {G : Type*} [Group G]

theorem rank_mem_of_starRegularClosure (k : Subfield ℂ) (hk : IsConjugationStable k)
    (m n : ℕ) (A : Mat (Unbounded G) m n)
    (ha : ∀ i j, A i j ∈ starRegularClosure (subfieldAlgebra G k).range) :
    (affiliatedRank G).rank A ∈ rankGroup k G := by
  let f := subfieldAlgebra G k
  refine starRegularRankGroup (Unbounded G) exists_inner_inverse
    (fun _ => eq_zero_of_sum_mul_star) (affiliatedRank G) (rankGroup k G) f.range
    ?_ ?_ m n A ha
  · rintro _ ⟨x, rfl⟩
    exact star_mem_subfieldAlgebra k hk x
  intro a b B hb
  choose C hc using fun i j => show ∃ z, f z = B i j from hb i j
  rw [show B = (Matrix.of C).map f from Matrix.ext fun i j => (hc i j).symm]
  exact AddSubgroup.subset_closure ⟨a, b, Matrix.of C,
    (affiliatedRank_groupAlgebra ((Matrix.of C).map (toComplexHom k G))).symm⟩

theorem regular_closure (T : Subring (Unbounded G)) (x : starRegularClosure T) :
    ∃ y : starRegularClosure T, x * y * x = x := by
  obtain ⟨B, hb, he⟩ := moorePenrose_mem_starRegularClosure exists_inner_inverse
    (fun _ => eq_zero_of_sum_mul_star) T (Matrix.of fun (_ _ : Fin 1) => x.val)
    (fun _ _ => x.property)
  refine ⟨⟨B 0 0, he 0 0⟩, Subtype.ext ?_⟩
  have hh : x.val * B 0 0 * x.val = x.val := by
    simpa [Matrix.mul_apply] using congrArg (fun M => M 0 0) hb.1
  exact hh

theorem isSemisimpleRing_of_rankGroup (k : Subfield ℂ) (hk : IsConjugationStable k)
    (d : ℕ) (hd : 0 < d) (h : ∀ a ∈ rankGroup k G, ∃ z : ℤ, (d : ℝ) * a = z) :
    IsSemisimpleRing (starRegularClosure (subfieldAlgebra G k).range) := by
  let S := starRegularClosure (subfieldAlgebra G k).range
  apply isSemisimpleRing_of_discrete (regular_closure _) ((affiliatedRank G).comap S.subtype)
    d hd
  · intro a ha
    exact Subtype.ext (congrArg (fun M => M 0 0)
      (affiliatedRank_faithful (Matrix.of fun (_ _ : Fin 1) => a.val) ha))
  intro a
  exact h _ (rank_mem_of_starRegularClosure k hk 1 1 (Matrix.of fun _ _ => a.val)
    (fun _ _ => a.property))

theorem semisimpleClassT : Statements.SemisimpleClassT.{u} := by
  intro G _ ht d hd
  refine ⟨Unbounded G, inferInstance, inferInstance, groupAlgebra G, affiliatedRank G,
    isAffiliatedRing G, groupAlgebra_injective, fun _ _ => affiliatedRank_groupAlgebra,
    fun k hk => ?_⟩
  have h (a : ℝ) (ha : a ∈ rankGroup k G) : ∃ z : ℤ, (d : ℝ) * a = z := by
    rw [(strongAtiyahClassT G ht d hd k).2, AddSubgroup.mem_zmultiples_iff] at ha
    obtain ⟨z, hz⟩ := ha
    have hp : (d : ℝ) ≠ 0 := by exact_mod_cast hd.1.ne'
    refine ⟨z, ?_⟩
    rw [← hz, zsmul_eq_mul]
    field_simp
  have hs := isSemisimpleRing_of_rankGroup k hk d hd.1 h
  let S := starRegularClosure (subfieldAlgebra G k).range
  have hI : ∀ I : Submodule S S, ∃ J : Submodule S S, IsCompl I J := by
    have : ComplementedLattice (Submodule S S) := (isSemisimpleModule_iff S S).mp hs
    exact fun I => exists_isCompl I
  exact ⟨hI,
    fun m n A ha => h _ (rank_mem_of_starRegularClosure k hk m n A ha)⟩

end B0194.GroupVonNeumannAlgebra
