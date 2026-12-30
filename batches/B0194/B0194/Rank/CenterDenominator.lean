module

public import B0194.Rank.ScalarTrace
public import B0194.Rank.ClassTRanks

@[expose] public noncomputable section

namespace B0194

open ContinuousLinearMap InvariantSubspace
open scoped InnerProductSpace InnerProduct Classical

universe u

variable {G : Type*} [Group G] {k : Subfield ℂ}

theorem vnRank_idempotent (p : MonoidAlgebra ℂ G) (hp : p * p = p)
    (hs : ∀ g, p.coeff g⁻¹ = star (p.coeff g)) :
    (vnRank (fun _ _ => p : Mat (MonoidAlgebra ℂ G) 1 1) : ℂ) = p.coeff 1 := by
  let A : Mat (MonoidAlgebra ℂ G) 1 1 := fun _ _ => p
  let T := convolveCLM A
  let x : L2 (Fin 1 × G) := lp.single 2 (0, 1) (1 : ℂ)
  have he : T ∘L T = T := by
    have hh : A * A = A := by
      refine Matrix.ext fun i j => ?_
      rw [Matrix.mul_apply, Fin.sum_univ_one]
      exact hp
    exact (convolveCLM_mul A A).symm.trans (congrArg convolveCLM hh)
  have ht : (T†) x = T x := by
    refine lp.ext (funext fun ⟨i, g⟩ => ?_)
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [← inner_single_one_left (inst := inferInstance), adjoint_inner_right, ← inner_conj_symm]
    unfold x T
    rw [inner_single_one_left, apply_single_translate (convolveCLM_commutes A),
      convolveCLM_single_one, convolveCLM_single_one]
    change star (p.coeff g⁻¹) = p.coeff g
    rw [hs, star_star]
  have hid : (T†) (T x) = T x := by
    have h : (T†) ∘L (T†) = T† := by rw [← adjoint_comp, he]
    calc
      _ = (T†) ((T†) x) := congrArg _ ht.symm
      _ = (T†) x := DFunLike.congr_fun h x
      _ = _ := ht
  have hx : T.range.topologicalClosure.starProjection x = T x := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact Submodule.le_topologicalClosure _ ⟨x, rfl⟩
    · have h : x - T x ∈ T.range.topologicalClosureᗮ := by
        rw [orthogonal_topologicalClosure]
        intro y hy
        obtain ⟨z, rfl⟩ := hy
        change ⟪T z, x - T x⟫_ℂ = 0
        rw [← adjoint_inner_right, map_sub, ht, hid, sub_self, inner_zero_right]
      exact fun _ hw => Submodule.inner_left_of_mem_orthogonal hw h
  change (vnRank A : ℂ) = _
  rw [← centerRank_one, centerRank, centerDimension, Fin.sum_univ_one, centerTrace_one]
  have hh : (component 0 (T.range.topologicalClosure.starProjection x) : G → ℂ) 1 =
      p.coeff 1 := by
    rw [hx]
    exact convolveCLM_single_one A 0 0 1
  convert hh using 1
  unfold T x
  apply congrArg (fun z : L2 (Fin 1 × G) =>
    (component 0 ((convolveCLM A).range.topologicalClosure.starProjection z) : G → ℂ) 1)
  congr!

theorem centerTraceGroup_le {x : L2 G} (h : x ∈ centerTraceGroup k G) :
    ((x : G → ℂ) 1).re ∈ finiteOrderGroup G := by
  let e : L2 G →+ ℝ :=
    { toFun := fun v => ((v : G → ℂ) 1).re
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  suffices centerTraceGroup k G ≤ (finiteOrderGroup G).comap e from this h
  rw [centerTraceGroup, AddSubgroup.closure_le]
  rintro _ ⟨H, p, hH, hs, hp, ha, rfl⟩
  change ((centerTrace (vectorOf (toComplex k p)) : G → ℂ) 1).re ∈ finiteOrderGroup G
  rw [centerTrace_one, vectorOf_apply]
  have hid : toComplex k p * toComplex k p = toComplex k p :=
    (map_mul (toComplexHom k G) p p).symm.trans (congrArg (toComplex k) hp)
  have he (g : G) : (toComplex k p).coeff g⁻¹ = star ((toComplex k p).coeff g) := by
    rw [coeff_toComplex, coeff_toComplex, ha]
  rw [← vnRank_idempotent _ hid he, Complex.ofReal_re]
  obtain ⟨q, hq⟩ := exists_subgroup_entry H p hs
  have ht := congrArg (toComplex k) hq
  rw [toComplex_mapDomain] at ht
  let A : Mat (MonoidAlgebra ℂ H) 1 1 := fun _ _ => toComplex k q
  have hm : (fun _ _ => toComplex k p : Mat (MonoidAlgebra ℂ G) 1 1) =
      A.map (MonoidAlgebra.mapDomain ((↑) : H → G)) := Matrix.ext fun _ _ => ht.symm
  rw [hm, vnRank_map_subtype, ← dim_closedRange]
  exact dim_mem_finiteOrderGroup H _

theorem CenterValuedAtiyah.rankGroup_eq (h : CenterValuedAtiyah k G) :
    rankGroup k G = finiteOrderGroup G := by
  refine le_antisymm ?_ (finiteOrderGroup_le_rankGroup _)
  rw [rankGroup, AddSubgroup.closure_le]
  rintro _ ⟨m, n, A, rfl⟩
  have he := centerTraceGroup_le ((centerValuedAtiyah_iff k).mp h m n A)
  rwa [centerRank_one, Complex.ofReal_re] at he

theorem centerValuedAtiyah_iff_of_infinite_conjugacy_classes
    (h : HasInfiniteConjugacyClasses G) :
    CenterValuedAtiyah k G ↔ rankGroup k G = finiteOrderGroup G :=
  ⟨fun ha => ha.rankGroup_eq, centerValuedAtiyah_of_infinite_conjugacy_classes h⟩

theorem strongAtiyahClassT_of_centerValuedAtiyahClassT
    (h : Statements.CenterValuedAtiyahClassT.{u}) : Statements.StrongAtiyahClassT.{u} := by
  intro G _ ht d hd k
  have hc := h G ht d hd ⊤ (fun _ _ => trivial)
  have he := hc.rankGroup_eq.trans (finiteOrderGroup_eq_zmultiples hd)
  have hr : RankDenominator G d := by
    intro m n A
    obtain ⟨B, rfl⟩ := SylvesterRank.lift_matrix _ (toComplexHom_surjective G) A
    exact tau_integral_of_rankGroup_eq _ hd he B
  exact ⟨fun m n A => hr m n (A.map (toComplex k)), hr.rankGroup_eq hd k⟩

end B0194
