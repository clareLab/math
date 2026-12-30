module

public import B0194.Rank.NormalCosets
public import B0194.Rank.MaximizerDimension
public import B0194.Rank.FiniteSubgroupSelection

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace PPSubspace Matrix
open scoped Classical

universe u

variable {G : Type u} [Group G] {H : Subgroup G} {ι κ μ : Type u}
  [Fintype ι] [Fintype κ] [Fintype μ]

theorem exists_small_boundary (hh : IsCoamenable H) (S : Finset G) (m : ℕ)
    {ε : ℝ} (hε : 0 < ε) : ∃ P : Finset (G ⧸ H), P.Nonempty ∧
      (m : ℝ) * (cosetBoundary H S P).card ≤ P.card * ε := by
  let η := ε / (m * S.card + 1)
  have he : (0 : ℝ) < m * S.card + 1 := by positivity
  have hη : 0 < η := div_pos hε he
  obtain ⟨P, hp, hs⟩ := hh S η hη
  refine ⟨P, hp, ?_⟩
  have hb : ((cosetBoundary H S P).card : ℝ) ≤
      ∑ s ∈ S, ((symmDiff (P.image (s • ·)) P).card : ℝ) := by
    exact_mod_cast card_cosetBoundary_le S P
  have ha := hb.trans (Finset.sum_le_sum hs)
  rw [Finset.sum_const, nsmul_eq_mul] at ha
  have ht : η * (m * S.card + 1) = ε := div_mul_cancel₀ _ he.ne'
  have hu : (m : ℝ) * S.card * η ≤ ε := by linarith
  linarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg P.card)]

variable [H.Normal] (W : InvariantSubspace κ H) {t : ℝ}

theorem objective_cosetSection (c : G ⧸ H → G) (hc : ∀ x, ((c x : G) : G ⧸ H) = x)
    (P : Finset (G ⧸ H)) (X : InvariantSubspace κ G)
    {Y : InvariantSubspace (P × κ) H} (hy : PPClosure Y)
    (h : Y ≤ cosetSection c hc P X) (ht : 0 ≤ t) :
    P.card * (dim (induced H.subtype_injective W ⊓ X) - t * dim X) ≤
      P.card * (dim (W ⊓ selection W t) - t * dim (selection W t)) +
        (P.card * dim X - dim Y) := by
  let V := induced H.subtype_injective W
  let U := cosetSection c hc P V
  have hs := objective_le (cosetSection c hc P (induced H.subtype_injective W)) t hy
  rw [selection_cosetSection, ← cosetSection_inf, ← induced_inf, dim_cosetSection_induced,
    dim_cosetSection_induced] at hs
  have ha : U ⊔ Y ≤ cosetSection c hc P (V ⊔ X) :=
    sup_le (cosetSection_mono c hc P le_sup_left) (h.trans (cosetSection_mono c hc P le_sup_right))
  have hb := (isDimension.mono ha).trans (dim_cosetSection_le c hc P (V ⊔ X))
  have hm := isDimension.modular U Y
  have hn := congrArg ((P.card : ℝ) * ·) (isDimension.modular V X)
  have hu : dim U = P.card * dim W := dim_cosetSection_induced c hc P W
  have hv : dim V = dim W := dim_induced _ _
  have hx := mul_le_mul_of_nonneg_left ((isDimension.mono h).trans
    (dim_cosetSection_le c hc P X)) ht
  change dim (U ⊓ Y) - _ ≤ _ at hs
  change P.card * (dim (V ⊓ X) - _) ≤ _
  rw [hv] at hn
  linarith

theorem objective_induced_of_isPP (hh : IsCoamenable H) (ht : 0 ≤ t)
    {X : InvariantSubspace κ G} (hx : IsPP X) :
    dim (induced H.subtype_injective W ⊓ X) - t * dim X ≤
      dim (W ⊓ selection W t) - t * dim (selection W t) := by
  obtain ⟨α, β, _, _, A, B, rfl⟩ := hx
  let S := Finset.univ.biUnion fun p : α × (κ ⊕ β) => (fromCols A B p.1 p.2).coeff.support
  have hs : ∀ i j, ∀ g ∈ (fromCols A B i j).coeff.support, g ∈ S :=
    fun i j _ hg => Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, hg⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨P, hp, he⟩ := exists_small_boundary hh S (Fintype.card α) hε
  obtain ⟨c, hc⟩ : ∃ c : G ⧸ H → G, ∀ x, ((c x : G) : G ⧸ H) = x :=
    ⟨fun x => x.out, QuotientGroup.out_eq'⟩
  obtain ⟨hy, hy'⟩ := compressed_projectedKernel c hc P S A B hs
  have hu := objective_cosetSection W c hc P _ (isPP_projectedKernel _ _).closure hy ht
  have hn : (0 : ℝ) < P.card := by exact_mod_cast hp.card_pos
  exact le_of_mul_le_mul_left (by linarith) hn

theorem objective_induced_of_coamenable (hh : IsCoamenable H) (ht : 0 ≤ t)
    {X : InvariantSubspace κ G} (hx : PPClosure X) :
    dim (induced H.subtype_injective W ⊓ X) - t * dim X ≤
      dim (W ⊓ selection W t) - t * dim (selection W t) := by
  let V := induced H.subtype_injective W
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hp : 0 < t + 1 := by positivity
  obtain ⟨Y, hy, hxy⟩ := hx _ (div_pos hε hp)
  have ha := (isDimension.sub_le_dimDist (V ⊓ X) (V ⊓ Y)).trans
    (isDimension.dimDist_inf_le V X Y)
  have hb := isDimension.sub_le_dimDist Y X
  rw [dimDist_comm] at hb
  have he := (lt_div_iff₀ hp).mp hxy
  have hu := objective_induced_of_isPP W hh ht hy
  change dim (V ⊓ Y) - _ ≤ _ at hu
  change dim (V ⊓ X) - _ ≤ _
  linarith [mul_le_mul_of_nonneg_left hb ht]

theorem objective_induced_eq (hh : IsCoamenable H) (s : ℝ) :
    let V := induced H.subtype_injective W
    objective length (overlap V) s ((selectionProblem V).greatestMaximizer s) =
      objective length (overlap W) s ((selectionProblem W).greatestMaximizer s) := by
  intro V
  change dim (V ⊓ selection V s) - s * dim (selection V s) =
    dim (W ⊓ selection W s) - s * dim (selection W s)
  rcases le_total s 0 with hs | hs
  · unfold V
    rw [selection_nonpos _ hs, selection_nonpos _ hs, inf_top_eq, inf_top_eq,
      dim_induced, ← induced_top H.subtype_injective, dim_induced]
  refine le_antisymm (objective_induced_of_coamenable W hh hs (selection_mem _ _)) ?_
  have hl := objective_le (induced H.subtype_injective W) s
    ((selection_mem W s).induce H.subtype_injective)
  rwa [← induced_inf, dim_induced, dim_induced] at hl

theorem selection_subgroup_coamenable (hh : IsCoamenable H) (s : ℝ) :
    selection (induced H.subtype_injective W) s =
      induced H.subtype_injective (selection W s) := by
  let V := induced H.subtype_injective W
  have he := objective_induced_eq W hh
  symm
  apply eq_of_le_of_dim_le
  · apply le_selection _ _ ((selection_mem _ _).induce _)
    rw [← induced_inf, dim_induced, dim_induced]
    exact (he s).le
  · rw [dim_induced]
    exact (selectionProblem V).dim_greatestMaximizer_le (selectionProblem W) s he

theorem ppClosure_induced_coamenable (hh : IsCoamenable H) :
    PPClosure (induced H.subtype_injective W) ↔ PPClosure W := by
  refine ⟨fun h => ?_, fun h => h.induce _⟩
  have he := selection_subgroup_coamenable W hh 1
  rw [selection_self_one h] at he
  rw [induced_injective H.subtype_injective he]
  exact selection_mem _ _

theorem selection_induced_coamenable {K : Type u} [Group K] {i : K →* G}
    (hi : Function.Injective i) [i.range.Normal] (hh : IsCoamenable i.range)
    (X : InvariantSubspace κ K) (s : ℝ) :
    selection (induced hi X) s = induced hi (selection X s) := by
  let e : K ≃* i.range :=
    MulEquiv.ofBijective i.rangeRestrict
      ⟨fun _ _ h => hi (congrArg Subtype.val h), i.rangeRestrict_surjective⟩
  have he (Y : InvariantSubspace κ K) : induced hi Y =
      induced i.range.subtype_injective (induced (φ := e.toMonoidHom) e.injective Y) := by
    exact (induced_induced (φ := e.toMonoidHom) (ψ := i.range.subtype)
      e.injective i.range.subtype_injective Y).symm
  rw [he X, he (selection X s), selection_subgroup_coamenable _ hh, selection_equiv]

end B0194
