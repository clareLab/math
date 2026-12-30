module

public import B0194.Rank.SubfieldOrbitComparison
public import B0194.Rank.SubfieldIncidence
public import B0194.Rank.TreeRankComparison

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace MonoidAlgebra Filter Topology

universe u

variable {G : Type u} [Group G] {k : Subfield ℂ}

namespace OrbitCoordinates

variable {V V' : Type*} {ι ρ : Type u} [MulAction G V] [MulAction G V']
  {label : ι → V} {row : ρ → V'} (C : OrbitCoordinates G label) (R : OrbitCoordinates G row)
  [Fintype ι] [Fintype ρ] (M : Matrix ρ ι (MonoidAlgebra k G))
  (p : SylvesterRank (MonoidAlgebra k G))

theorem rankOf_le_of_ppClosureOver (hc : ∀ a, AgreesOver p (C.H a))
    (hr : ∀ b, AgreesOver p (R.H b))
    (hm : RespectsStabilizers label row (convolveCLM (M.map (toComplexHom k G))))
    (W : C.Family) (Y : R.Family)
    (hw : ∀ a, PPClosureOver k (W a)) (hy : ∀ b, PPClosureOver k (Y b))
    (h : C.MapsTo R (convolveCLM (M.map (toComplexHom k G))) W Y) :
    p.rankOf M ≤ Fintype.card ι - C.total W + R.total Y := by
  classical
  choose c ht using fun a b => C.relativeRank_orbitMatrixOver R M p a b
    (hr b) hm (W a) (Y b) (h a b)
  let r := ∑ t : C.A × R.A, (c t.1 t.2 : ℝ)
  let d := (Fintype.card C.A : ℝ) + Fintype.card R.A + 2 * r
  suffices ∀ ε : ℝ, 0 < ε →
      p.rankOf M ≤ Fintype.card ι - C.total W + R.total Y + d * ε by
    by_contra! h'
    let e := p.rankOf M - (Fintype.card ι - C.total W + R.total Y)
    have he : 0 < e := sub_pos.mpr h'
    have hd : 0 < d + 1 := by unfold d r; positivity
    have ha := this _ (div_pos he hd)
    have hb : (d + 1) * (e / (d + 1)) = e := by field_simp
    unfold e at *
    linarith [div_pos (sub_pos.mpr h') hd]
  intro ε hε
  choose X hx hdX using fun a => hw a ε hε
  choose Z hz hdZ using fun b => hy b ε hε
  unfold IsPPOver at hx hz
  choose α β instα instβ A B he using hx
  choose γ δ instγ instδ E D hf using hz
  let f (a) := mapDomainRingHom k (C.H a).subtype
  let l (b) := mapDomainRingHom k (R.H b).subtype
  let N := C.orbitMatrixOver R M
  have hu := p.rankOf_le_of_blocks
    (fun a => (A a).map (f a)) (fun a => (B a).map (f a))
    (fun b => (E b).map (l b)) (fun b => (D b).map (l b)) Finset.univ Prod.fst Prod.snd
    (fun t : C.A × R.A => N.submatrix (Sigma.mk t.2) (Sigma.mk t.1)) N
    (SylvesterRank.block_decomposition N)
  have hw' (a) : p.ppLength ((A a).map (f a)) ((B a).map (f a)) = dim (X a) := by
    rw [he]
    exact (hc a).ppLength _ _
  have hy' (b) : p.ppLength ((E b).map (l b)) ((D b).map (l b)) = dim (Z b) := by
    rw [hf]
    exact (hr b).ppLength _ _
  simp only [hw', hy', N, rankOf_orbitMatrixOver, Fintype.card_congr C.e] at hu
  refine hu.trans (le_trans (b := Fintype.card ι - C.total X + R.total Z + r * (ε + ε))
    (add_le_add le_rfl ?_) ?_)
  · unfold r
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun t _ => (ht t.1 t.2 (A t.1) (B t.1) (E t.2) (D t.2)).trans ?_
    rw [← he, ← hf, dimDist_comm dim (X t.1), dimDist_comm dim (Z t.2)]
    exact mul_le_mul_of_nonneg_left (add_le_add (hdX _).le (hdZ _).le) (by positivity)
  · have h1 := C.total_sub_le W X fun a => (hdX a).le
    have h2 := R.total_sub_le Z Y fun b => by rw [dimDist_comm]; exact (hdZ b).le
    unfold d
    linarith

end OrbitCoordinates

namespace TreeAction

variable {T : TreeAction G}
  (hs : ∀ x y, T.graph.Adj x y → SelectionPreservedOver k ((T.stab y).subgroupOf (T.stab x)))
  (p : SylvesterRank (MonoidAlgebra k G)) (hp : ∀ v, AgreesOver p (T.stab v))

include hs hp in
theorem rank_le_of_agreesOver {m n : ℕ} (A : Mat (MonoidAlgebra k G) m n) :
    p.rank A ≤ tau k A := by
  apply rank_le_of_incidence_over T p _ A
  intro ρ ε κ _ _ _ row loc edge M hm
  let C := OrbitCoordinates.ofLabel G (T.position loc edge)
  let R := OrbitCoordinates.ofLabel G row
  have hc (a : C.A) : AgreesOver p (C.H a) := by
    obtain ⟨i, hi⟩ := OrbitCoordinates.ofLabel_representative (G := G) (T.position loc edge) a
    unfold OrbitCoordinates.H
    rw [show C.r a = _ from hi]
    rcases i with j | j
    · exact (hp (loc j)).mono fun _ hg => Position.vertex.inj (T := T) hg
    exact (hp (edge j).1).mono fun g hg => (fixes_endpoints (T := T) (hm.1 j) (g := g) hg).1
  have ho := hm.isIncidenceOperator
  obtain ⟨W, Y, h, he⟩ := ho.attainsMinimum C R
  have hu (t : ℝ) : p.rankOf M ≤ Fintype.card (κ ⊕ ε) -
      C.total (C.selectOver k W t) + R.total (R.selectOver k Y t) := by
    refine C.rankOf_le_of_ppClosureOver R M p hc (fun b => hp (R.r b)) ho.respectsStabilizers
      _ _ (fun a => PPSubspaceOver.selection_mem k (W a) t)
      (fun b => PPSubspaceOver.selection_mem k (Y b) t)
      (C.mapsTo_selectOver R (OrbitCoordinates.coefficients_over M) ?_ h t)
    intro a b u hinc hn X s
    have hx := ho.incidentPosition_of_block C R a b u hn
    rcases inclusion_range_of_incidentPosition C R a b u hinc hx with ht | ⟨w, hw, ht⟩
    · exact PPSubspaceOver.selection_surjective (C.inclusion_injective a u hinc)
        (MonoidHom.range_eq_top.mp ht) k X s
    exact hs _ w hw _ _ (C.inclusion_injective a u hinc) ht _ X s
  rw [vnRank_eq_vnDim, opRange_eq_range, he]
  suffices p.rankOf M - Fintype.card (κ ⊕ ε) ≤ R.total Y - C.total W by linarith
  refine ge_of_tendsto ((R.average_total_over k Y).sub (C.average_total_over k W)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum := Finset.sum_le_sum (s := Finset.range n) fun j _ => hu ((j : ℝ) / n)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, nsmul_eq_mul] at hsum
  simp only [← sub_div]
  apply (le_div_iff₀ hn').mpr
  linarith

include hs in
theorem maximal_of_selection_over (hv : ∀ v, IsMaximalRank (tauFun k (T.stab v))) :
    IsMaximalRank (tauFun k G) := by
  intro q h m n A
  have ha (v) : AgreesOver q (T.stab v) :=
    hv v _ (dominates_subgroup q h (T.stab v))
  exact le_antisymm (rank_le_of_agreesOver hs q ha A) (h m n A)

end TreeAction

end B0194
