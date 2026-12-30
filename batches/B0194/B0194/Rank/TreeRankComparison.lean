module

public import B0194.Rank.OrbitRankBound
public import B0194.Rank.VertexRankGroup

@[expose] public noncomputable section

namespace B0194.TreeAction

open InvariantSubspace Filter Topology

universe u

variable {G : Type u} [Group G] {T : TreeAction G}
  (hs : ∀ x y, T.graph.Adj x y → SelectionPreserved ((T.stab y).subgroupOf (T.stab x)))
  (p : SylvesterRank (MonoidAlgebra ℂ G)) (hp : ∀ v, AgreesOnSubgroup p (T.stab v))

include hs hp

theorem rankOf_le_of_incidence {ρ ε : Type u} {κ : Type} [Fintype ρ] [Fintype ε] [Fintype κ]
    {row : ρ → T.V} {loc : κ → T.V} {edge : ε → T.V × T.V}
    {M : Matrix ρ (κ ⊕ ε) (MonoidAlgebra ℂ G)} (hm : IsIncidence T row loc edge M) :
    p.rankOf M ≤ vnRank M := by
  let C := OrbitCoordinates.ofLabel G (T.position loc edge)
  let R := OrbitCoordinates.ofLabel G row
  have ha (a : C.A) : ∃ v, C.H a ≤ T.stab v := by
    obtain ⟨i, hi⟩ := OrbitCoordinates.ofLabel_representative (G := G) (T.position loc edge) a
    unfold OrbitCoordinates.H
    rw [show C.r a = _ from hi]
    rcases i with j | j
    · exact ⟨loc j, fun _ hg => Position.vertex.inj (T := T) hg⟩
    · exact ⟨(edge j).1, fun g hg => (fixes_endpoints (T := T) (hm.1 j) (g := g) hg).1⟩
  have hc (a : C.A) : AgreesOnSubgroup p (C.H a) := by
    obtain ⟨v, h⟩ := ha a
    exact (hp v).mono h
  have ho := hm.isIncidenceOperator
  obtain ⟨W, Y, h, he⟩ := ho.attainsMinimum C R
  have hu (t : ℝ) := C.rankOf_le_of_ppClosure R M p hc (fun b => hp (R.r b)) ho.respectsStabilizers
    (C.selectPP W t) (R.selectPP Y t)
    (fun a => PPSubspace.selection_mem (W a) t)
    (fun b => PPSubspace.selection_mem (Y b) t)
    (mapsTo_selection_of_incidence C R hs ho h t)
  rw [vnRank_eq_vnDim, opRange_eq_range, he]
  suffices p.rankOf M - Fintype.card (κ ⊕ ε) ≤ R.total Y - C.total W by linarith
  refine ge_of_tendsto ((R.average_total Y).sub (C.average_total W)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum := Finset.sum_le_sum (s := Finset.range n) fun k _ => hu ((k : ℝ) / n)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, nsmul_eq_mul] at hsum
  simp only [← sub_div]
  apply (le_div_iff₀ hn').mpr
  linarith

theorem rank_le_of_agreesOnSubgroup {m n : ℕ} (A : Mat (MonoidAlgebra ℂ G) m n) :
    p.rank A ≤ vnRank A := by
  classical
  obtain ⟨o⟩ := T.isTree.connected.nonempty
  have h := rankOf_le_of_incidence hs p hp (isIncidence_linearMatrix T o A)
  rw [vnRank_linearMatrix, linearMatrix, p.rankOf_schur _ _ _ _ _
    (linearChain_mul_inverse T o A) (linearChainInverse_mul T o A), linear_schur,
    p.rankOf_fin] at h
  exact le_of_add_le_add_right h

end B0194.TreeAction
