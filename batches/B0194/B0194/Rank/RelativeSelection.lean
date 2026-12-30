module

public import B0194.Rank.RelativeDouble
public import B0194.Rank.RelativeWreath

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace MonoidAlgebra PPSubspace WreathProduct

universe u v

variable {F G Q : Type u} [Group F] [Group G] [Group Q] {K : Subgroup G}
  {p : G →* Q} {i : F →* G} (hi : Function.Injective i)

section

variable (ht : RankTransfer (K.map (doubleMap i false)))

include hi ht

theorem RankTransfer.approximation_fin (κ : Type) [Fintype κ] :
    ApproximatesStackedRank hi (doubleMap i false) (doubleMap i true) κ := by
  obtain ⟨r, ha, hgreat, hr⟩ := exists_greatest_doubleRank (k := ℂ) i (vnRankSylvester F)
    (vnRankSylvester G) (fun _ _ A => vnRank_map_hom hi A)
  have he := ht.rank_eq r (hgreat (vnRankSylvester (GroupDouble i))
    (fun j _ _ X => vnRank_map_hom (doubleMap_injective i hi j) X))
    (AgreesOnSubgroup.of_injective (doubleMap_injective i hi false) (ha false)
      (by rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩))
  intro ι μ _ _ A B ε hε
  obtain ⟨Y, hy, hl⟩ := triangularSubring.exists_cost_lt hi A B ε hε
  refine ⟨Y, hy, ?_⟩
  let M := stackedMatrix (doubleMap i false) (doubleMap i true) A B
  have hh : r.rankOf M = (triangularSubring.groupSystem i).value
      (triangularSubring.groupIncidence A B i) := hr ι κ μ A B
  have hx : r.rankOf M = vnRank M := by
    rw [SylvesterRank.rankOf, he]
    exact vnRank_submatrix_equiv _ _ _
  rw [← hh, hx] at hl
  exact hl

theorem RankTransfer.approximation (κ : Type v) [Fintype κ] :
    ApproximatesStackedRank hi (doubleMap i false) (doubleMap i true) κ := by
  intro ι μ _ _ A B ε hε
  let a := (Fintype.equivFin ι).symm
  let b := (Fintype.equivFin κ).symm
  let c := (Fintype.equivFin μ).symm
  obtain ⟨Y, hy, hl⟩ := ht.approximation_fin hi _ _ _
    (A.submatrix a b) (B.submatrix a c) ε hε
  obtain ⟨α, β, _, _, C, D, rfl⟩ := hy
  let d : ULift.{v} α ≃ α := Equiv.ulift
  let e : ULift.{v} β ≃ β := Equiv.ulift
  refine ⟨_, isPP_projectedKernel (C.submatrix d b.symm) (D.submatrix d e), ?_⟩
  have he := incidenceCost_reindex hi (A.submatrix a b) (B.submatrix a c)
    C D a.symm b.symm c.symm d e
  simp only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] at he
  rw [he]
  have hs : stackedMatrix (doubleMap i false) (doubleMap i true)
      (A.submatrix a b) (B.submatrix a c) =
      (stackedMatrix (doubleMap i false) (doubleMap i true) A B).submatrix
        (Equiv.sumCongr a a) (Equiv.sumCongr b (Equiv.sumCongr c c)) := by
    ext (j | j) (k | (k | k)) <;> rfl
  rwa [hs, vnRank_submatrix_equiv] at hl

end

variable (hq : TransfersOver Q) (h : RelativeExtension p K) (hk : K ≤ i.range)
  {ι : Type u} [Fintype ι]

include hi hq h hk

theorem RelativeExtension.reflects (W : InvariantSubspace ι F) :
    PPClosure (induced hi W) → PPClosure W := by
  have ht := hq _ _ _ (GroupDouble.relativeExtension hk h)
  exact (ppClosure_induced_iff hi (doubleMap_injective i hi false)
    (doubleMap_injective i hi true) (doubleMap_agree i) (ht.approximation hi ι) W).mp

theorem RelativeExtension.selection (W : InvariantSubspace ι F) (t : ℝ) :
    selection (induced hi W) t = induced hi (selection W t) := by
  have := h.normal
  have hj : Function.Injective (sectionHom K) := SemidirectProduct.inr_injective
  refine selection_induced_of_extension hi hj ?_ ?_ W t
  · intro x hx
    obtain ⟨φ, hφ, hf, _, hn⟩ := separates_inclusion K i hk x hx
    exact ⟨φ, hφ, hf, hn⟩
  · exact RelativeExtension.reflects (i := (sectionHom K).comp i) (hj.comp hi) hq
      (WreathProduct.relativeExtension h) (kernel_le K i hk)

theorem RelativeExtension.twistedSelection {d : ℕ}
    {π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ}
    (ht : Twists π) (hiπ : Twists (π.comp i))
    (W : InvariantSubspace (ι × Fin d) F) (t : ℝ) :
    (twistedSelection ht (induced hi W) t).1 = induced hi (twistedSelection hiπ W t).1 := by
  have := h.normal
  let j := sectionHom K
  let r := projection K
  have hj : Function.Injective j := SemidirectProduct.inr_injective
  have hh := WreathProduct.relativeExtension h
  have ht' : Twists (π.comp r) := by
    apply (hq _ _ _ hh).twists
    apply Twists.comp_injective π (i := r.comp (quotient K).ker.subtype) ht
    intro x y he
    exact Subtype.ext (SemidirectProduct.ext
      (((mem_kernel K x.val).mp x.property).1.trans
        ((mem_kernel K y.val).mp y.property).1.symm) he)
  let a := j.comp i
  have ha : Function.Injective a := hj.comp hi
  let Y := PPSubspace.twistedSelection ht' (induced ha W) t
  let X := restrictedSpace ha Y.1
  have he : induced ha X = Y.1 := by
    refine induced_restrictedSpace ha Y.1 ?_
    intro b c x hx
    obtain ⟨φ, hφ, hf, hr, hn⟩ := separates_inclusion K i hk x hx
    have hu : induced hφ Y.1 = Y.1 :=
      twistedSelection_fixed ha ht' W t hφ hf (MonoidHom.ext fun y => congrArg π (hr y))
    rw [← hu, starProjection_induced_single, homExtend_apply_of_not_mem hφ _ _ hn]
  have hx : PPClosure X := RelativeExtension.reflects ha hq hh (kernel_le K i hk) X
    (by rw [he]; exact Y.2)
  have hz := twistedSelection_of_induced ha ht' hiπ W t ⟨X, hx⟩ he
  erw [hz]
  refine congrArg Subtype.val
    (twistedSelection_of_induced hj ht' ht (induced hi W) t
      ⟨induced hi X, hx.induce hi⟩ ?_)
  change induced hj (induced hi X) = _
  rw [induced_induced, induced_induced]
  exact he

end B0194
