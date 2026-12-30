module

public import B0194.Rank.IntegralDouble

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace PPSubspace WreathProduct

universe u

variable {F G Q : Type u} [Group F] [Group G] [Group Q] {K : Subgroup G}
  {p : G →* Q} {i : F →* G} (hi : Function.Injective i)
  (hq : IntegralTransfersOver Q) (h : IntegralExtension p K) (hk : K ≤ i.range)
  {ι : Type u} [Fintype ι]

include hi hq h hk

theorem IntegralExtension.reflects (W : InvariantSubspace ι F) :
    PPClosure (induced hi W) → PPClosure W := by
  have ht := (hq _ _ _ (GroupDouble.integralExtension hk h)).2
  exact (ppClosure_induced_iff hi (doubleMap_injective i hi false)
    (doubleMap_injective i hi true) (doubleMap_agree i) (ht.approximation hi ι) W).mp

theorem IntegralExtension.selection (W : InvariantSubspace ι F) (t : ℝ) :
    selection (induced hi W) t = induced hi (selection W t) := by
  have := h.normal
  have hj : Function.Injective (sectionHom K) := SemidirectProduct.inr_injective
  refine selection_induced_of_extension hi hj ?_ ?_ W t
  · intro x hx
    obtain ⟨φ, hφ, hf, _, hn⟩ := separates_inclusion K i hk x hx
    exact ⟨φ, hφ, hf, hn⟩
  · exact IntegralExtension.reflects (i := (sectionHom K).comp i) (hj.comp hi) hq
      (WreathProduct.integralExtension h) (kernel_le K i hk)

theorem IntegralExtension.twistedSelection {d : ℕ}
    {π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ}
    (ht : Twists π) (hiπ : Twists (π.comp i))
    (W : InvariantSubspace (ι × Fin d) F) (t : ℝ) :
    (twistedSelection ht (induced hi W) t).1 = induced hi (twistedSelection hiπ W t).1 := by
  have := h.normal
  let j := sectionHom K
  let r := projection K
  have hj : Function.Injective j := SemidirectProduct.inr_injective
  have hh := WreathProduct.integralExtension h
  have ht' : Twists (π.comp r) := by
    apply (hq _ _ _ hh).2.twists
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
  have hx : PPClosure X := IntegralExtension.reflects ha hq hh (kernel_le K i hk) X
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
