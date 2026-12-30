module

public import B0194.Rank.RestrictionInduction
public import B0194.Rank.TreeSelection

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace
open scoped Classical

universe u

variable {G H ι : Type u} [Group G] [Group H] [Fintype ι]

theorem exists_coset_extension_matrix {J : Subgroup H} (c : H ⧸ J → H)
    (hc : ∀ x, ((c x : H) : H ⧸ J) = x) (P : Finset (H ⧸ J)) (hp : ∀ x, x ∈ P) :
    ∃ M : Matrix ι (P × ι) (MonoidAlgebra ℂ H), ∀ u,
      convolveCLM M (homExtend J.subtype_injective (P × ι) u) = cosetExtend c hc P ι u := by
  let M : Matrix ι (P × ι) (MonoidAlgebra ℂ H) :=
    fun j q => if j = q.2 then MonoidAlgebra.single (c q.1) 1 else 0
  refine ⟨M, fun u => lp.ext (funext fun p => ?_)⟩
  obtain ⟨j, g⟩ := p
  change (convolveCLM M (subgroupExtend J (P × ι) u) : ι × H → ℂ) (j, g) = _
  rw [convolveCLM_apply, convolve_eq_sum_lmul, Fintype.sum_prod_type]
  simp only [M, lmul_ite_single, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single (⟨(g : H ⧸ J), hp _⟩ : P),
    cosetExtend_apply_of_mem c hc P ι u j g (hp _) rfl,
    subgroupExtend_apply_of_mem u _ (inv_section_mul_mem c hc rfl)]
  · intro x _ hx
    refine subgroupExtend_apply_of_not_mem J u _ fun hm => hx (Subtype.ext ?_)
    have h1 : ((c x.1 * ((c x.1)⁻¹ * g) : H) : H ⧸ J) = x.1 :=
      section_mul_mk c hc x.1 ⟨_, hm⟩
    rw [mul_inv_cancel_left] at h1
    exact h1.symm
  · exact fun h => absurd (Finset.mem_univ _) h

theorem reflects_ppClosure_of_finiteIndex (L : Subgroup G) [L.FiniteIndex]
    (hl : SelectionInduction L) {i : H →* G} (hi : Function.Injective i)
    (X : InvariantSubspace ι H) (hx : PPClosure (induced hi X)) : PPClosure X := by
  let J := L.comap i
  let := J.fintypeQuotientOfFiniteIndex
  obtain ⟨c, hc⟩ : ∃ c : H ⧸ J → H, ∀ x, ((c x : H) : H ⧸ J) = x :=
    ⟨fun x => x.out, QuotientGroup.out_eq'⟩
  let P : Finset (H ⧸ J) := Finset.univ
  have hp (x) : x ∈ P := Finset.mem_univ _
  obtain ⟨M, hm⟩ := exists_coset_extension_matrix (ι := ι) c hc P hp
  let Y := comapInv (convolveCLM M) (convolveCLM_commutes M) X
  have he : restrictedSpace J.subtype_injective Y = cosetSpace c hc P hp X := by
    apply Subtype.ext
    ext x
    change convolveCLM M (homExtend J.subtype_injective (P × ι) x) ∈ X.1 ↔
      cosetExtend c hc P ι x ∈ X.1
    rw [hm]
  apply (ppClosure_cosetSpace_iff c hc P hp X).mp
  rw [← he]
  apply hl.reflects (comapInclusion_injective hi L)
  rw [← restrictedSpace_induced]
  apply PPClosure.restrict
  unfold Y
  rw [induced_comapInv]
  exact hx.comap _

end B0194
