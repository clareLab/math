module

public import B0190.Pictures.DipoleFrontiers
public import B0190.Pictures.InverseTransitions

@[expose] public section

namespace B0190.Statements.Diagram.DeletionSites

noncomputable section

open scoped Classical
open CutStep FiniteReadings B0062

variable {α k : Type*} [Field k] {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a : List α} {V : Type} [Fintype V] {M N D : ℕ}
  {E : Finset (Diagram P G a a)} {A : RuleModel P V N M}
  {hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []}
  (R : FiniteReadings E A 1 hn D) {Δ Γ : E}
  {S T U : Finset (Fin Δ.val.cells)} {i j : Fin Δ.val.cells}
  (e : DeletionSites Δ.val Γ.val i j) (h : Δ.val.CutStep S i T) (g : Δ.val.CutStep T j U)

theorem passage_pair {x y z : Fin D} (hu : R.Passage h x y) (hv : R.Passage g y z) :
    x = R.changeCut Δ Δ (e.reconnect h g) z := by
  obtain ⟨hu, hs, hc⟩ := hu
  obtain ⟨hv, ht, hd⟩ := hv
  have hf : factorIndex E Δ (N := N) i = factorIndex E Δ j := by
    funext t
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e.inverse).symm) rfl
  have hh := hu.cancel hv e.inverse hf (fun r s he =>
    congrArg ((R.cuts Δ).state T y).1.1 (e.middle_site h g r s he))
  refine (reindexEdges_eq _ _ _ _ _).mpr ⟨?_, hh.1.symm, hc.trans hd⟩
  intro w
  obtain ⟨r | r, rfl⟩ := (h.inputs h.ready).surjective w
  · rw [e.reconnect_input]
    exact hh.2 _ _ rfl
  · change _ = ((R.cuts Δ).state U z).1.1 (e.reconnect h g (h.remaining r))
    rw [e.reconnect_remaining]
    have he : h.retained r = g.remaining (e.bypass h g r) := Subtype.ext rfl
    exact (hs r).trans ((congrArg ((R.cuts Δ).state T y).1.1 he).trans (ht _))

theorem pair_distance [Nonempty V] [NeZero N] :
    rankDistance ((pmatHom k).toHomUnits ((R.cuts Δ).perm S i) *
        (pmatHom k).toHomUnits ((R.cuts Δ).perm T j))
      ((pmatHom k).toHomUnits (R.changeCut Δ Δ (e.reconnect h g))) ≤
        2 * (1 / (M + 1 : ℝ) * D) := by
  let C := R.cuts Δ
  let σ := C.perm S i
  let τ := C.perm T j
  let π := R.changeCut Δ Δ (e.reconnect h g)
  have he : hammingDist π (σ * τ) ≤ (C.forbidden h).card + (C.forbidden g).card := by
    rw [hammingDist_inverse]
    refine le_trans (Finset.card_le_card ?_) ((Finset.card_union_le
      (C.forbidden h) ((C.forbidden g).image σ)).trans
        (Nat.add_le_add_left Finset.card_image_le _))
    intro x hx
    by_contra ht
    have hh : x ∉ C.forbidden h := fun hu => ht (Finset.mem_union_left _ hu)
    have hg : σ⁻¹ x ∉ C.forbidden g := fun hu => ht (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨_, hu, σ.apply_symm_apply x⟩))
    apply (Finset.mem_filter.mp hx).2
    rw [mul_inv_rev, Equiv.Perm.mul_apply]
    exact π.symm_apply_eq.mpr (passage_pair (Δ := Δ) (Γ := Γ) R e h g
      (R.passage h hh) (R.passage g hg))
  rw [← map_mul, rankDistance]
  refine le_trans (Nat.cast_le.mpr ((rank_pmat_sub_le (k := k) π (σ * τ)).trans he)) ?_
  rw [div_mul_eq_mul_div, one_mul, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  have he' : ((C.forbidden h).card + (C.forbidden g).card) * (M + 1) = 2 * D := by
    rw [add_mul, C.card_forbidden h (R.common Δ S), C.card_forbidden g (R.common Δ T), two_mul]
  exact_mod_cast he'.le

end

end B0190.Statements.Diagram.DeletionSites
