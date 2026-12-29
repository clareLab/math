module

public import B0184.Lists.Conditioning
public import B0184.Lists.Choice

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

theorem separate_flags {m : ℕ} (hm : 0 < m) (g : PositionLists m)
    {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    ∃ r : Extension (atMostOneErasure ε m),
      errorShare ε m * (g.deficit - (1 + 4 * log 2)) ≤ r.ingletonDeficit := by
  have ha := PositionLists.errorShare_mem hm h0 h1
  let p := √(errorShare ε m)
  have he : p ^ 2 = errorShare ε m := Real.sq_sqrt ha.1.le
  have hp : 0 < p := Real.sqrt_pos.2 ha.1
  have hp' : p < 1 := by nlinarith [ha.2]
  have hw := g.isLaw_flagWeight (p := p) ⟨hp.le, hp'.le⟩
  let r : Extension (atMostOneErasure ε m) :=
    { Ω := g.Sample
      μ := g.flagWeight p
      isLaw := hw
      X := g.u
      Y := fun w => complement (g.v w)
      C := g.firstRecord
      D := g.secondRecord
      marginal := g.law_conditional hm h0 h1 he ⟨hp.le, hp'.le⟩ }
  refine ⟨r, ?_⟩
  have hc : Function.Injective (complement (m := m)) := by
    intro x y h
    funext i
    exact Bool.not_injective (congrFun h i)
  have e := mutualInfo_comp (φ := id) hw.1 g.u g.v Function.injective_id hc
  have e' := costTOf_comp_source (φ := id) hw.1 g.u g.v g.firstRecord g.secondRecord
    Function.injective_id hc
  change _ ≤ mutualInfo (g.flagWeight p) (fun w => id (g.u w)) (fun w => complement (g.v w)) -
    costTOf (g.flagWeight p) (fun w => id (g.u w)) (fun w => complement (g.v w))
      g.firstRecord g.secondRecord
  rw [e, e', ← he]
  exact g.deficit_flags hm hp hp'

theorem position_list_bounds : Statements.PositionListBounds := by
  intro m hm
  refine ⟨fun g => ⟨isLaw_parityWeight g false, isLaw_parityWeight g true,
    parityDeficit_uniform g hm, parityDeficit_directed g hm, fun ε h0 h1 =>
    ⟨oneErasure_bound g ε h0 h1 hm, ?_, ?_⟩⟩,
    fun _ _ hs hb h => exists_sphereLists hm hs hb h, exists_sphereLists_sqrt hm⟩
  · refine ⟨oneErasureBlock g ε h0.le h1.le hm, le_trans ?_
      (oneErasureBlock_deficit g ε h0.le h1.le hm)⟩
    have : 0 ≤ oneErasureProb ε m := by
      unfold oneErasureProb
      have := sub_nonneg.mpr h1.le
      positivity
    exact sub_le_sub (mul_le_mul_of_nonneg_left (parityDeficit_directed g hm) this) le_rfl
  obtain ⟨r, hr⟩ := separate_flags hm g h0 h1
  refine ⟨r, le_trans ?_ hr⟩
  apply mul_le_mul_of_nonneg_left _ (PositionLists.errorShare_mem hm h0 h1).1.le
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

end B0184
