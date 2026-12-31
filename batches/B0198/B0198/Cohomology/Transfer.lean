module

public import B0198.Cohomology.Defs
import Mathlib.Tactic.Abel

public section

namespace B0198.Cohomology

open Filter

variable {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup M] [DistribMulAction G M]

theorem transfer : Statements.Transfer := by
  classical
  intro G M _ _ _ _ _ H _ ho c hc hs
  obtain ⟨b, hb, db⟩ := hs
  let := H.fintypeQuotientOfFiniteIndex
  have : DiscreteTopology (G ⧸ H) := QuotientGroup.discreteTopology ho
  let r : G ⧸ H → G := Quotient.out
  have hr (i : G ⧸ H) : (r i : G ⧸ H) = i := Quotient.out_eq' i
  have hmem (g : G) (i : G ⧸ H) : (r (g • i))⁻¹ * (g * r i) ∈ H := by
    apply QuotientGroup.eq.mp
    change (r (g • i) : G ⧸ H) = g • (r i : G ⧸ H)
    rw [hr, hr]
  let t (g : G) (i : G ⧸ H) : H := ⟨_, hmem g i⟩
  have ht (g : G) (i : G ⧸ H) : r (g • i) * (t g i : G) = g * r i :=
    mul_inv_cancel_left _ _
  have tm (g h : G) (i : G ⧸ H) : t (g * h) i = t g (h • i) * t h i := by
    apply Subtype.ext
    apply mul_left_cancel (a := r ((g * h) • i))
    rw [ht, mul_smul, Subgroup.coe_mul, ← mul_assoc, ht, mul_assoc, mul_assoc, ht]
  let a (g : G) (i : G ⧸ H) :=
    c g (r i) - c (r (g • i)) (t g i) + r (g • i) • b (t g i)
  have ha (i : G ⧸ H) : IsLocallyConstant (fun g => a g i) := by
    have hi : IsLocallyConstant (fun g : G => g • i) :=
      (IsLocallyConstant.iff_continuous _).mpr (continuous_id.smul continuous_const)
    have hri : IsLocallyConstant (fun g : G => r (g • i)) := hi.comp r
    have hti : Continuous (fun g : G => (t g i : G)) :=
      hri.continuous.inv.mul (continuous_id.mul continuous_const)
    have hti' : Continuous (fun g : G => t g i) := hti.subtype_mk _
    exact ((hc.1.comp_continuous (continuous_id.prodMk continuous_const)).sub
      (hc.1.comp_continuous (hri.continuous.prodMk hti))).add
      (hri.comp₂ (hb.comp_continuous hti') (· • ·))
  have da (g h : G) (i : G ⧸ H) :
      a g (h • i) + g • a h i - a (g * h) i = c g h := by
    have e₁ := eq_sub_of_add_eq (hc.2 g h (r i)).symm
    have e₂ := eq_sub_of_add_eq (hc.2 g (r (h • i)) (t h i)).symm
    have e₃ := eq_sub_of_add_eq (hc.2 (r (g • h • i)) (t g (h • i)) (t h i)).symm
    rw [ht] at e₂ e₃
    have e₄ := congrArg (fun z => r (g • h • i) • z) (db (t g (h • i)) (t h i))
    rw [smul_sub, smul_add, ← mul_smul (r _), ht, e₃] at e₄
    have e₅ := congrArg (fun z => r (g • h • i) • b (t g (h • i)) +
      (g * r (h • i)) • b (t h i) - z) e₄
    rw [sub_sub_cancel] at e₅
    unfold a
    rw [tm, mul_smul, Subgroup.coe_mul, smul_add, smul_sub, ← mul_smul g (r _), e₁, e₂,
      e₅]
    abel
  refine ⟨fun g => ∑ i, a g i, ?_, ?_⟩
  · apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    filter_upwards [eventually_all.mpr (fun i => (ha i).eventually_eq g)] with h hh
    exact Finset.sum_congr rfl fun i _ => hh i
  · intro g h
    have reindex := Fintype.sum_bijective (fun i : G ⧸ H => h • i)
      (MulAction.bijective h) (fun i => a g (h • i)) (a g) (fun _ => rfl)
    dsimp only
    rw [← reindex, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    simp only [da, Finset.sum_const, Finset.card_univ, Pi.smul_apply,
      Subgroup.index_eq_card, Nat.card_eq_fintype_card]

end B0198.Cohomology
