module

public import B0187.Statements.Main
public import B0187.Groups.Family
public import B0187.Groups.KazhdanEnvelope

@[expose] public section

namespace B0187

open Statements

universe u v

theorem commonEmbedding_of_rankMetric
    (P : ∀ (k : Type v) [Field k] (G : ℕ → Type u) [∀ j, Group (G j)],
      (∀ j, G j → G j → ℝ) → Prop)
    (h : ∀ (k : Type v) [Field k] (G : ℕ → Type u) [∀ j, Group (G j)], (∀ j, Countable (G j)) →
      ∀ d : ∀ j, G j → G j → ℝ, (∀ j, IsRankMetric k (G j) (d j)) → P k G d) :
    CommonEmbedding P := by
  intro k _ G _ hc
  refine ⟨h k G hc, fun hs => ?_⟩
  choose d hd hb using fun j => exists_rankMetric_of_isLinearSofic (hc j) (hs j)
  exact ⟨d, fun j => ⟨hd j, hb j⟩, h k G hc d hd⟩

theorem freeAlgebra_quotient_of_two {S : Type} [Group S]
    (h : ∃ π : B0062.Statements.EL 5 (FreeAlgebra ℤ (Fin 2)) →* S, Function.Surjective π)
    (m : ℕ) (hm : 2 ≤ m) :
    ∃ π : B0062.Statements.EL 5 (FreeAlgebra ℤ (Fin m)) →* S, Function.Surjective π := by
  rw [B0062.EL_eq_elementaryGroup] at h
  obtain ⟨π, hπ⟩ := h
  let g : Fin m → FreeAlgebra ℤ (Fin 2) :=
    fun i => if h : i.val < 2 then FreeAlgebra.ι ℤ ⟨i.val, h⟩ else 0
  have hg : IsGeneratedAsRing m (FreeAlgebra ℤ (Fin 2)) := by
    refine ⟨g, top_unique fun x hx => ?_⟩
    clear hx
    induction x using FreeAlgebra.induction with
    | grade0 z =>
      have he : algebraMap ℤ (FreeAlgebra ℤ (Fin 2)) = Int.castRingHom _ := Subsingleton.elim _ _
      rw [he]
      exact intCast_mem _ z
    | grade1 i =>
      refine Subring.subset_closure ⟨i.castLE hm, ?_⟩
      unfold g
      rw [dite_eq_left (show (i.castLE hm).val < 2 from i.isLt)]
      exact congrArg (FreeAlgebra.ι ℤ) (Fin.ext rfl)
    | mul x y hx hy => exact Subring.mul_mem _ hx hy
    | add x y hx hy => exact Subring.add_mem _ hx hy
  obtain ⟨f, hf⟩ := exists_surjective_elementaryGroup 5 hg
  exact ⟨π.comp f, hπ.comp hf⟩

theorem commonKazhdanGroup : CommonEmbedding HasCommonKazhdanGroup := by
  apply commonEmbedding_of_rankMetric
  intro k _ G _ hc d hd
  obtain ⟨L, _, r, f, hL, hr, hf⟩ := exists_countable_joint_embedding G d hc hd
  obtain ⟨S, _, e, ι, hinf, hs, hfg, ht, _, h₂, he, hi, hb⟩ :=
    simpleKazhdanEnvelope k L r hL hr
  refine ⟨S, inferInstance, e, fun j => ι.comp (f j), hinf, hs, hfg, ht,
    freeAlgebra_quotient_of_two h₂, he,
    fun j => ⟨hi.comp (hf j).1, fun g h => ?_⟩⟩
  simpa only [MonoidHom.comp_apply, (hf j).2] using hb (f j g) (f j h)

theorem commonUnitGroup : CommonEmbedding HasCommonUnitGroup := by
  apply commonEmbedding_of_rankMetric
  intro k _ G _ hc d hd
  obtain ⟨L, _, r, f, hL, hr, hf⟩ := exists_countable_joint_embedding G d hc hd
  obtain ⟨D, _, t, ι, hcD, hinf, hs, hg, hu, ht, he, hi, hb, B, _, i, b, hB, hcom⟩ :=
    isometricCommutatorEmbedding k L r hL hr
  exact ⟨D, inferInstance, t, fun j => ι.comp (f j), hcD, hinf, hs, hg, hu, ht, he,
    B, inferInstance, i, b, hB, fun j => ⟨hi.comp (hf j).1,
      fun g h => (hb (f j g) (f j h)).trans ((hf j).2 g h),
      fun g => hcom (f j g)⟩⟩

end B0187
