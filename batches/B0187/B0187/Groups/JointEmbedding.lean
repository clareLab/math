module

public import B0187.Groups.CommonModel
public import Mathlib.SetTheory.Cardinal.Free

@[expose] public section

namespace B0187

noncomputable section

open Statements

universe v

variable {G H L : Type*} {k : Type v} [Group G] [Group H] [Group L] [Field k]

theorem countable_subgroup_closure {s : Set L} (h : s.Countable) :
    Countable (Subgroup.closure s) := by
  let : Countable s := h
  let f : FreeGroup s →* L := FreeGroup.lift Subtype.val
  have he : Subgroup.closure s ≤ f.range := by
    refine (Subgroup.closure_le _).mpr fun x hx => ⟨FreeGroup.of ⟨x, hx⟩, ?_⟩
    simp [f]
  exact (Set.countable_range f).mono he

theorem exists_joint_embedding {d : G → G → ℝ} {e : H → H → ℝ}
    (hg : Countable G) (hh : Countable H) (hd : IsRankMetric k G d) (he : IsRankMetric k H e) :
    ∃ (L : Type v) (_ : Group L) (r : L → L → ℝ) (f : G →* L) (g : H →* L),
      Countable L ∧ IsRankMetric k L r ∧ Function.Injective f ∧ Function.Injective g ∧
        (∀ x y, r (f x) (f y) = d x y) ∧ ∀ x y, r (g x) (g y) = e x y := by
  obtain ⟨hp, ω, n, θ, hn, h1, hm, ht⟩ := hd
  obtain ⟨hp', ν, m, ψ, hm', h1', hm'', ht'⟩ := he
  obtain ⟨μ, s, t, hs, htμ⟩ := exists_common_ultrafilter ω ν
  let N := fun i => n (s i) * m (t i)
  have hN (i) : 0 < N i := Nat.mul_pos (hn _) (hm' _)
  obtain ⟨f, hf, he₁⟩ := exists_isometric_unit_hom θ hn h1 hm ht hp s hs hN
    (fun i => dvd_mul_right _ _)
  obtain ⟨g, hgg, he₂⟩ := exists_isometric_unit_hom ψ hm' h1' hm'' ht' hp' t htμ hN
    (fun i => dvd_mul_left _ _)
  let B := Subgroup.closure (Set.range f ∪ Set.range g)
  let f' := f.codRestrict B fun x => Subgroup.subset_closure (Or.inl ⟨x, rfl⟩)
  let g' := g.codRestrict B fun x => Subgroup.subset_closure (Or.inr ⟨x, rfl⟩)
  refine ⟨B, inferInstance, unitMetric B.subtype, f', g',
    countable_subgroup_closure ((Set.countable_range f).union (Set.countable_range g)),
    isRankMetric_of_unit_hom hN _ Subtype.val_injective, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ h => hf (congrArg Subtype.val h)
  · exact fun _ _ h => hgg (congrArg Subtype.val h)
  · exact fun x y => congrFun (congrFun he₁ x) y
  · exact fun x y => congrFun (congrFun he₂ x) y

end

end B0187
