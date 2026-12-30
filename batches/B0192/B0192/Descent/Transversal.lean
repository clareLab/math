module

public import B0192.Descent.Restriction
public import B0192.Descent.Span

@[expose] public section

namespace B0192.CrossedProduct

universe u

variable {G K : Type u} [Group G] [DivisionRing K] (X : CrossedProduct K G)
  {L M N : Subgroup G}

theorem exists_right_transversal (L N : Subgroup G) :
    ∃ r : L ⧸ N.subgroupOf L → L, (∀ g : L, ∃ a, (g : G) * (r a : G)⁻¹ ∈ N) ∧
      ∀ a b, (r a : G) * (r b : G)⁻¹ ∈ N → a = b := by
  let r := fun a : L ⧸ N.subgroupOf L => a.out⁻¹
  refine ⟨r, fun g => ?_, fun a b hab => ?_⟩
  · let a : L ⧸ N.subgroupOf L := ↑(g⁻¹)
    refine ⟨a, ?_⟩
    change g * (r a)⁻¹ ∈ N.subgroupOf L
    have he : (↑(g⁻¹) : L ⧸ N.subgroupOf L) = ↑a.out := (QuotientGroup.out_eq' a).symm
    simpa only [r, inv_inv] using QuotientGroup.eq.1 he
  · change a.out⁻¹ * (b.out⁻¹)⁻¹ ∈ N.subgroupOf L at hab
    rw [inv_inv] at hab
    exact (QuotientGroup.out_eq' a).symm.trans
      ((QuotientGroup.eq.2 hab).trans (QuotientGroup.out_eq' b))

theorem exists_sum_transversal (i : DivRep (X.sub L)) (h : M ≤ L) {ι : Type u} [Fintype ι]
    {r : ι → M} (hr : ∀ g : M, ∃ a, (g : G) * (r a : G)⁻¹ ∈ N)
    (x : X.coefficientField i M) :
    ∃ c : ι → i.D, (∀ a, c a ∈ X.coefficientField i (M ⊓ N)) ∧
      ∑ a, c a * i.map (X.subUnit L (Subgroup.inclusion h (r a))) = x.val := by
  have hr' : ∀ g : M, ∃ a, (g : G) * (r a : G)⁻¹ ∈ M ⊓ N := by
    intro g
    obtain ⟨a, ha⟩ := hr g
    exact ⟨a, M.mul_mem g.2 (M.inv_mem (r a).2), ha⟩
  let F := X.coefficientField i M
  let D := X.coefficientField (X.coefficientRep i h) (M ⊓ N)
  have hspan := X.span_transversal (X.isEpic_coefficientRep i h) hr'
  have hx : (show (X.coefficientRep i h).D from x) ∈ Submodule.span D
      (Set.range fun a => (X.coefficientRep i h).map (X.subUnit M (r a))) := by
    exact eq_top_iff.1 hspan Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun D).1 hx
  refine ⟨fun a => F.subtype (c a).val,
    fun a => X.coefficientField_coefficientRep_le i h _ (c a).2, ?_⟩
  have he := congrArg F.subtype hc
  erw [map_sum] at he
  exact he

end B0192.CrossedProduct
