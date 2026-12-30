module

public import B0192.Hughes.CentralTwist
public import B0192.GraphRing.Characters

@[expose] public section

namespace B0192.CrossedProduct

universe u

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  {L : Subgroup G} (i : DivRep (X.sub L))

def subgroupMap (H : Subgroup L) : X.sub (H.map L.subtype) →+* i.D :=
  i.map.comp (Subring.inclusion (X.sub_mono (Subgroup.map_subtype_le H)))

theorem subgroupMap_mem (H : Subgroup L) (x : X.sub (H.map L.subtype)) :
    X.subgroupMap i H x ∈ unitClosure (X.degree L) (X.unitHom i) H := by
  have he := X.unitClosure_eq_coefficientField i (Subgroup.map_subtype_le H)
  rw [show (H.map L.subtype).subgroupOf L = H from
    Subgroup.comap_map_eq_self_of_injective L.subtype_injective _] at he
  rw [he]
  exact Subfield.subset_closure ⟨Subring.inclusion (X.sub_mono (Subgroup.map_subtype_le H)) x,
    x.property, rfl⟩

theorem exists_subgroupMap_preimage (H : Subgroup L) :
    ∃ r : X.homogeneousUnits L → X.sub (H.map L.subtype),
      ∀ a, X.degree L a ∈ H → X.subgroupMap i H (r a) = X.unitHom i a := by
  classical
  suffices ∀ a, ∃ r, X.degree L a ∈ H → X.subgroupMap i H r = X.unitHom i a by
    exact Classical.axiomOfChoice this
  intro a
  by_cases ha : X.degree L a ∈ H
  · have hm : X.homogeneousValue a ∈ X.sub (H.map L.subtype) := by
      rw [X.homogeneousValue_eq]
      exact mul_mem (X.coeff_mem_sub _ _) (X.unit_mem_sub ⟨X.degree L a, ha, rfl⟩)
    exact ⟨⟨_, hm⟩, fun _ => rfl⟩
  exact ⟨0, fun h => (ha h).elim⟩

theorem exists_twist_of_isHughesFree (hi : X.IsHughesFree L i)
    {H : Subgroup L} (α : H →* Multiplicative ℤ) (ha : Function.Surjective α) :
    ∃ g : X.sub (H.map L.subtype) →+* CentralLaurentSeries i.D,
      (∀ a, ∀ x, X.degree L a ∈ H → X.subgroupMap i H x = X.unitHom i a →
        g x = SkewLaurentSeries.single (X.unitHom i a : i.D)
          (characterExponent α (X.degree L a))) ∧
      ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) (X.sub (H.map L.subtype))),
        rightRank (A.map g) = rightRank (A.map (X.subgroupMap i H)) := by
  have hp := isPowerIndependent_of_finitely (X.degree_negOne L) (X.unitHom_negOne i)
    (X.isFinitelyPowerIndependent_of_isHughesFree hi) α
  obtain ⟨j, hj⟩ := hp.exists_central_twist (X.degree_surjective L) ha
  let F := unitClosure (X.degree L) (X.unitHom i) H
  let p := (X.subgroupMap i H).codRestrict F (X.subgroupMap_mem i H)
  refine ⟨j.comp p, fun a x h hx => ?_, fun m n A => ?_⟩
  · exact (congrArg j (show p x = ⟨_, unit_mem_unitClosure _ _ h⟩ from
      Subtype.ext hx)).trans (hj a h)
  · rw [rightRank_eq_columnRank, rightRank_eq_columnRank]
    exact (columnRank_map j (A.map p)).trans (columnRank_map F.subtype (A.map p)).symm

theorem isHughesFree_iff_rankPreservingTwists :
    X.IsHughesFree L i ↔ i.IsEpic ∧ ∀ H : Subgroup L, H.FG → H ≠ ⊥ →
      HasRankPreservingTwists (X.degree L) (X.unitHom i) H (X.subgroupMap i H) := by
  constructor
  · intro hi
    refine ⟨hi.2.2.1, fun H hf hn => ?_⟩
    obtain ⟨α, ha⟩ := hi.1 H hn hf
    obtain ⟨r, hr⟩ := X.exists_subgroupMap_preimage i H
    obtain ⟨g, hg, he⟩ := X.exists_twist_of_isHughesFree i hi α ha
    obtain ⟨x, hx⟩ := ha (Multiplicative.ofAdd 1)
    exact ⟨r, hr, fun _ => ⟨α, g, ⟨x, by rw [hx]; exact fun h => one_ne_zero (ofAdd_eq_one.mp h)⟩,
      fun a h => hg a _ h (hr a h), fun a _ => he _ _ a.2⟩⟩
  · rintro ⟨he, h⟩
    have hc : HasPowerIndependentCharacters (X.degree L) (X.unitHom i) := by
      intro H hf hn
      let _ : IsMulFG H := hf
      exact (h H hf hn).exists_powerIndependentAlong (X.degree_surjective L)
    refine X.isHughesFree_of_isLinnell ?_ (X.isLinnell_of_powerIndependentCharacters he hc)
    intro H hn hf
    obtain ⟨α, ha, -⟩ := hc H hf hn
    exact ⟨α, ha⟩

end B0192.CrossedProduct
