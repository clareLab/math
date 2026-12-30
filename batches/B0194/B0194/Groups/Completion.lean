module

public import B0194.Lemmas
public import B0194.Groups.TopologicalAbelianization

@[expose] public noncomputable section

namespace B0194

open Filter Topology

universe u

namespace FiniteQuotientFamily

variable {G I : Type u} [Group G] (P : FiniteQuotientFamily G I) (H : Subgroup G)

theorem completion_pair (x : P.completion H) (i j : I) :
    ∃ a ∈ H, P.π i a = x.val i ∧ P.π j a = x.val j := by
  let : ∀ i, TopologicalSpace (P.Q i) := fun _ => ⊥
  let : ∀ i, DiscreteTopology (P.Q i) := fun _ => ⟨rfl⟩
  let U := {y : ∀ t, P.Q t | y i = x.val i ∧ y j = x.val j}
  have ho : IsOpen U := ((isOpen_discrete {x.val i}).preimage (continuous_apply i)).inter
    ((isOpen_discrete {x.val j}).preimage (continuous_apply j))
  have hx : x.val ∈ closure (H.map (MonoidHom.pi P.π) : Set (∀ t, P.Q t)) := x.property
  obtain ⟨_, hy, a, ha, rfl⟩ := mem_closure_iff.mp hx U ho ⟨rfl, rfl⟩
  exact ⟨a, ha, hy⟩

def coordinate (i : I) : P.completion H →* H.map (P.π i) :=
  ((Pi.evalMonoidHom P.Q i).comp (P.completion H).subtype).codRestrict _ fun x => by
    obtain ⟨a, ha, he, _⟩ := P.completion_pair H x i i
    exact ⟨a, ha, he⟩

theorem coordinate_surjective (i : I) : Function.Surjective (P.coordinate H i) := by
  let : ∀ i, TopologicalSpace (P.Q i) := fun _ => ⊥
  let : ∀ i, DiscreteTopology (P.Q i) := fun _ => ⟨rfl⟩
  rintro ⟨_, a, ha, rfl⟩
  have he : MonoidHom.pi P.π a ∈ P.completion H :=
    (H.map (MonoidHom.pi P.π)).le_topologicalClosure ⟨a, ha, rfl⟩
  exact ⟨⟨_, he⟩, rfl⟩

theorem coordinate_eq_of_ker_le {i j : I} (h : (P.π i).ker ≤ (P.π j).ker)
    {x y : P.completion H} (he : P.coordinate H i x = P.coordinate H i y) :
    x.val j = y.val j := by
  obtain ⟨a, _, hai, haj⟩ := P.completion_pair H x i j
  obtain ⟨b, _, hbi, hbj⟩ := P.completion_pair H y i j
  have hx : x.val i = y.val i := congrArg Subtype.val he
  have hk : a⁻¹ * b ∈ (P.π i).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, hai, hbi, hx]
  have hk' := h hk
  rwa [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, haj, hbj] at hk'

end FiniteQuotientFamily

theorem completionAbelianization : Statements.CompletionAbelianization.{u} := by
  intro G I _ P l _ hr H
  let : ∀ i, TopologicalSpace (P.Q i) := fun _ => ⊥
  let : ∀ i, DiscreteTopology (P.Q i) := fun _ => ⟨rfl⟩
  apply tendsto_card_abelianization_iff (P.coordinate H) l (P.coordinate_surjective H)
  · intro i
    have he : ((P.coordinate H i).ker : Set (P.completion H)) =
        (fun x : P.completion H => x.val i) ⁻¹' {1} := by
      ext x
      exact Subtype.ext_iff
    rw [he]
    exact isClosed_singleton.preimage ((continuous_apply i).comp continuous_subtype_val)
  intro x y he
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_const_nhds.congr'
  filter_upwards [hr j] with i hi
  exact (P.coordinate_eq_of_ker_le H hi (he i)).symm

end B0194
