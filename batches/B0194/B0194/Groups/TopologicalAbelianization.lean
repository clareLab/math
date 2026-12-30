module

public import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public noncomputable section

namespace B0194

open Filter Topology

variable {G I : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Q : I → Type*} [∀ i, Group (Q i)] (p : ∀ i, G →* Q i) (l : Filter I)

theorem eventually_not_mem_commutator
    (hs : ∀ i, Function.Surjective (p i))
    (ha : ∀ x : G, ∀ y : I → G, (∀ i, p i (y i) = p i x) → Tendsto y l (𝓝 x))
    {x : G} (hx : x ∉ (commutator G).topologicalClosure) :
    ∀ᶠ i in l, p i x ∉ commutator (Q i) := by
  classical
  have he (i : I) : ∃ a : G, p i a = p i x ∧ (p i x ∈ commutator (Q i) → a ∈ commutator G) := by
    by_cases h : p i x ∈ commutator (Q i)
    · rw [← map_commutator_of_surjective (hs i)] at h
      obtain ⟨a, hmem, hp⟩ := h
      exact ⟨a, hp, fun _ => hmem⟩
    exact ⟨x, rfl, fun hn => (h hn).elim⟩
  choose a hp hm using he
  have ho := (commutator G).isClosed_topologicalClosure.isOpen_compl
  filter_upwards [(ha x a hp).eventually (ho.mem_nhds hx)] with i hi
  exact fun h => hi ((commutator G).le_topologicalClosure (hm i h))

theorem tendsto_card_of_separating_maps {X : Type*} [Infinite X]
    {Y : I → Type*} [∀ i, Finite (Y i)] (f : ∀ i, X → Y i)
    (h : ∀ x y : X, x ≠ y → ∀ᶠ i in l, f i x ≠ f i y) :
    Tendsto (fun i => Nat.card (Y i)) l atTop := by
  refine tendsto_atTop.2 fun n => ?_
  let e : Fin n ↪ X := Fin.valEmbedding.trans (Infinite.natEmbedding X)
  have he (a b : Fin n) : ∀ᶠ i in l, f i (e a) = f i (e b) → a = b := by
    by_cases hab : a = b
    · exact Eventually.of_forall fun _ _ => hab
    exact (h _ _ (e.injective.ne hab)).mono fun _ hn hh => (hn hh).elim
  filter_upwards [eventually_all.mpr fun a => eventually_all.mpr (he a)] with i hi
  have hf : Function.Injective (f i ∘ e) := fun {a b} => hi a b
  simpa using Nat.card_le_card_of_injective _ hf

theorem tendsto_card_abelianization_iff [l.NeBot] [∀ i, Finite (Q i)]
    (hs : ∀ i, Function.Surjective (p i))
    (hc : ∀ i, IsClosed ((p i).ker : Set G))
    (ha : ∀ x : G, ∀ y : I → G, (∀ i, p i (y i) = p i x) → Tendsto y l (𝓝 x)) :
    Tendsto (fun i => Nat.card (Group.Abelianization (Q i))) l atTop ↔
      Infinite (TopologicalAbelianization G) := by
  classical
  let C := (commutator G).topologicalClosure
  let q := fun i => Group.Abelianization.of.comp (p i)
  have hq (i : I) : Function.Surjective (q i) :=
    (Group.Abelianization.surjective_of _).comp (hs i)
  have hker (i : I) : C ≤ (q i).ker := by
    apply Subgroup.topologicalClosure_minimal _ (Group.Abelianization.commutator_le_ker _)
    have ht : ((q i).ker : Set G) = (p i) ⁻¹' (commutator (Q i) : Set (Q i)) := by
      rw [← Group.Abelianization.ker_of]
      rfl
    rw [ht]
    have eq : (p i) ⁻¹' (commutator (Q i) : Set (Q i)) =
        ⋃ z ∈ (commutator (Q i) : Set (Q i)), (p i) ⁻¹' {z} := by ext; simp
    rw [eq]
    refine Set.Finite.isClosed_biUnion (Set.toFinite _) ?_
    intro z _
    obtain ⟨x, rfl⟩ := hs i z
    have e : (p i) ⁻¹' {p i x} = (fun y => x⁻¹ * y) ⁻¹' ((p i).ker : Set G) := by
      ext y
      change p i y = p i x ↔ p i (x⁻¹ * y) = 1
      rw [map_mul, map_inv, inv_mul_eq_one, eq_comm]
    rw [e]
    exact (hc i).preimage (continuous_const.mul continuous_id)
  let f := fun i => QuotientGroup.lift C (q i) (hker i)
  constructor
  · intro ht
    by_contra hn
    rw [not_infinite_iff_finite] at hn
    obtain ⟨i, hi⟩ := (ht.eventually_gt_atTop (Nat.card (G ⧸ C))).exists
    exact hi.not_ge (Nat.card_le_card_of_surjective (f i)
      (QuotientGroup.lift_surjective_of_surjective C (q i) (hq i) (hker i)))
  intro h
  have : ∀ i, Finite (Group.Abelianization (Q i)) :=
    fun i => Finite.of_surjective _ (Group.Abelianization.surjective_of _)
  apply tendsto_card_of_separating_maps l (fun i => f i)
  intro x y he
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  have hn : a⁻¹ * b ∉ C := fun hmem => he (QuotientGroup.eq.mpr hmem)
  filter_upwards [eventually_not_mem_commutator p l hs ha hn] with i hi
  intro hij
  apply hi
  rw [map_mul, map_inv]
  exact QuotientGroup.eq.mp hij

end B0194
