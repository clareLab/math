module

public import B0192.Topology.LoopCoordinates
public import B0192.Topology.ManifoldCover
public import Mathlib.Topology.Compactness.LocallyCompact

public section

namespace B0192

open Set Topology

universe u

variable {X : Type u} [TopologicalSpace X]

namespace LoopCoordinates

theorem finite_generators [LocallyPathConnectedSpace X] [T2Space X] {ι : Type*} [Finite ι]
    (o : X) (U K : ι → Set X) (hu : ∀ i, IsOpen (U i)) (hk : ∀ i, IsCompact (K i))
    (hs : ∀ i, K i ⊆ U i) (s : ι → Paths o) (hc : ∀ i, Compatible (s i) (U i)) :
    ∃ S : Set (FundamentalGroup X o), S.Finite ∧
      ∀ p : Path o o, (∀ t, p t ∈ ⋃ i, interior (K i)) →
      FundamentalGroup.fromPath (.mk p) ∈ Subgroup.closure S := by
  classical
  let A := ⋃ i, interior (K i)
  have he (x : A) : ∃ i, x.val ∈ K i := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp x.2
    exact ⟨i, interior_subset hi⟩
  choose j hj using he
  by_cases hn : Nonempty ι
  · let r : Paths o := fun x => if h : x ∈ A then s (j ⟨x, h⟩) x else s hn.some x
    let B (i l : ι) := transition (s i) (s l) '' (K i ∩ K l)
    let S := insert (FundamentalGroup.fromPath (r o)) (⋃ i, ⋃ l, B i l)
    have hfin (i l : ι) : (B i l).Finite :=
      finite_transition (hu i) (hu l) (hc i) (hc l) ((hk i).inter (hk l))
        (inter_subset_inter (hs i) (hs l))
    have ht (i l : ι) (x : X) (h : x ∈ K i) (h' : x ∈ K l) :
        transition (s i) (s l) x ∈ Subgroup.closure S :=
      Subgroup.subset_closure (mem_insert_of_mem _ (mem_iUnion.mpr
        ⟨i, mem_iUnion.mpr ⟨l, ⟨x, ⟨h, h'⟩, rfl⟩⟩⟩))
    let H := Subgroup.closure S
    have hh (i : ι) {x y : X} (p : Path x y) (hp : ∀ t, p t ∈ interior (K i)) :
        coord r (.mk p) ∈ H := by
      have hx : x ∈ interior (K i) := p.source ▸ hp 0
      have hy : y ∈ interior (K i) := p.target ▸ hp 1
      have ax : x ∈ A := mem_iUnion.mpr ⟨i, hx⟩
      have ay : y ∈ A := mem_iUnion.mpr ⟨i, hy⟩
      rw [coord_eq (hc i) r p (fun t => hs i (interior_subset (hp t)))]
      apply H.mul_mem
      · simp only [transition, r, dite_eq_left ay]
        exact ht i _ y (interior_subset hy) (hj ⟨y, ay⟩)
      simp only [transition, r, dite_eq_left ax]
      exact ht _ i x (hj ⟨x, ax⟩) (interior_subset hx)
    refine ⟨S, (finite_iUnion (fun i => finite_iUnion (hfin i))).insert _, ?_⟩
    intro p hp
    have h := coord_mem_of_cover r H _ (fun _ => isOpen_interior) hh p hp
    let a := FundamentalGroup.fromPath (r o)
    have ha : a ∈ H := Subgroup.subset_closure (mem_insert _ _)
    change a⁻¹ * (FundamentalGroup.fromPath (.mk p) * a) ∈ H at h
    simpa only [mul_inv_cancel_left, mul_inv_cancel_right] using
      H.mul_mem (H.mul_mem ha h) (H.inv_mem ha)
  exact ⟨∅, finite_empty, fun p hp => (hn ⟨(mem_iUnion.mp (hp 0)).choose⟩).elim⟩

theorem exists_fg_of_compact [LocallyPathConnectedSpace X] [PathConnectedSpace X]
    [T2Space X] [LocallyCompactSpace X]
    (h : ∀ x : X, ∃ U : Set X, x ∈ U ∧ IsOpen U ∧ SimplyConnectedSpace U)
    (o : X) (A : Set X) (ha : IsCompact A) :
    ∃ V : Set X, IsOpen V ∧ A ⊆ V ∧ IsCompact (closure V) ∧
      ∃ H : Subgroup (FundamentalGroup X o), H.FG ∧
        ∀ p : Path o o, (∀ t, p t ∈ V) → FundamentalGroup.fromPath (.mk p) ∈ H := by
  choose U hx hu hc using h
  choose K hk hm hs using fun x => exists_compact_subset (hu x) (hx x)
  obtain ⟨F, hF⟩ := ha.elim_finite_subcover (fun x => interior (K x))
    (fun _ => isOpen_interior) (fun x _ => mem_iUnion.mpr ⟨x, hm x⟩)
  choose s hr using fun i : F => exists_compatible o (U i) ⟨i, hx i⟩
  let V := ⋃ i : F, interior (K i)
  have hV : V ⊆ ⋃ i : F, K i := iUnion_mono (fun _ => interior_subset)
  have ht := isCompact_iUnion (fun i : F => hk i)
  obtain ⟨S, hf, he⟩ := finite_generators o (fun i : F => U i) (fun i => K i)
    (fun i => hu i) (fun i => hk i) (fun i => hs i) s hr
  refine ⟨V, isOpen_iUnion (fun _ => isOpen_interior), ?_,
    ht.of_isClosed_subset isClosed_closure (closure_minimal hV ht.isClosed),
    Subgroup.closure S, Subgroup.isMulFG_iff_finite.mpr ⟨S, hf, rfl⟩, he⟩
  intro x hx'
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hF hx')
  exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩

end LoopCoordinates

theorem IsThreeManifold.locallyCompact [T2Space X] (h : IsThreeManifold X) :
    LocallyCompactSpace X := by
  have hw : WeaklyLocallyCompactSpace X := by
    constructor
    intro x
    obtain ⟨U, V, hu, hx, hv, ⟨e⟩⟩ := h x
    have hc : IsClosed {y : Fin 3 → ℝ | 0 ≤ y 0} :=
      isClosed_le continuous_const (continuous_apply 0)
    let _ := hc.locallyCompactSpace
    let _ := hv.locallyCompactSpace
    let _ := e.isOpenEmbedding.locallyCompactSpace
    obtain ⟨K, hk, hm⟩ := exists_compact_mem_nhds (⟨x, hx⟩ : U)
    exact ⟨Subtype.val '' K, hk.image continuous_subtype_val,
      hu.isOpenMap_subtype_val.image_mem_nhds hm⟩
  infer_instance

theorem IsThreeManifold.exists_fg_of_compact [T2Space X] [ConnectedSpace X]
    (h : IsThreeManifold X) (o : X) (A : Set X) (ha : IsCompact A) :
    ∃ V : Set X, IsOpen V ∧ A ⊆ V ∧ IsCompact (closure V) ∧
      ∃ H : Subgroup (FundamentalGroup X o), H.FG ∧
        ∀ p : Path o o, (∀ t, p t ∈ V) → FundamentalGroup.fromPath (.mk p) ∈ H := by
  let _ := h.locallyCompact
  let _ := h.locallyPathConnected
  let _ : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  apply LoopCoordinates.exists_fg_of_compact _ o A ha
  intro x
  obtain ⟨U, hu, hx, _, hc⟩ := h.simplyConnected_neighborhood x univ isOpen_univ (mem_univ _)
  exact ⟨U, hx, hu, hc⟩

theorem IsThreeManifold.fg_of_compact [T2Space X] [ConnectedSpace X] [CompactSpace X]
    (h : IsThreeManifold X) (o : X) : IsMulFG (FundamentalGroup X o) := by
  obtain ⟨V, _, hv, _, H, hf, hh⟩ := h.exists_fg_of_compact o univ isCompact_univ
  have he : H = ⊤ := by
    apply top_unique
    intro g _
    obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective g.asHom
    have h' := hh p (fun t => hv (mem_univ _))
    rw [hp] at h'
    exact h'
  rw [he] at hf
  let _ : IsMulFG (⊤ : Subgroup (FundamentalGroup X o)) := hf
  exact IsMulFG.of_surjective Subgroup.topEquiv.toMonoidHom Subgroup.topEquiv.surjective

end B0192
