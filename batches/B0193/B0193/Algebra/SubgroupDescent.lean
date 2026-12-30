module

public import B0193.Algebra.AbelianProPDescent

public section

namespace B0193

theorem subgroup_descent (p : ℕ) [Fact p.Prime] {G D : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [Group D] [TopologicalSpace D] [T2Space D]
    (S : Set G) (f : G →* D) (hf : Continuous f) (sf : Function.Surjective f)
    (H : Subgroup G) (L : Subgroup D) (hc : IsClosed (L : Set D))
    (hl : H ≤ L.comap f)
    (hk : f.ker ≤ (abelianProPKernel p (H.subtype ⁻¹' S)).map H.subtype) (x : G) :
    let K := L.comap f
    x ∈ (abelianProPKernel p (K.subtype ⁻¹' S)).map K.subtype ↔
      f x ∈ (abelianProPKernel p (L.subtype ⁻¹' (f '' S))).map L.subtype := by
  intro K
  let : CompactSpace K := isCompact_iff_compactSpace.mp (hc.preimage hf).isCompact
  let b := (f.comp K.subtype).codRestrict L (fun z => z.property)
  have cb : Continuous b := (hf.comp continuous_subtype_val).subtype_mk _
  have sb : Function.Surjective b := by
    rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := sf y
    exact ⟨⟨z, hy⟩, rfl⟩
  let A := K.subtype ⁻¹' S
  have he : b '' A = L.subtype ⁻¹' (f '' S) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.val, hz, rfl⟩
    · rintro ⟨z, hz, hz'⟩
      have hm : z ∈ K := show f z ∈ L from hz'.symm ▸ y.property
      exact ⟨⟨z, hm⟩, hz, Subtype.ext hz'⟩
  have hb : b.ker ≤ abelianProPKernel p A := by
    intro z hz
    obtain ⟨y, hy, hy'⟩ := hk (show z.val ∈ f.ker from
      congrArg Subtype.val (MonoidHom.mem_ker.mp hz))
    have h : Subgroup.inclusion hl y = z := Subtype.ext hy'
    rw [← h]
    exact (abelian_pro_p_map p H K (H.subtype ⁻¹' S) A (Subgroup.inclusion hl)
      (continuous_subtype_val.subtype_mk _) (fun _ hu => hu)).1 hy
  have h := abelian_pro_p_descent p K L A b cb sb hb
  rw [he] at h
  change x ∈ (abelianProPKernel p A).map K.subtype ↔ _
  rw [h]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨b y, hy, rfl⟩
  · rintro ⟨y, hy, hy'⟩
    have hm : x ∈ K := show f x ∈ L from hy' ▸ y.property
    have hu : b ⟨x, hm⟩ = y := Subtype.ext hy'.symm
    exact ⟨⟨x, hm⟩, show b ⟨x, hm⟩ ∈ _ from hu.symm ▸ hy, rfl⟩

end B0193
