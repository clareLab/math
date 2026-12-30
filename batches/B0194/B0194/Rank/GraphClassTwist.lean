module

public import B0194.Rank.TwistInduction

@[expose] public noncomputable section

namespace B0194

universe u

variable {G : Type u} [Group G]

section

variable {T : TreeAction G} {d : ℕ} (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ)
  (hl : ∀ v, TwistPreimages (T.stab v))

include hl

theorem IsIncidence.le_twist_of_preimages {ρ ε : Type u} {κ : Type}
    [Fintype ρ] [Fintype κ] [Fintype ε] {row : ρ → T.V} {loc : κ → T.V}
    {edge : ε → T.V × T.V} {M : Matrix ρ (κ ⊕ ε) (MonoidAlgebra ℂ G)}
    (hm : IsIncidence T row loc edge M) : d * vnRank M ≤ vnRank (twistOf π M) := by
  let C := OrbitCoordinates.ofLabel G (T.position loc edge)
  let R := OrbitCoordinates.ofLabel G row
  have hc (a : C.A) : Twists (π.comp (C.H a).subtype) := by
    have ha : ∃ v, C.H a ≤ T.stab v := by
      obtain ⟨i, hi⟩ := OrbitCoordinates.ofLabel_representative (G := G) (T.position loc edge) a
      unfold OrbitCoordinates.H
      rw [show C.r a = _ from hi]
      rcases i with j | j
      · exact ⟨loc j, fun _ hg => TreeAction.Position.vertex.inj (T := T) hg⟩
      · exact ⟨(edge j).1, fun g hg => (TreeAction.fixes_endpoints
          (T := T) (hm.1 j) (g := g) hg).1⟩
    obtain ⟨v, h⟩ := ha
    exact Twists.comp_injective (π.comp (T.stab v).subtype) (i := Subgroup.inclusion h)
      ((hl v).twists _) (Subgroup.inclusion_injective h)
  have hr (b : R.A) : Twists (π.comp (R.H b).subtype) := (hl (R.r b)).twists _
  have he : ∀ i, T.position loc edge (sumProduct κ ε d i).1 =
      T.position (fun j : κ × Fin d => loc j.1) (fun j : ε × Fin d => edge j.1) i := by
    rintro (i | j) <;> rfl
  have ha := reindex_attainsMinimum (label := fun p => T.position loc edge p.1)
    (sumProduct κ ε d) he (hm.twist π) (C.prod d) (R.prod d)
  exact C.le_twist_of_preimages π R hc hr M (fun b => hl (R.r b))
    hm.isIncidenceOperator.respectsStabilizers ha

theorem TreeAction.twists_of_preimages : Twists π := by
  intro m n A
  refine le_antisymm (vnRank_twist_le_of_selection π (T := T) ?_
    (fun v => (hl v).twists _) A) ?_
  · intro x y _ K _ i hi _ ι _ W t
    exact (hl x).1.selection K i hi ι W t
  classical
  obtain ⟨o⟩ := T.isTree.connected.nonempty
  have h := (isIncidence_linearMatrix T o A).le_twist_of_preimages π hl
  rw [vnRank_linearMatrix, vnRank_twistOf_linearMatrix, mul_add] at h
  exact le_of_add_le_add_right h

end

theorem twistPreimages_treeClosed : TreeClosed.{u} (fun G _ => TwistPreimages G) := by
  intro G _ T h
  refine ⟨maximalPreimages_treeClosed G T (fun v => (h v).1), ?_⟩
  intro F _ f hf d π
  exact TreeAction.twists_of_preimages π (T := T.comap f) fun v =>
    (h v).comap (comapInclusion f (T.stab v)) (locallyIndicable_comap_kernel f hf (T.stab v))

theorem twistPreimages_unionClosed : UnionClosed.{u} (fun G _ => TwistPreimages G) := by
  intro G _ S hs hc h
  refine ⟨maximalPreimages_unionClosed G S hs hc (fun H hh => (h H hh).1), ?_⟩
  intro F _ f hf d π
  classical
  apply twists_of_local
  intro s
  obtain ⟨L, hL, he⟩ := finite_subset_of_directed_cover S hs hc (s.image f)
  exact ⟨L.comap f, fun g hg => he _ (Finset.mem_image_of_mem f hg),
    (h L hL).2 _ (comapInclusion f L) (locallyIndicable_comap_kernel f hf L) d _⟩

theorem twistPreimages_extensionClosed :
    ExtensionClosed.{u} (fun H _ => IsAmenable H) (fun H _ => TwistPreimages H) := by
  intro G _ K _ h ha
  refine ⟨maximalPreimages_extensionClosed G K h.1 ha, ?_⟩
  intro F _ f hf d π
  let g := (QuotientGroup.mk' K).comp f
  have he : g.ker = K.comap f := by
    ext x
    exact QuotientGroup.eq_one_iff _
  have hh := isCoamenable_ker_of_isAmenable g (ha.subgroup g.range)
  rw [he] at hh
  exact twists_of_isCoamenable π _ hh
    (h.2 _ (comapInclusion f K) (locallyIndicable_comap_kernel f hf K) d _)

theorem ClassLPlus.twistPreimages (h : ClassLPlus G) : TwistPreimages G := by
  refine h (fun H _ => TwistPreimages H) ?_ ?_ ?_ twistPreimages_unionClosed
    twistPreimages_treeClosed twistPreimages_extensionClosed
  · intro F K _ _ e hf
    exact hf.comap e.symm.toMonoidHom (locallyIndicable_ker_injective e.symm.injective)
  · intro F _ hf
    exact ⟨hf.maximalPreimages, fun K _ f hk _ π =>
      (VirtuallyLocallyIndicable.of_kernel f hk hf).twists π⟩
  · intro F _ K hf
    exact hf.comap K.subtype (locallyIndicable_ker_injective K.subtype_injective)

end B0194
