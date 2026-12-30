module

public import B0194.Rank.RelativeOrbit

@[expose] public noncomputable section

namespace B0194

universe u

variable {G Q : Type u} [Group G] [Group Q] {K : Subgroup G}

section

variable {T : TreeAction G} {d : ℕ} (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ)
  (hk : ∀ v, K ≤ T.stab v) (hv : ∀ v, Twists (π.comp (T.stab v).subtype))
  (hl : ∀ v, PreservesTwistedSelection (π.comp (T.stab v).subtype)
    (K.comap (T.stab v).subtype))

include hk hv hl

theorem IsIncidence.le_twist_of_relative {ρ ε : Type u} {κ : Type}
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
      (hv v) (Subgroup.inclusion_injective h)
  have hr (b : R.A) : Twists (π.comp (R.H b).subtype) := hv (R.r b)
  have he : ∀ i, T.position loc edge (sumProduct κ ε d i).1 =
      T.position (fun j : κ × Fin d => loc j.1) (fun j : ε × Fin d => edge j.1) i := by
    rintro (i | j) <;> rfl
  have ha := reindex_attainsMinimum (label := fun p => T.position loc edge p.1)
    (sumProduct κ ε d) he (hm.twist π) (C.prod d) (R.prod d)
  refine C.le_twist_of_relative π R hc hr M K (fun b => hl (R.r b)) ?_
    hm.isIncidenceOperator.respectsStabilizers ha
  intro a b u hu hn
  have hp := hm.isIncidenceOperator.incidentPosition_of_block C R a b u hn
  rcases TreeAction.inclusion_range_of_incidentPosition C R a b u hu hp with ht | ⟨w, _, ht⟩
  · rw [ht]
    exact le_top
  rw [ht]
  exact fun _ hx => hk w hx

theorem TreeAction.twists_of_relative
    (hs : ∀ x y, T.graph.Adj x y → SelectionPreserved ((T.stab y).subgroupOf (T.stab x))) :
    Twists π := by
  intro m n A
  refine le_antisymm (vnRank_twist_le_of_selection π hs hv A) ?_
  classical
  obtain ⟨o⟩ := T.isTree.connected.nonempty
  have h := (isIncidence_linearMatrix T o A).le_twist_of_relative π hk hv hl
  rw [vnRank_linearMatrix, vnRank_twistOf_linearMatrix, mul_add] at h
  exact le_of_add_le_add_right h

end

theorem transfersOver_treeClosed : TreeClosed.{u} (fun Q _ => TransfersOver Q) := by
  intro Q _ T h G _ p K hp
  let U := T.comap p
  have hk (v : U.V) : K ≤ U.stab v := by
    intro g hg
    change p g ∈ T.stab v
    rw [show p g = 1 from hp.le hg]
    exact Subgroup.one_mem _
  have hv (v : U.V) : RankTransfer (K.comap (U.stab v).subtype) :=
    h v _ _ _ (hp.restrict (T.stab v))
  have hs : ∀ x y, U.graph.Adj x y →
      SelectionPreserved ((U.stab y).subgroupOf (U.stab x)) := by
    intro x y _ F _ i hi he ι _ W t
    have ha : K.comap (U.stab x).subtype ≤ i.range := by
      rw [he]
      exact fun _ hx => hk y hx
    exact RelativeExtension.selection hi (h x) (hp.restrict (T.stab x)) ha W t
  constructor
  · intro r hd ha m n A
    exact le_antisymm (TreeAction.rank_le_of_agreesOnSubgroup hs r
      (fun v => RankTransfer.agrees hd ha (hv v)) A) (hd _ _ A)
  · intro d π ht
    refine TreeAction.twists_of_relative π hk (fun v => RankTransfer.restrict ht (hv v)) ?_ hs
    intro v F _ i hi he hh hiπ ι _ W t
    exact RelativeExtension.twistedSelection hi (h v) (hp.restrict (T.stab v)) he hh hiπ W t

theorem ClassB.transfersOver (h : ClassB Q) : TransfersOver Q :=
  h (fun H _ => TransfersOver H)
    (fun _ _ _ _ e he => he.comap (i := e.symm.toMonoidHom) e.symm.injective)
    (fun H _ _ => transfersOver_subsingleton H)
    (fun _ _ L he => he.comap L.subtype_injective)
    transfersOver_unionClosed transfersOver_treeClosed transfersOver_extensionClosed

theorem ClassB.rankTransfer [K.Normal] (h : ClassB (G ⧸ K)) : RankTransfer K := by
  have ht := h.transfersOver G _ _ (RelativeExtension.ker (QuotientGroup.mk' K))
  rwa [QuotientGroup.ker_mk'] at ht

end B0194
