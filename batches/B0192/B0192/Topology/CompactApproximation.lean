module

public import B0192.Topology.CompactPresentation

public section

namespace B0192.FundamentalInclusion

open Filter

universe u v

variable {X : Type u} [TopologicalSpace X] (o : X)

theorem exists_compact_approximation (R : ∀ C : Set X, o ∈ C → Prop)
    (h : ∀ B : Set X, o ∈ B → IsCompact B → ∃ (C : Set X) (ho : o ∈ C),
      B ⊆ C ∧ IsCompact C ∧ R C ho) :
    ∃ (P I : Type u) (_ : Group P) (p : P →* FundamentalGroup X o) (l : Ultrafilter I)
      (C : I → Set X) (ho : ∀ i, o ∈ C i)
      (q : ∀ i, P →* FundamentalGroup (C i) ⟨o, ho i⟩),
      Function.Surjective p ∧ (∀ i, R (C i) (ho i)) ∧
      (∀ x, ∀ᶠ i in l, ambient (ho i) (q i x) = p x) ∧
      ∀ x ∈ p.ker, ∀ᶠ i in l, q i x = 1 := by
  classical
  let P := FreeGroup (FundamentalGroup X o)
  let p : P →* FundamentalGroup X o := FreeGroup.lift id
  let l := Ultrafilter.of (atTop : Filter (Finset P))
  choose B hb hc hq using fun F : Finset P => exists_compact_presentation o F
  choose C ho he _ hr using fun F => h (B F) (hb F) (hc F)
  choose q ht using fun F => hq F (C F) (ho F) (he F)
  refine ⟨P, Finset P, inferInstance, p, l, C, ho, q, ?_, hr, ?_, ?_⟩
  · intro g
    refine ⟨FreeGroup.of g, ?_⟩
    change (FreeGroup.lift (id : FundamentalGroup X o → _)) (FreeGroup.of g) = g
    rw [FreeGroup.lift_apply_of]
    rfl
  · intro x
    filter_upwards [(eventually_ge_atTop ({x} : Finset P)).filter_mono (Ultrafilter.of_le _)]
      with F hF
    exact (ht F x (hF (Finset.mem_singleton_self x))).1
  intro x hx
  filter_upwards [(eventually_ge_atTop ({x} : Finset P)).filter_mono (Ultrafilter.of_le _)]
    with F hF
  exact (ht F x (hF (Finset.mem_singleton_self x))).2 hx

theorem exists_linnell_of_cofinal_compact {K : Type u} [DivisionRing K]
    (h : ∀ B : Set X, o ∈ B → IsCompact B → ∃ (C : Set X) (ho : o ∈ C),
      B ⊆ C ∧ IsCompact C ∧ ∀ Y : CrossedProduct K (FundamentalGroup C ⟨o, ho⟩),
        ∃ V : DivRep (Y.sub ⊤), Y.IsLinnell ⊤ V)
    (Y : CrossedProduct K (FundamentalGroup X o)) :
    ∃ V : DivRep (Y.sub ⊤), Y.IsLinnell ⊤ V := by
  obtain ⟨P, I, t, p, l, C, ho, q, hp, hr, he, hk⟩ := exists_compact_approximation o
    (fun C ho => ∀ Z : CrossedProduct K (FundamentalGroup C ⟨o, ho⟩),
      ∃ V : DivRep (Z.sub ⊤), Z.IsLinnell ⊤ V) h
  exact CrossedProduct.exists_linnell_of_eventually p hp l q
    (fun i => ambient (ho i)) he hk Y hr

theorem exists_kernel_of_cofinal_compact (Q : Type v) [Group Q] [Finite Q]
    (h : ∀ B : Set X, o ∈ B → IsCompact B → ∃ (C : Set X) (ho : o ∈ C),
      B ⊆ C ∧ IsCompact C ∧ ∃ d : FundamentalGroup C ⟨o, ho⟩ →* Q,
        IsLocallyIndicable d.ker) :
    ∃ d : FundamentalGroup X o →* Q, IsLocallyIndicable d.ker := by
  obtain ⟨P, I, t, p, l, C, ho, q, hp, hr, he, hk⟩ := exists_compact_approximation o
    (fun C ho => ∃ d : FundamentalGroup C ⟨o, ho⟩ →* Q, IsLocallyIndicable d.ker) h
  choose d hd using hr
  exact exists_locallyIndicable_kernel l p hp q (fun i => ambient (ho i)) he hk d hd

theorem isHughesFreeEmbeddable_of_cofinal_compact
    (h : ∀ B : Set X, o ∈ B → IsCompact B → ∃ (C : Set X) (ho : o ∈ C),
      B ⊆ C ∧ IsCompact C ∧ IsHughesFreeEmbeddable (FundamentalGroup C ⟨o, ho⟩)) :
    IsHughesFreeEmbeddable (FundamentalGroup X o) := by
  obtain ⟨P, I, t, p, l, C, ho, q, hp, hr, he, hk⟩ := exists_compact_approximation o
    (fun C ho => IsHughesFreeEmbeddable (FundamentalGroup C ⟨o, ho⟩)) h
  have hi := locallyIndicable_of_eventually l p hp q (fun i => ambient (ho i)) he hk
    (fun _ => ⊤) (fun i => isLocallyIndicable_of_injective _
      (⊤ : Subgroup (FundamentalGroup (C i) ⟨o, ho i⟩)).subtype_injective (hr i).1)
    ⊤ (fun _ _ => Eventually.of_forall fun _ => Subgroup.mem_top _)
  let G := FundamentalGroup X o
  let e : G ≃* (⊤ : Subgroup G) := Subgroup.topEquiv.symm
  refine ⟨isLocallyIndicable_of_injective e.toMonoidHom e.injective hi, fun K _ Y => ?_⟩
  obtain ⟨V, hv⟩ := CrossedProduct.exists_linnell_of_eventually p hp l q
    (fun i => ambient (ho i)) he hk Y (by
      intro i Z
      obtain ⟨W, hw⟩ := (hr i).2 K Z
      exact ⟨W, Z.isLinnell_of_isHughesFree hw⟩)
  exact ⟨V, Y.isHughesFree_of_isLinnell hi hv⟩

end B0192.FundamentalInclusion
