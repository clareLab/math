module

public import B0194.Rank.SubfieldExtension
public import B0194.Rank.RelativeDouble

@[expose] public noncomputable section

namespace B0194

universe u

variable {F G Q : Type u} [Group F] [Group G] [Group Q] {K : Subgroup G}
  {p : G →* Q} {i : F →* G} {k : Subfield ℂ}

namespace GroupDouble

theorem relativeExtensionOver (hk : K ≤ i.range) (h : RelativeExtensionOver k p K) :
    RelativeExtensionOver k (p.comp (fold i)) (K.map (doubleMap i false)) := by
  apply h.lift (fold i) (normal_map hk h.normal)
  · rintro _ ⟨x, hx, rfl⟩
    change fold i (doubleMap i false x) ∈ K
    rwa [fold_false]
  intro L _ s hs
  let q : L →* FreeGroup (G ⧸ i.range) :=
    { toFun := fun x => (inclusion i (s x)).left
      map_one' := by simp
      map_mul' := fun x y => by
        rw [map_mul, map_mul, SemidirectProduct.mul_left]
        change _ * action i (fold i (s x)) _ = _
        rw [action_trivial hk _ (hs x) h.normal]
        rfl }
  have he : (K.map (doubleMap i false)).comap s = q.ker := by
    ext x
    constructor
    · intro hx
      obtain ⟨z, _, hz⟩ := hx
      change (inclusion i (s x)).left = 1
      rw [← hz, inclusion_apply]
      rfl
    · exact fun hx => ⟨_, hs x, eq_false (s x) hx⟩
  rw [he]
  exact relativelyMaximal_free q k

end GroupDouble

namespace WreathProduct

theorem relativeExtensionOver [K.Normal] (h : RelativeExtensionOver k p K) :
    RelativeExtensionOver k (p.comp (projection K)) (quotient K).ker := by
  apply h.lift (projection K) inferInstance (fun x hx => ((mem_kernel K x).mp hx).2)
  intro L _ s hs
  let q : L →* ((G ⧸ K) → Multiplicative ℤ) :=
    { toFun := fun x => (s x).left
      map_one' := by simp
      map_mul' := fun x y => by
        rw [map_mul, SemidirectProduct.mul_left, MonoidHom.comp_apply,
          show QuotientGroup.mk' K (s x).right = 1 from
            (QuotientGroup.eq_one_iff _).mpr (hs x), map_one]
        rfl }
  have he : (quotient K).ker.comap s = q.ker := by
    ext x
    exact (mem_kernel K (s x)).trans (and_iff_left (hs x))
  rw [he]
  exact relativelyMaximal_of_isCoamenable _
    (isCoamenable_ker_of_isAmenable q (isAmenable_commGroup _)) k

end WreathProduct

open WreathProduct

theorem RelativeExtensionOver.selection (h : RelativeExtensionOver k p K)
    (hq : RelativeMaximalityOver k Q) (J : Subgroup G) (hj : K ≤ J) :
    SelectionPreservedOver k J := by
  have := h.normal
  intro F _ i hi he ι _ W t
  have hk : K ≤ i.range := by rwa [he]
  have hw := WreathProduct.relativeExtensionOver h
  have hd := GroupDouble.relativeExtensionOver (kernel_le K i hk) hw
  exact PPSubspaceOver.selection_induced_of_wreath hi hk (hq _ _ _ hd) W t

theorem relativeMaximalityOver_treeClosed (k : Subfield ℂ) :
    TreeClosed.{u} (fun H _ => RelativeMaximalityOver k H) := by
  intro H _ T h G _ p K hp
  let U := T.comap p
  have hk (v : U.V) : K ≤ U.stab v := by
    intro g hg
    change p g ∈ T.stab v
    rw [show p g = 1 from hp.le hg]
    exact Subgroup.one_mem _
  have hv (v : U.V) : RelativelyMaximal k (U.stab v) (K.comap (U.stab v).subtype) :=
    h v _ _ _ (hp.restrict (T.stab v))
  have hs : ∀ x y, U.graph.Adj x y →
      SelectionPreservedOver k ((U.stab y).subgroupOf (U.stab x)) := by
    intro x y _
    exact (hp.restrict (T.stab x)).selection (h x) _ fun _ hx => hk y hx
  intro s hd he m n A
  exact le_antisymm (TreeAction.rank_le_of_agreesOver (T := U) hs s
    (fun v => (hv v).agreesOver hd he) A) (hd _ _ A)

theorem ClassB.relativeMaximalityOver (h : ClassB Q) (k : Subfield ℂ) :
    RelativeMaximalityOver k Q :=
  h (fun H _ => RelativeMaximalityOver k H)
    (fun _ _ _ _ e he => he.comap (i := e.symm.toMonoidHom) e.symm.injective)
    (fun H _ _ => relativeMaximalityOver_subsingleton k H)
    (fun _ _ L he => he.comap L.subtype_injective)
    (relativeMaximalityOver_unionClosed k) (relativeMaximalityOver_treeClosed k)
    (relativeMaximalityOver_extensionClosed k)

theorem relativeMaximality : Statements.RelativeMaximality.{u} := by
  intro G _ K _ h k
  have ht := h.relativeMaximalityOver k G _ _ (RelativeExtensionOver.ker (QuotientGroup.mk' K) k)
  rwa [QuotientGroup.ker_mk'] at ht

end B0194
