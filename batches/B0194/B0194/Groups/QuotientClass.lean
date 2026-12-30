module

public import B0194.Lemmas

@[expose] public noncomputable section

namespace B0194

universe u

theorem Subgroup.FG.map_hom {G H : Type*} [Group G] [Group H] {K : Subgroup G} (hK : K.FG)
    (f : G →* H) : (K.map f).FG := by
  obtain ⟨S, hS, hfin⟩ := (Subgroup.fg_iff K).1 hK
  refine (Subgroup.fg_iff _).2 ⟨f '' S, ?_, hfin.image f⟩
  rw [← hS, MonoidHom.map_closure]

theorem locallyIndicable_of_injective {G H : Type*} [Group G] [Group H] (f : G →* H)
    (hf : Function.Injective f) (hH : LocallyIndicable H) : LocallyIndicable G := by
  intro K hK hfg
  have hK' : K.map f ≠ ⊥ := by
    intro h
    apply hK
    rw [eq_bot_iff]
    intro x hx
    have hfx : f x ∈ K.map f := ⟨x, hx, rfl⟩
    rw [h, Subgroup.mem_bot] at hfx
    rw [Subgroup.mem_bot]
    exact hf (hfx.trans f.map_one.symm)
  obtain ⟨χ, hχ⟩ := hH (K.map f) hK' (Subgroup.FG.map_hom hfg f)
  exact ⟨χ.comp (K.equivMapOfInjective f hf).toMonoidHom,
    hχ.comp (K.equivMapOfInjective f hf).surjective⟩

theorem classQ_isoClosed : IsoClosed ClassQ.{u} := by
  intro G H _ _ e hG P hiso h1 hsub hun htree hext
  exact hiso G H e (hG P hiso h1 hsub hun htree hext)

theorem classQ_of_subsingleton (G : Type u) [Group G] (hG : Subsingleton G) : ClassQ G := by
  intro P _ h1 _ _ _ _
  exact h1 G hG

theorem classQ_subgroupClosed : SubgroupClosed ClassQ.{u} := by
  intro G _ H hG P hiso h1 hsub hun htree hext
  exact hsub G H (hG P hiso h1 hsub hun htree hext)

theorem classQ_unionClosed : UnionClosed ClassQ.{u} := by
  intro G _ S hdir hcov hS P hiso h1 hsub hun htree hext
  exact hun G S hdir hcov fun H hH => hS H hH P hiso h1 hsub hun htree hext

theorem classQ_treeClosed : TreeClosed ClassQ.{u} := by
  intro G _ T hT P hiso h1 hsub hun htree hext
  exact htree G T fun x => hT x P hiso h1 hsub hun htree hext

theorem classQ_extensionClosed :
    ExtensionClosed (fun H _ => LocallyIndicable H) ClassQ.{u} := by
  intro G _ K _ hK hGK P hiso h1 hsub hun htree hext
  exact hext G K (hK P hiso h1 hsub hun htree hext) hGK

theorem classQ_of_locallyIndicable (G : Type u) [Group G] (hG : LocallyIndicable G) :
    ClassQ G := by
  have hbot : Subsingleton (⊥ : Subgroup G) :=
    ⟨fun a b => Subtype.ext (by rw [Subgroup.mem_bot.1 a.2, Subgroup.mem_bot.1 b.2])⟩
  refine classQ_extensionClosed G ⊥ (classQ_of_subsingleton _ hbot) ?_
  exact locallyIndicable_of_injective (QuotientGroup.quotientBot (G := G)).toMonoidHom
    (QuotientGroup.quotientBot (G := G)).injective hG

namespace TreeAction

variable {G H : Type u} [Group G] [Group H]

def comap (φ : H →* G) (T : TreeAction G) : TreeAction H where
  V := T.V
  graph := T.graph
  isTree := T.isTree
  act := MulAction.compHom T.V φ
  adj_smul g _ _ h := T.adj_smul (φ g) h
  not_inversion g _ _ h := T.not_inversion (φ g) h

theorem comap_stab (φ : H →* G) (T : TreeAction G) (x : T.V) :
    (T.comap φ).stab x = (T.stab x).comap φ := by
  ext g
  exact Iff.rfl

end TreeAction

def ExtensionsInClassQ (Q : Type u) [Group Q] : Prop :=
  ∀ (G : Type u) [Group G] (φ : G →* Q), ClassQ φ.ker → ClassQ G

theorem classQ_comap {G Q : Type u} [Group G] [Group Q] (φ : G →* Q) (hker : ClassQ φ.ker)
    (H : Subgroup Q) (hH : ExtensionsInClassQ H) : ClassQ (H.comap φ) := by
  let ψ : H.comap φ →* H := (φ.comp (H.comap φ).subtype).codRestrict H fun x => x.2
  apply hH _ ψ
  have hle : φ.ker ≤ H.comap φ := by
    intro x hx
    rw [Subgroup.mem_comap, MonoidHom.mem_ker.1 hx]
    exact H.one_mem
  have heq : ψ.ker = φ.ker.subgroupOf (H.comap φ) := by
    ext x
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
    exact Subtype.ext_iff
  exact classQ_isoClosed _ _
    ((Subgroup.subgroupOfEquivOfLe hle).symm.trans (MulEquiv.subgroupCongr heq.symm)) hker

theorem extensionsInClassQ_isoClosed : IsoClosed ExtensionsInClassQ.{u} := by
  intro Q Q' _ _ e hQ G _ φ hφ
  apply hQ G (e.symm.toMonoidHom.comp φ)
  have h : (e.symm.toMonoidHom.comp φ).ker = φ.ker := by
    ext x
    simp [MonoidHom.mem_ker]
  exact classQ_isoClosed _ _ (MulEquiv.subgroupCongr h.symm) hφ

theorem extensionsInClassQ_of_subsingleton (Q : Type u) [Group Q] (hQ : Subsingleton Q) :
    ExtensionsInClassQ Q := by
  intro G _ φ hφ
  have htop : φ.ker = ⊤ := by
    ext x
    simp only [MonoidHom.mem_ker, Subgroup.mem_top, iff_true]
    exact Subsingleton.elim _ _
  exact classQ_isoClosed _ _ ((MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv) hφ

theorem extensionsInClassQ_subgroupClosed : SubgroupClosed ExtensionsInClassQ.{u} := by
  intro Q _ H hQ G _ φ hφ
  apply hQ G (H.subtype.comp φ)
  have h : (H.subtype.comp φ).ker = φ.ker := by
    ext x
    simp [MonoidHom.mem_ker]
  exact classQ_isoClosed _ _ (MulEquiv.subgroupCongr h.symm) hφ

theorem extensionsInClassQ_unionClosed : UnionClosed ExtensionsInClassQ.{u} := by
  intro Q _ S hdir hcov hS G _ φ hφ
  apply classQ_unionClosed G ((fun H => H.comap φ) '' S)
  · rw [directedOn_image]
    intro a ha b hb
    obtain ⟨c, hc, hac, hbc⟩ := hdir a ha b hb
    exact ⟨c, hc, Subgroup.comap_mono hac, Subgroup.comap_mono hbc⟩
  · intro g
    obtain ⟨H, hH, hg⟩ := hcov (φ g)
    exact ⟨H.comap φ, ⟨H, hH, rfl⟩, hg⟩
  · rintro _ ⟨H, hH, rfl⟩
    exact classQ_comap φ hφ H (hS H hH)

theorem extensionsInClassQ_treeClosed : TreeClosed ExtensionsInClassQ.{u} := by
  intro Q _ T hT G _ φ hφ
  apply classQ_treeClosed G (T.comap φ)
  intro x
  have h := classQ_comap φ hφ _ (hT x)
  exact h

theorem extensionsInClassQ_extensionClosed :
    ExtensionClosed (fun H _ => LocallyIndicable H) ExtensionsInClassQ.{u} := by
  intro Q _ N _ hN hQN G _ φ hφ
  have hM : ClassQ (N.comap φ) := classQ_comap φ hφ N hN
  have : (N.comap φ).Normal := Subgroup.Normal.comap inferInstance φ
  apply classQ_extensionClosed G (N.comap φ) hM
  let ψ : G →* Q ⧸ N := (QuotientGroup.mk' N).comp φ
  have hker : ψ.ker = N.comap φ := by
    ext x
    simp [ψ, MonoidHom.mem_ker, QuotientGroup.eq_one_iff]
  let e : G ⧸ N.comap φ ≃* G ⧸ ψ.ker := QuotientGroup.quotientMulEquivOfEq hker.symm
  exact locallyIndicable_of_injective ((QuotientGroup.kerLift ψ).comp e.toMonoidHom)
    ((QuotientGroup.kerLift_injective ψ).comp e.injective) hQN

theorem extensionsInClassQ_of_classQ (Q : Type u) [Group Q] (hQ : ClassQ Q) :
    ExtensionsInClassQ Q :=
  hQ ExtensionsInClassQ extensionsInClassQ_isoClosed extensionsInClassQ_of_subsingleton
    extensionsInClassQ_subgroupClosed extensionsInClassQ_unionClosed
    extensionsInClassQ_treeClosed extensionsInClassQ_extensionClosed

theorem classQ_of_extension (G : Type u) [Group G] (K : Subgroup G) [K.Normal] (hK : ClassQ K)
    (hGK : ClassQ (G ⧸ K)) : ClassQ G := by
  apply extensionsInClassQ_of_classQ (G ⧸ K) hGK G (QuotientGroup.mk' K)
  exact classQ_isoClosed _ _ (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' K).symm) hK

theorem classQ_of_treeProduct : ∀ (n : ℕ) (G : Type u) [Group G] (T : Fin n → TreeAction G),
    (∀ x : (i : Fin n) → (T i).V, LocallyIndicable ↥(⨅ i, (T i).stab (x i))) → ClassQ G := by
  intro n
  induction n with
  | zero =>
    intro G _ T hT
    apply classQ_of_locallyIndicable
    have htop : (⨅ i : Fin 0, (T i).stab (Fin.elim0 i)) = ⊤ :=
      eq_top_iff.2 fun g _ => Subgroup.mem_iInf.2 fun i => i.elim0
    exact locallyIndicable_of_injective
      ((MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv).symm.toMonoidHom
      (MulEquiv.injective _) (hT fun i => Fin.elim0 i)
  | succ n ih =>
    intro G _ T hT
    apply classQ_treeClosed G (T 0)
    intro x
    apply ih _ fun i => (T i.succ).comap ((T 0).stab x).subtype
    intro y
    let z : (i : Fin n) → (T i.succ).V := y
    let K := ⨅ i, ((T i.succ).comap ((T 0).stab x).subtype).stab (y i)
    let f : K →* ↥(⨅ i, (T i).stab (Fin.cons (α := fun i => (T i).V) x z i)) :=
      (((T 0).stab x).subtype.comp K.subtype).codRestrict _ fun h => by
        rw [Subgroup.mem_iInf]
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · rw [Fin.cons_zero]
          exact ((h : K) : (T 0).stab x).2
        · rw [Fin.cons_succ]
          exact Subgroup.mem_iInf.1 h.2 j
    have hf : Function.Injective f := fun a b hab => by
      have h := congrArg Subtype.val hab
      exact Subtype.ext (Subtype.ext h)
    exact locallyIndicable_of_injective f hf (hT _)

end B0194
