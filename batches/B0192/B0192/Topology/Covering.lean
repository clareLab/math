module

public import B0192.Propositions
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Compactness.Lindelof

public section

namespace B0192

open Topology TopologicalSpace unitInterval

universe u v

variable {E : Type u} {M : Type v} [TopologicalSpace E] [TopologicalSpace M] {p : E → M}

theorem IsThreeManifold.of_localHomeomorph (h : IsThreeManifold M) (hp : IsLocalHomeomorph p) :
    IsThreeManifold E := by
  intro e
  obtain ⟨U, V, hu, he, hv, ⟨f⟩⟩ := h (p e)
  obtain ⟨a, ha, heq⟩ := hp e
  let W : Opens M := ⟨U, hu⟩
  let b := W.openPartialHomeomorphSubtypeCoe ⟨⟨p e, he⟩⟩
  have hb : a e ∈ b.target := by
    rw [show b.target = U from W.openPartialHomeomorphSubtypeCoe_target _, ← heq]
    exact he
  let d := a.trans b.symm
  have hd : e ∈ d.source := ⟨ha, hb⟩
  let c := d.trans f.toOpenPartialHomeomorph
  let _ : Nonempty V := ⟨f ⟨p e, he⟩⟩
  let j := hv.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (Subtype.val : V → {y : Fin 3 → ℝ // 0 ≤ y 0})
  let t := c.trans j
  have ht : e ∈ t.source := ⟨⟨hd, Set.mem_univ _⟩, Set.mem_univ _⟩
  exact ⟨t.source, t.target, t.open_source, ht, t.open_target, ⟨t.toHomeomorphSourceTarget⟩⟩

theorem t2Space_of_covering [T2Space M] (hp : IsCoveringMap p) : T2Space E := by
  constructor
  intro a b hab
  by_cases h : p a = p b
  · exact hp.isSeparatedMap a b h hab
  obtain ⟨s, t, hs, ht, ha, hb, hd⟩ := t2_separation h
  exact ⟨p ⁻¹' s, p ⁻¹' t, hs.preimage hp.continuous, ht.preimage hp.continuous, ha, hb,
    hd.preimage p⟩

theorem secondCountable_of_covering [SecondCountableTopology M] [PathConnectedSpace E]
    (hp : IsCoveringMap p) : SecondCountableTopology E := by
  obtain ⟨o⟩ := (inferInstance : Nonempty E)
  let A := {γ : C(I, M) // γ 0 = p o}
  let H : C(I × A, M) := ⟨fun z => z.2.val z.1,
    (continuous_subtype_val.comp continuous_snd).eval continuous_fst⟩
  let f : C(A, E) := .const A o
  have h₀ (a : A) : H (0, a) = p (f a) := a.2
  let L := hp.liftHomotopy H f h₀
  let F : A → E := fun a => L (1, a)
  have hc : Continuous F := L.continuous.comp (continuous_const.prodMk continuous_id)
  have hs : Function.Surjective F := by
    intro x
    let γ := PathConnectedSpace.somePath o x
    let a : A := ⟨⟨p ∘ γ, hp.continuous.comp γ.continuous⟩, congrArg p γ.source⟩
    have he : ∀ t, L (t, a) = γ t := by
      have h : p ∘ (fun t => L (t, a)) = p ∘ γ :=
        funext fun t => congrFun (hp.liftHomotopy_lifts H f h₀) (t, a)
      have h' : L (0, a) = γ 0 := (hp.liftHomotopy_zero H f h₀ a).trans γ.source.symm
      exact congrFun (hp.eq_of_comp_eq
        (L.continuous.comp (continuous_id.prodMk continuous_const)) γ.continuous h 0 h')
    exact ⟨a, (he 1).trans γ.target⟩
  have hL : LindelofSpace E := isLindelof_univ_iff.mp (hs.range_eq ▸ isLindelof_range hc)
  choose e he _ using hp.isLocalHomeomorph
  obtain ⟨S, hS, hcov⟩ := LindelofSpace.elim_nhds_subcover (fun x => (e x).source)
    (fun x => (e x).open_source.mem_nhds (he x))
  let _ := hS.to_subtype
  have _ : ∀ x : S, SecondCountableTopology (e x.val).source :=
    fun x => (e x.val).secondCountableTopology_source
  exact secondCountableTopology_of_countable_cover (U := fun x : S => (e x.val).source)
    (fun x => (e x.val).open_source) (by rwa [Set.iUnion_subtype])

theorem covering_group_equiv (hp : IsCoveringMap p) (e : E) :
    let _ := hp.fundamentalGroupMulAction (p e)
    Nonempty (FundamentalGroup E e ≃*
      MulAction.stabilizer (FundamentalGroup M (p e)) (⟨e, rfl⟩ : p ⁻¹' {p e})) := by
  let _ := hp.fundamentalGroupMulAction (p e)
  let a : p ⁻¹' {p e} := ⟨e, rfl⟩
  let q := FundamentalGroup.map ⟨p, hp.continuous⟩ e
  have hi : Function.Injective q := by
    intro x y he
    have h : x.asHom.map ⟨p, hp.continuous⟩ = y.asHom.map ⟨p, hp.continuous⟩ :=
      congrArg (fun z : FundamentalGroup M (p e) => z.asHom) he
    exact congrArg FundamentalGroup.fromPath (hp.injective_path_homotopic_map e e h)
  have he : q.range = MulAction.stabilizer (FundamentalGroup M (p e)) a := by
    ext γ
    constructor
    · rintro ⟨δ, rfl⟩
      exact hp.monodromy_map δ.asHom
    intro h
    have hh : hp.monodromy γ.asHom a = a := h
    let δ := (hp.liftPathQuotient γ.asHom a).cast rfl (congrArg Subtype.val hh.symm)
    refine ⟨FundamentalGroup.fromPath δ, ?_⟩
    apply congrArg FundamentalGroup.fromPath
    change δ.map ⟨p, hp.continuous⟩ = γ.asHom
    unfold δ
    rw [Path.Homotopic.Quotient.map_cast, hp.map_liftPathQuotient]
    exact eq_of_heq ((Path.Homotopic.Quotient.cast_heq ..).trans
      (Path.Homotopic.Quotient.cast_heq ..))
  exact ⟨(MonoidHom.ofInjective hi).trans (MulEquiv.subgroupCongr he)⟩

end B0192
