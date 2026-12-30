module

public import Mathlib.Topology.FiberBundle.Constructions
public import Mathlib.Topology.Homotopy.Lifting

public section

namespace B0192

open Bundle Set unitInterval

universe u v w z

variable {B : Type v} [TopologicalSpace B] {D : Type w} [TopologicalSpace D]
  {F : Type z} {E : B → Type u} [TopologicalSpace (TotalSpace F E)] {q : D → B}

omit [TopologicalSpace B] [TopologicalSpace D] [TopologicalSpace (TotalSpace F E)] in
theorem pullback_ext {a b : TotalSpace F (q *ᵖ E)} (h : a.proj = b.proj)
    (he : Pullback.lift q a = Pullback.lift q b) : a = b := by
  obtain ⟨x, a⟩ := a
  obtain ⟨y, b⟩ := b
  change x = y at h
  subst y
  have hh : TotalSpace.mk' F (q x) (E := E) a = TotalSpace.mk (q x) b := he
  exact TotalSpace.mk_inj.mpr ((TotalSpace.mk_injective (F := F) (E := E) (q x)) hh)

omit [TopologicalSpace B] in
theorem exists_pullback_map {A : Type*} [TopologicalSpace A] (p : A → TotalSpace F E)
    (g : A → D) (hp : Continuous p) (hg : Continuous g) (he : ∀ a, (p a).proj = q (g a)) :
    ∃ r : C(A, TotalSpace F (q *ᵖ E)), (∀ a, (r a).proj = g a) ∧
      ∀ a, Pullback.lift q (r a) = p a := by
  let r : A → TotalSpace F (q *ᵖ E) := fun a =>
    ⟨g a, cast (congrArg E (he a)) (p a).snd⟩
  have hr (a : A) : Pullback.lift q (r a) = p a := TotalSpace.mk_cast (he a) _
  refine ⟨⟨r, ?_⟩, fun _ => rfl, hr⟩
  apply (inducing_pullbackTotalSpaceEmbedding F E q).continuous_iff.mpr
  exact hg.prodMk (show Continuous (fun a => Pullback.lift q (r a)) by
    simp only [hr]
    exact hp)

variable [TopologicalSpace F] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]

theorem pullback_homotopic_of_map (hq : IsCoveringMap q) {x : TotalSpace F (q *ᵖ E)}
    {p r : Path x x} (h : (p.map (Pullback.continuous_lift F E q)).Homotopic
      (r.map (Pullback.continuous_lift F E q))) : p.Homotopic r := by
  obtain ⟨H⟩ := h
  let b : C(TotalSpace F E, B) := ⟨_, FiberBundle.continuous_proj F E⟩
  let s := p.map (Pullback.continuous_proj F E q)
  let t := r.map (Pullback.continuous_proj F E q)
  let L := hq.liftHomotopyRel (H.map b) (f₀' := s.toContinuousMap) (f₁' := t.toContinuousMap)
    ⟨0, .inl rfl, s.source.trans t.source.symm⟩ rfl rfl
  have he (z : I × I) : (H z).proj = q (L z) :=
    (congrFun (hq.liftHomotopy_lifts (H.map b) s.toContinuousMap
      (fun a => (H.map b).apply_zero a)) z).symm
  obtain ⟨k, hk, hk'⟩ := exists_pullback_map H L H.continuous L.continuous he
  refine ⟨{ toFun := k
            continuous_toFun := k.continuous
            map_zero_left := fun a => pullback_ext ((hk _).trans (L.apply_zero a))
              ((hk' _).trans (H.apply_zero a))
            map_one_left := fun a => pullback_ext ((hk _).trans (L.apply_one a))
              ((hk' _).trans (H.apply_one a))
            prop' := fun u a ha => pullback_ext ((hk _).trans (L.prop u a ha))
              ((hk' _).trans (H.prop u a ha)) }⟩

theorem pullback_injective (hq : IsCoveringMap q) (x : TotalSpace F (q *ᵖ E)) :
    Function.Injective (FundamentalGroup.map ⟨_, Pullback.continuous_lift F E q⟩ x) := by
  intro g k h
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective g.asHom
  obtain ⟨r, hr⟩ := Path.Homotopic.Quotient.mk_surjective k.asHom
  have he := congrArg FundamentalGroup.toPath h
  change g.asHom.map _ = k.asHom.map _ at he
  rw [← hp, ← hr, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_map] at he
  have hm := Path.Homotopic.Quotient.eq.mpr
    (pullback_homotopic_of_map hq (Path.Homotopic.Quotient.exact he))
  rw [hp, hr] at hm
  exact congrArg FundamentalGroup.fromPath hm

theorem pullback_range (hq : IsCoveringMap q) [SimplyConnectedSpace D]
    (x : TotalSpace F (q *ᵖ E)) :
    (FundamentalGroup.map ⟨_, Pullback.continuous_lift F E q⟩ x).range =
      (FundamentalGroup.map ⟨_, FiberBundle.continuous_proj F E⟩ (Pullback.lift q x)).ker := by
  let b : C(TotalSpace F E, B) := ⟨_, FiberBundle.continuous_proj F E⟩
  let l : C(TotalSpace F (q *ᵖ E), TotalSpace F E) := ⟨_, Pullback.continuous_lift F E q⟩
  ext g
  constructor
  · rintro ⟨k, rfl⟩
    let d : C(TotalSpace F (q *ᵖ E), D) := ⟨_, Pullback.continuous_proj F E q⟩
    let f : C(D, B) := ⟨_, hq.continuous⟩
    have hh : FundamentalGroup.map f (d x) (FundamentalGroup.map d x k) = 1 := by
      rw [Subsingleton.elim (FundamentalGroup.map d x k) 1, map_one]
    obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective k.asHom
    change FundamentalGroup.map b (l x) (FundamentalGroup.map l x
      (FundamentalGroup.fromPath k.asHom)) = 1
    change FundamentalGroup.map f (d x) (FundamentalGroup.map d x
      (FundamentalGroup.fromPath k.asHom)) = 1 at hh
    rw [← hp] at hh ⊢
    exact hh
  intro hg
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective g.asHom
  have hh := congrArg FundamentalGroup.toPath (MonoidHom.mem_ker.mp hg)
  change g.asHom.map b = .mk (Path.refl (q x.proj)) at hh
  rw [← hp, ← Path.Homotopic.Quotient.mk_map] at hh
  let s := p.map b.continuous
  let d := hq.liftPath s x.proj s.source
  have hd : d 1 = x.proj := by
    have ht := hq.liftPath_apply_one_eq_of_homotopicRel
      (γ₀ := s.toContinuousMap) (γ₁ := .const I (q x.proj))
      (Path.Homotopic.Quotient.exact hh) x.proj s.source rfl
    rw [hq.liftPath_const rfl] at ht
    exact ht
  obtain ⟨k, hk, hk'⟩ := exists_pullback_map (q := q) p d p.continuous d.continuous
    (fun a => (congrFun (hq.liftPath_lifts s x.proj s.source) a).symm)
  let r : Path x x := ⟨k, pullback_ext ((hk _).trans (hq.liftPath_zero ..))
      ((hk' _).trans p.source), pullback_ext ((hk _).trans hd) ((hk' _).trans p.target)⟩
  have hr : r.map l.continuous = p := by apply Path.ext; exact funext hk'
  refine ⟨FundamentalGroup.fromPath (.mk r), ?_⟩
  change FundamentalGroup.fromPath (.mk (r.map l.continuous)) = g
  rw [hr, hp]

end B0192
