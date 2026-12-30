module

public import Mathlib.Topology.FiberBundle.Constructions
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith

public section

namespace B0192

open Bundle Set unitInterval

universe u v w

variable {F : Type v} [TopologicalSpace F] {E : ℝ → Type u}
  [∀ x, TopologicalSpace (E x)] [∀ x, Nonempty (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]

omit [∀ x, Nonempty (E x)] in
theorem exists_trivialization_of_compact_image {A : Type w} [TopologicalSpace A]
    [CompactSpace A] (p : A → TotalSpace F E) (hp : Continuous p) :
    ∃ e : Trivialization F (π F E), ∀ a, (p a).proj ∈ e.baseSet := by
  have hc := isCompact_range ((FiberBundle.continuous_proj F E).comp hp)
  obtain ⟨l, hl⟩ := hc.bddBelow
  obtain ⟨r, hr⟩ := hc.bddAbove
  obtain ⟨e, he⟩ := FiberBundle.exists_trivialization_Icc_subset F E l r
  exact ⟨e, fun a => he ⟨hl (mem_range_self a), hr (mem_range_self a)⟩⟩

theorem fiber_homotopic_of_map {x : ℝ} {a : E x} {p q : Path a a}
    (h : (p.map (FiberBundle.continuous_totalSpaceMk F E x)).Homotopic
      (q.map (FiberBundle.continuous_totalSpaceMk F E x))) : p.Homotopic q := by
  obtain ⟨H⟩ := h
  obtain ⟨e, he⟩ := exists_trivialization_of_compact_image H H.continuous
  have hx : x ∈ e.baseSet := by
    have hh := he (0, 0)
    rw [H.apply_zero] at hh
    exact hh
  let k (z : I × I) := e.symm x (e (H z)).2
  have hc : Continuous (e ∘ H) :=
    e.continuousOn.comp_continuous H.continuous (fun z => e.mem_source.mpr (he z))
  have hk : Continuous k := by
    apply (FiberBundle.totalSpaceMk_isInducing F E x).continuous_iff.mpr
    exact e.continuousOn_symm.comp_continuous
      (continuous_const.prodMk hc.snd) (fun _ => ⟨hx, mem_univ _⟩)
  have hk₀ (t : I) : k (0, t) = p t := by
    unfold k
    rw [H.apply_zero]
    exact e.symm_apply_apply_mk hx (p t)
  refine ⟨{ toFun := k
            continuous_toFun := hk
            map_zero_left := hk₀
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro t
    unfold k
    rw [H.apply_one]
    exact e.symm_apply_apply_mk hx (q t)
  intro s t ht
  change k (s, t) = p t
  unfold k
  rw [show H (s, t) = TotalSpace.mk' F x (p t) from H.prop s t ht]
  exact e.symm_apply_apply_mk hx (p t)

theorem exists_fiber_loop {x : ℝ} (a : E x) (p : Path (TotalSpace.mk' F x a)
    (TotalSpace.mk' F x a)) :
    ∃ q : Path a a, p.Homotopic (q.map (FiberBundle.continuous_totalSpaceMk F E x)) := by
  obtain ⟨e, he⟩ := exists_trivialization_of_compact_image p p.continuous
  have hx : x ∈ e.baseSet := by simpa using he 0
  let f (t : I) := (p t).proj
  have hf : Continuous f := (FiberBundle.continuous_proj F E).comp p.continuous
  have h₀ : f 0 = x := by simp [f]
  have h₁ : f 1 = x := by simp [f]
  let d (z : I × I) := (1 - (z.1 : ℝ)) * f z.2 + z.1 * x
  have hd : Continuous d := by unfold d; fun_prop
  have hm (z) : d z ∈ e.baseSet := by
    have hi : d z ∈ range f := by
      rcases le_total (f z.2) x with h | h
      · apply intermediate_value_univ z.2 0 hf
        rw [h₀]
        unfold d
        exact ⟨by nlinarith [z.1.2.1], by nlinarith [z.1.2.2]⟩
      apply intermediate_value_univ 0 z.2 hf
      rw [h₀]
      unfold d
      exact ⟨by nlinarith [z.1.2.2], by nlinarith [z.1.2.1]⟩
    obtain ⟨t, ht⟩ := hi
    rw [← ht]
    exact he t
  have hc : Continuous (e ∘ p) :=
    e.continuousOn.comp_continuous p.continuous (fun t => e.mem_source.mpr (he t))
  let r (t : I) := e.symm x (e (p t)).2
  have hr : Continuous r := by
    apply (FiberBundle.totalSpaceMk_isInducing F E x).continuous_iff.mpr
    exact e.continuousOn_symm.comp_continuous
      (continuous_const.prodMk hc.snd) (fun _ => ⟨hx, mem_univ _⟩)
  have hr₀ : r 0 = a := by unfold r; rw [p.source]; exact e.symm_apply_apply_mk hx a
  have hr₁ : r 1 = a := by unfold r; rw [p.target]; exact e.symm_apply_apply_mk hx a
  let q : Path a a := ⟨⟨r, hr⟩, hr₀, hr₁⟩
  let k (z : I × I) := TotalSpace.mk' F (d z) (e.symm (d z) (e (p z.2)).2)
  have hk : Continuous k := e.continuousOn_symm.comp_continuous
    (hd.prodMk (hc.snd.comp continuous_snd)) (fun z => ⟨hm z, mem_univ _⟩)
  have ha (z : I × I) (hz : d z = f z.2) : k z = p z.2 := by
    unfold k
    rw [hz, show f z.2 = (p z.2).proj from rfl, e.symm_proj_apply _ (he _)]
  refine ⟨q, ⟨{ toFun := k
                continuous_toFun := hk
                map_zero_left := fun t => ha (0, t) (by simp [d])
                map_one_left := ?_
                prop' := ?_ }⟩⟩
  · intro t
    unfold k
    rw [show d (1, t) = x by simp [d]]
    rfl
  intro s t ht
  refine ha (s, t) ?_
  rcases ht with rfl | ht
  · simp only [d, h₀]
    ring
  obtain rfl : t = 1 := ht
  simp only [d, h₁]
  ring

theorem fiber_bijective_over_real (F : Type v) [TopologicalSpace F]
    (E : ℝ → Type u) [∀ x, TopologicalSpace (E x)] [∀ x, Nonempty (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] (x : ℝ) (a : E x) :
    Function.Bijective (FundamentalGroup.map
      ⟨_, FiberBundle.continuous_totalSpaceMk F E x⟩ a) := by
  constructor
  · intro g k h
    obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective g.asHom
    obtain ⟨q, hq⟩ := Path.Homotopic.Quotient.mk_surjective k.asHom
    have he := congrArg FundamentalGroup.toPath h
    change g.asHom.map _ = k.asHom.map _ at he
    rw [← hp, ← hq, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_map] at he
    have hm := Path.Homotopic.Quotient.eq.mpr
      (fiber_homotopic_of_map (F := F) (Path.Homotopic.Quotient.exact he))
    rw [hp, hq] at hm
    exact congrArg FundamentalGroup.fromPath hm
  intro g
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective g.asHom
  obtain ⟨q, hq⟩ := exists_fiber_loop a p
  exact ⟨FundamentalGroup.fromPath (.mk q),
    congrArg FundamentalGroup.fromPath ((Path.Homotopic.Quotient.eq.mpr hq.symm).trans hp)⟩

end B0192
