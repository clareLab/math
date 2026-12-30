module

public import B0192.Topology.OpenCover
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public noncomputable section

namespace B0192.FundamentalInclusion

open Set unitInterval

universe u v

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    {V W : Set X} (e : V ≃ₜ Y × ℝ)

def firstCoordinate (h : W ⊆ V) : C(W, Y) :=
  ⟨fun x => (e (Set.inclusion h x)).1, (e.continuous.comp (continuous_inclusion h)).fst⟩

theorem interpolate_mem_range (f : I → ℝ) (hf : Continuous f) (s t : I) :
    (1 - (s : ℝ)) * f t + s * f 0 ∈ range f := by
  rcases le_total (f t) (f 0) with h | h
  · apply intermediate_value_univ t 0 hf
    exact ⟨by nlinarith [s.2.1], by nlinarith [s.2.2]⟩
  apply intermediate_value_univ 0 t hf
  exact ⟨by nlinarith [s.2.2], by nlinarith [s.2.1]⟩

theorem firstCoordinate_bijective (h : W ⊆ V) (x : W)
    (hs : ∀ a : W, ∀ b : V, (e b).2 = (e (Set.inclusion h a)).2 → b.val ∈ W) :
    Function.Bijective (FundamentalGroup.map (firstCoordinate e h) x) := by
  let i := Set.inclusion h
  let f := firstCoordinate e h
  let a := (e (i x)).2
  let j : Y → W := fun y => ⟨(e.symm (y, a)).val,
    hs x _ (by rw [e.apply_symm_apply])⟩
  have hj : Continuous j := by
    exact (continuous_subtype_val.comp (e.symm.continuous.comp
      (continuous_id.prodMk continuous_const))).subtype_mk _
  have hx : j (f x) = x := by
    apply Subtype.ext
    exact congrArg (fun z : V => z.val) (e.symm_apply_apply (i x))
  let r (p : Path (f x) (f x)) : Path x x := (p.map hj).cast hx.symm hx.symm
  have hr (p : Path (f x) (f x)) : (r p).map f.continuous = p := by
    ext t
    change (e (e.symm (p t, a))).1 = _
    rw [e.apply_symm_apply]
  have hl (p : Path x x) : p.Homotopic (r (p.map f.continuous)) := by
    let d (t : I) := (e (i (p t))).2
    have hd : Continuous d := (e.continuous.comp
      ((continuous_inclusion h).comp p.continuous)).snd
    have h₀ : d 0 = a := by simp [d, a]
    have h₁ : d 1 = a := by simp [d, a]
    let k (z : I × I) := (1 - (z.1 : ℝ)) * d z.2 + z.1 * a
    have hk : Continuous k := by
      unfold k
      fun_prop
    let q (z : I × I) := e.symm (f (p z.2), k z)
    have hq : Continuous q := e.symm.continuous.comp
      ((f.continuous.comp (p.continuous.comp continuous_snd)).prodMk hk)
    have hm (z : I × I) : (q z).val ∈ W := by
      obtain ⟨t, ht⟩ := interpolate_mem_range d hd z.1 z.2
      apply hs (p t)
      unfold q
      rw [e.apply_symm_apply]
      change k z = d t
      rw [ht, h₀]
    have he (z : I × I) (hz : k z = d z.2) : (q z).val = (p z.2).val := by
      unfold q
      rw [hz]
      exact congrArg Subtype.val (e.symm_apply_apply (i (p z.2)))
    refine ⟨{ toFun := fun z => ⟨(q z).val, hm z⟩
              continuous_toFun := (continuous_subtype_val.comp hq).subtype_mk _
              map_zero_left := fun t => Subtype.ext (he (0, t) (by simp [k]))
              map_one_left := ?_
              prop' := ?_ }⟩
    · intro t
      apply Subtype.ext
      change (e.symm (f (p t), k (1, t))).val = (e.symm (f (p t), a)).val
      simp [k]
    intro t z hz
    refine Subtype.ext (he (t, z) ?_)
    rcases hz with rfl | hz
    · simp only [k, h₀]
      ring
    obtain rfl : z = 1 := hz
    simp only [k, h₁]
    ring
  constructor
  · intro u v huv
    obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective u.asHom
    obtain ⟨q, hq⟩ := Path.Homotopic.Quotient.mk_surjective v.asHom
    have hh := congrArg FundamentalGroup.toPath huv
    change u.asHom.map f = v.asHom.map f at hh
    rw [← hp, ← hq, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_map] at hh
    have hm := (Path.Homotopic.Quotient.exact hh).map (⟨j, hj⟩ : C(Y, W))
    have ht : (r (p.map f.continuous)).Homotopic (r (q.map f.continuous)) :=
      hm.pathCast hx.symm hx.symm
    have he := Path.Homotopic.Quotient.eq.mpr ((hl p).trans (ht.trans (hl q).symm))
    rw [hp, hq] at he
    exact congrArg FundamentalGroup.fromPath he
  intro u
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective u.asHom
  refine ⟨FundamentalGroup.fromPath (.mk (r p)), ?_⟩
  change FundamentalGroup.fromPath (.mk ((r p).map f.continuous)) = _
  rw [hr, hp]

end B0192.FundamentalInclusion
