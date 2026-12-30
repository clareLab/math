module

public import B0192.Topology.OpenCover

@[expose] public noncomputable section

namespace B0192

open Set unitInterval

universe u v

variable {X : Type u} [TopologicalSpace X] {H : Type v} [Group H]
  {o x y : X} {U V : Set X}

namespace PathWeight

variable (w : PathWeight X H)

def change (d : X → H) : PathWeight X H :=
  ⟨fun {a b} p => (d b)⁻¹ * w.weight p * d a⟩

theorem flat_of_change {d : X → H} (h : (w.change d).IsFlatOn V) :
    w.IsFlatOn V := by
  intro a b p hp i j k
  have he := h p hp i j k
  simp only [change, mul_assoc, mul_inv_cancel_left] at he
  have hh := mul_left_cancel he
  rw [← mul_assoc] at hh
  exact mul_right_cancel hh

theorem exact_of_change {d : X → H} {f : V → H}
    (h : (w.change d).IsExactOn V f) :
    w.IsExactOn V (fun a => d a * f a) := by
  intro a b p hp
  have he := h a b p hp
  simp only [change, mul_assoc] at he
  exact inv_mul_eq_iff_eq_mul.mp he

theorem path_monodromy (hc : IsCoveringMap w.projection) (hu : w.IsFlatOn U)
    (p : Path x y) (hp : ∀ t, p t ∈ U) (g : H) :
    hc.monodromy (.mk p) (w.point x g) = w.point y (w.weight p * g) := by
  let γ : C(I, w.Bundle) :=
    ⟨fun t => ⟨p t, w.weight (p.subpath 0 t) * g⟩, w.continuous_lift hu p hp g⟩
  have h₀ : γ 0 = (w.point x g).val := by
    have he := hu p hp 0 0 0
    have h : w.weight (p.subpath 0 0) = 1 := mul_right_cancel (he.trans (one_mul _).symm)
    change Bundle.mk (p 0) (w.weight (p.subpath 0 0) * g) = _
    rw [h, one_mul, p.source]
    rfl
  apply Subtype.ext
  refine (hc.monodromy_eq_apply_one (Γ := γ) rfl h₀).trans ?_
  change Bundle.mk (p 1) (w.weight (p.subpath 0 1) * g) = _
  rw [Path.subpath_zero_one, w.weight_cast, p.target]
  rfl

end PathWeight

namespace FundamentalInclusion

open LoopCoordinates

variable {r s : ∀ a : X, Path o a} {ho : o ∈ U} {hr : StaysIn r U}
  {f : FundamentalGroup U ⟨o, ho⟩ →* H} {w : PathWeight X H}

theorem Represents.radial (h : Represents w ho hr f) (he : r o = Path.refl o)
    (hx : x ∈ U) : w.weight (r x) = 1 := by
  rw [h _ (hr x hx)]
  have he' : localPaths ho hr ⟨o, ho⟩ = .refl _ := by
    have hh : restrictPath (r o) (hr o ho) = Path.refl (⟨o, ho⟩ : U) := by
      ext t
      change r o t = o
      rw [he]
      rfl
    exact congrArg Path.Homotopic.Quotient.mk hh
  let a : U := ⟨x, hx⟩
  change f (FundamentalGroup.fromPath
    (((localPaths ho hr ⟨o, ho⟩).trans (localPaths ho hr a)).trans
      (localPaths ho hr a).symm)) = 1
  rw [he', Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_symm]
  exact map_one f

variable {hv : o ∈ V} {hs : StaysIn s V}
  {g : FundamentalGroup V ⟨o, hv⟩ →* H} {d : X → H}

theorem Represents.covering (h : Represents w ho hr f)
    (k : Represents (w.change d) hv hs g)
    (hm : IsThreeManifold X) (hu : IsOpen U) (hv' : IsOpen V) (hc : U ∪ V = univ) :
    IsCoveringMap w.projection := by
  let _ := hm.locallyPathConnected
  apply w.isCoveringMap
  intro a
  have ha : a ∈ U ∪ V := hc.symm ▸ mem_univ _
  rcases ha with ha | ha
  · obtain ⟨W, hw, hy, he, hW⟩ := hm.simplyConnected_neighborhood a U hu ha
    let _ : SimplyConnectedSpace W := hW
    exact ⟨W, hw, hy, h.exactOn he ⟨a, hy⟩⟩
  obtain ⟨W, hw, hy, he, hW⟩ := hm.simplyConnected_neighborhood a V hv' ha
  let _ : SimplyConnectedSpace W := hW
  obtain ⟨l, hl⟩ := k.exactOn he ⟨a, hy⟩
  exact ⟨W, hw, hy, _, w.exact_of_change hl⟩

theorem Represents.transition_monodromy (h : Represents w ho hr f)
    (k : Represents (w.change d) hv hs g) (hc : IsCoveringMap w.projection)
    (he : r o = Path.refl o) (he' : s o = Path.refl o) (hd : d o = 1)
    (hx : x ∈ U ∩ V) (a : H) :
    hc.monodromy (transition (fun z => .mk (s z)) (fun z => .mk (r z)) x).asHom
      (w.point o a) = w.point o (d x * a) := by
  have ht := k.radial he' hx.2
  simp only [PathWeight.change, hd, mul_one, inv_mul_eq_one] at ht
  have hw : w.weight (s x) = d x := ht.symm
  have hl := w.path_monodromy hc h.flat (r x) (hr _ hx.1) (d x * a)
  rw [h.radial he hx.1, one_mul] at hl
  change hc.monodromy ((Path.Homotopic.Quotient.mk (s x)).trans
    (Path.Homotopic.Quotient.mk (r x)).symm) _ = _
  rw [hc.monodromy_trans_apply, w.path_monodromy hc (w.flat_of_change k.flat) _ (hs _ hx.2),
    hw, ← hl, ← hc.monodromy_trans_apply, Path.Homotopic.Quotient.trans_symm,
    hc.monodromy_refl]
  rfl

end FundamentalInclusion

end B0192
