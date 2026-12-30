module

public import B0192.Topology.ChangeOfCoordinates

@[expose] public noncomputable section

namespace B0192

open Set LoopCoordinates

universe u v

structure PathCocycle (Y : Type u) [TopologicalSpace Y] (H : Type v) [Group H] where
  eval : ∀ {x y : Y}, Path.Homotopic.Quotient x y → H
  trans : ∀ {x y z : Y} (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z),
    eval (p.trans q) = eval q * eval p

namespace PathCocycle

variable {Y : Type u} [TopologicalSpace Y] {H : Type v} [Group H]
  (f g : PathCocycle Y H) {x y : Y}

theorem refl (a : Y) : f.eval (.refl a) = 1 := by
  have he := f.trans (.refl a) (.refl a)
  rw [Path.Homotopic.Quotient.refl_trans] at he
  exact mul_left_cancel (he.symm.trans (mul_one _).symm)

theorem symm (p : Path.Homotopic.Quotient x y) : f.eval p.symm = (f.eval p)⁻¹ := by
  have he := f.trans p p.symm
  rw [Path.Homotopic.Quotient.trans_symm, f.refl] at he
  exact eq_inv_of_mul_eq_one_left he.symm

def onLoops (x : Y) : FundamentalGroup Y x →* H :=
  MonoidHom.mk' (fun a : FundamentalGroup Y x => f.eval a.asHom)
    (fun a b => f.trans b.asHom a.asHom)

theorem propagate {a : Y} {z : H}
    (h : ∀ l, f.onLoops a l * z = z * g.onLoops a l)
    (r : Path.Homotopic.Quotient a x) (s : Path.Homotopic.Quotient a y)
    (p : Path.Homotopic.Quotient x y) :
    f.eval p * (f.eval r * z * (g.eval r)⁻¹) =
      f.eval s * z * (g.eval s)⁻¹ * g.eval p := by
  let l := (r.trans p).trans s.symm
  have he : f.eval l * z = z * g.eval l := h (FundamentalGroup.fromPath l)
  unfold l at he
  rw [f.trans, f.trans, g.trans, g.trans, f.symm, g.symm] at he
  have ht := congrArg (fun t => f.eval s * t * (g.eval r)⁻¹) he
  simpa only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] using ht

theorem exists_change (a b : Y) (hc : ∀ x, Joined a x ∨ Joined b x)
    (ha : ∃ z, ∀ l, f.onLoops a l * z = z * g.onLoops a l)
    (hb : ∃ z, ∀ l, f.onLoops b l * z = z * g.onLoops b l) :
    ∃ d : Y → H, ∀ {x y : Y} (p : Path.Homotopic.Quotient x y),
      f.eval p * d x = d y * g.eval p := by
  classical
  obtain ⟨z, hz⟩ := ha
  obtain ⟨w, hw⟩ := hb
  let r (x) (h : Joined a x) := Path.Homotopic.Quotient.mk h.somePath
  let s (x) (h : ¬ Joined a x) := Path.Homotopic.Quotient.mk ((hc x).resolve_left h).somePath
  let d (x : Y) := if h : Joined a x then f.eval (r x h) * z * (g.eval (r x h))⁻¹
    else f.eval (s x h) * w * (g.eval (s x h))⁻¹
  refine ⟨d, ?_⟩
  intro x y p
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  have hxy : Joined x y := ⟨q⟩
  by_cases hx : Joined a x
  · have hy := hx.trans hxy
    simp only [d, dite_eq_left hx, dite_eq_left hy]
    exact f.propagate g hz _ _ _
  have hy : ¬ Joined a y := fun h => hx (h.trans hxy.symm)
  simp only [d, dite_eq_right hx, dite_eq_right hy]
  exact f.propagate g hw _ _ _

end PathCocycle

namespace FundamentalInclusion

variable {X : Type u} [TopologicalSpace X] {o : X} {U W : Set X}
  {r : ∀ a : X, Path o a} {H : Type v} [Group H]

def restrictionCocycle (ho : o ∈ U) (hr : StaysIn r U) (h : W ⊆ U)
    (f : FundamentalGroup U ⟨o, ho⟩ →* H) : PathCocycle W H where
  eval p := f (coord (localPaths ho hr) (p.map ⟨Set.inclusion h, continuous_inclusion h⟩))
  trans := by
    intro x y z p q
    obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map,
      Path.map_trans, Path.Homotopic.Quotient.mk_trans, coord_trans, map_mul]
    rfl

def basedInclusion (ho : o ∈ U) (hr : StaysIn r U) (h : W ⊆ U) (x : W) :
    FundamentalGroup W x →* FundamentalGroup U ⟨o, ho⟩ :=
  (restrictionCocycle ho hr h (MonoidHom.id _)).onLoops x

theorem basedInclusion_injective (ho : o ∈ U) (hr : StaysIn r U) (h : W ⊆ U) (x : W)
    (hi : Function.Injective (inclusion x.2 h)) :
    Function.Injective (basedInclusion ho hr h x) := by
  intro a b he
  let l := localPaths ho hr (Set.inclusion h x)
  let p := (inclusion x.2 h a).asHom
  let q := (inclusion x.2 h b).asHom
  have hh : (l.trans p).trans l.symm = (l.trans q).trans l.symm :=
    congrArg (fun g : FundamentalGroup U ⟨o, ho⟩ => g.asHom) he
  have ht := congrArg (fun t => l.symm.trans (t.trans l)) hh
  apply hi
  have he' : p = q := by
    simpa only [Path.Homotopic.Quotient.trans_assoc,
      ← Path.Homotopic.Quotient.trans_assoc l.symm l,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
      Path.Homotopic.Quotient.trans_refl] using ht
  exact congrArg FundamentalGroup.fromPath he'

theorem basedInclusion_surjective (ho : o ∈ U) (hr : StaysIn r U) (h : W ⊆ U) (x : W)
    (hi : Function.Surjective (inclusion x.2 h)) :
    Function.Surjective (basedInclusion ho hr h x) := by
  intro a
  let l := localPaths ho hr (Set.inclusion h x)
  obtain ⟨b, hb⟩ := hi (FundamentalGroup.fromPath ((l.symm.trans a.asHom).trans l))
  refine ⟨b, ?_⟩
  change FundamentalGroup.fromPath ((l.trans (inclusion x.2 h b).asHom).trans l.symm) = _
  rw [hb]
  change FundamentalGroup.fromPath
    ((l.trans ((l.symm.trans a.asHom).trans l)).trans l.symm) = _
  simp only [Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.trans_assoc l l.symm,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.trans_refl]

end FundamentalInclusion

end B0192
