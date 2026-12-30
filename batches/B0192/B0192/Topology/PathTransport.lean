module

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.Order.Separable

@[expose] public section

namespace B0192

open Topology unitInterval Set

universe u v

structure PathTransport (X : Type u) [TopologicalSpace X] (B : Type v) where
  act : ∀ {x y : X}, Path.Homotopic.Quotient x y → B → B
  refl : ∀ (x : X) b, act (.refl x) b = b
  trans : ∀ {x y z : X} (p : Path.Homotopic.Quotient x y)
    (q : Path.Homotopic.Quotient y z) b, act (p.trans q) b = act q (act p b)

namespace PathTransport

variable {X : Type u} [TopologicalSpace X] {B : Type v} (D : PathTransport X B)

structure TotalSpace (D : PathTransport X B) where
  base : X
  value : B

instance topology : TopologicalSpace D.TotalSpace where
  IsOpen s := ∀ z ∈ s, ∃ U : Set X, IsOpen U ∧ z.base ∈ U ∧
    ∀ (y : X) (p : Path z.base y), (∀ t, p t ∈ U) → (⟨y, D.act (.mk p) z.value⟩ : D.TotalSpace) ∈ s
  isOpen_univ := fun _ _ => ⟨univ, isOpen_univ, mem_univ _, fun _ _ _ => mem_univ _⟩
  isOpen_inter := by
    intro s t hs ht z hz
    obtain ⟨U, hu, hx, hp⟩ := hs z hz.1
    obtain ⟨V, hv, hy, hq⟩ := ht z hz.2
    exact ⟨U ∩ V, hu.inter hv, ⟨hx, hy⟩, fun y p h =>
      ⟨hp y p (fun t => (h t).1), hq y p (fun t => (h t).2)⟩⟩
  isOpen_sUnion := by
    rintro S hS z ⟨s, hs, hz⟩
    obtain ⟨U, hu, hx, hp⟩ := hS s hs z hz
    exact ⟨U, hu, hx, fun y p h => ⟨s, hs, hp y p h⟩⟩

def projection (z : D.TotalSpace) := z.base

theorem continuous_projection : Continuous D.projection := by
  apply continuous_def.mpr
  intro U hu z hz
  exact ⟨U, hu, hz, fun y p h => show y ∈ U from p.target ▸ h 1⟩

theorem act_symm {x y : X} (p : Path.Homotopic.Quotient x y) (b : B) :
    D.act p.symm (D.act p b) = b := by
  rw [← D.trans, Path.Homotopic.Quotient.trans_symm, D.refl]

theorem symm_act {x y : X} (p : Path.Homotopic.Quotient x y) (b : B) :
    D.act p (D.act p.symm b) = b := by
  rw [← D.trans, Path.Homotopic.Quotient.symm_trans, D.refl]

theorem act_cast {x y x' y' : X} (p : Path x y) (hx : x' = x) (hy : y' = y) (b : B) :
    D.act (.mk (p.cast hx hy)) b = D.act (.mk p) b := by
  subst x' y'
  rfl

theorem continuous_lift {x y : X} (p : Path x y) (b : B) :
    Continuous (fun t : I => (⟨p t, D.act (.mk (p.subpath 0 t)) b⟩ : D.TotalSpace)) := by
  apply continuous_def.mpr
  intro S hs
  rw [isOpen_iff_mem_nhds]
  intro t ht
  obtain ⟨U, hu, hx, he⟩ := hs _ ht
  obtain ⟨V, hv, hc, hvt, hV⟩ :=
    exists_isOpen_ordConnected_mem_subset (hu.preimage p.continuous) (x := t) hx
  apply Filter.mem_of_superset (hv.mem_nhds hvt)
  intro s h
  have hh (r : I) : p.subpath t s r ∈ U := by
    have hr : p.subpath t s r ∈ Set.range (p.subpath t s) := ⟨r, rfl⟩
    rw [Path.range_subpath] at hr
    obtain ⟨a, ha, heq⟩ := hr
    rw [← heq]
    exact hV (hc.uIcc_subset hvt h ha)
  have hz : (⟨p s, D.act (.mk (p.subpath t s))
      (D.act (.mk (p.subpath 0 t)) b)⟩ : D.TotalSpace) ∈ S := he _ _ hh
  rw [← D.trans, Path.Homotopic.mk_subpath_trans_mk_subpath] at hz
  exact hz

theorem exists_lift {x y : X} (p : Path x y) (b : B) :
    ∃ γ : Path (⟨x, b⟩ : D.TotalSpace) ⟨y, D.act (.mk p) b⟩, D.projection ∘ γ = p := by
  let f : C(I, D.TotalSpace) :=
    ⟨fun t => ⟨p t, D.act (.mk (p.subpath 0 t)) b⟩, D.continuous_lift p b⟩
  have hf : f 0 = ⟨x, b⟩ := by
    change TotalSpace.mk (p 0) (D.act (.mk (p.subpath 0 0)) b) = _
    rw [Path.subpath_self, Path.Homotopic.Quotient.mk_refl, D.refl, p.source]
  have hg : f 1 = ⟨y, D.act (.mk p) b⟩ := by
    change TotalSpace.mk (p 1) (D.act (.mk (p.subpath 0 1)) b) = _
    rw [Path.subpath_zero_one, D.act_cast, p.target]
  exact ⟨⟨f, hf, hg⟩, rfl⟩

end PathTransport

end B0192
