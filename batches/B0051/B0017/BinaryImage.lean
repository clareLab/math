module

public import B0017.BinaryDigits
public import Mathlib.Algebra.Module.ZMod
import Mathlib.Tactic.Abel

@[expose] public section

namespace B0017.Z4Cube
open B0017.Statements
open Finset
noncomputable section

variable {E : Type} [AddCommGroup E]

def proj : W × E →+ V where
  toFun x := low x.1
  map_zero' := rfl
  map_add' x y := low_add x.1 y.1

def projImage (H : AddSubgroup (W × E)) := H.map proj

theorem pair_inside (P : AddSubgroup V) {u v x : V}
    (hu : u ∈ P) (hv : v ∈ P) (hx : InPair u v x) : x ∈ P := by
  rcases hx with rfl | rfl | rfl | rfl
  · exact P.zero_mem
  · exact hu
  · exact hv
  · exact P.add_mem hu hv

theorem carryCocycle_mem (i : Fin 7) (P : AddSubgroup V) (ne : (P : Set V) ≠ plane i)
    {u v : V} (hu : u ∈ P) (hv : v ∈ P) : carryCocycle i u v ∈ P := by
  by_contra out
  have fact := carryCocycle_plane i u v (fun h => out (pair_inside P hu hv h))
  apply ne
  ext x
  constructor
  · intro hx
    by_contra off
    have mem := pair_inside P hu hv ((fact x).2 off)
    apply out
    simpa using P.sub_mem mem hx
  · exact fun h => pair_inside P hu hv ((fact x).1.mp h)

def digits (E : Type) (i : Fin 7) : W × E ≃ (V × V) × E :=
  Equiv.prodCongr (Equiv.ofBijective (digitEquiv i) (digitEquiv_bijective i)) (Equiv.refl E)

theorem double_mem (exp : ∀ t : E, t + t = 0) {H : AddSubgroup (W × E)}
    {u : V} (hu : u ∈ projImage H) : (up u, (0:E)) ∈ H := by
  obtain ⟨x, hx, rfl⟩ := hu
  change (up (low x.1), (0:E)) ∈ H
  rw [double, ← exp x.2]
  exact H.add_mem hx hx

def binaryImage (exp : ∀ t : E, t + t = 0) (i : Fin 7) (H : AddSubgroup (W × E))
    (ne : (projImage H : Set V) ≠ plane i) : AddSubgroup ((V × V) × E) where
  carrier := digits E i '' (H : Set (W × E))
  zero_mem' := by
    refine ⟨0, H.zero_mem, ?_⟩
    exact Prod.ext ((show ∀ j, digitEquiv j 0 = 0 by decide +kernel) i) rfl
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    have dx : low x.1 ∈ projImage H := ⟨x, hx, rfl⟩
    have dy : low y.1 ∈ projImage H := ⟨y, hy, rfl⟩
    have carryIn := double_mem exp (carryCocycle_mem i _ ne dx dy)
    refine ⟨_, H.add_mem (H.add_mem hx hy) carryIn, ?_⟩
    exact Prod.ext (digitEquiv_add i x.1 y.1) (add_zero _)
  neg_mem' := by
    intro x hx
    have neg : -x = x := by
      apply neg_eq_of_add_eq_zero_right
      exact Prod.ext (Prod.ext (twice _) (twice _)) (exp _)
    rw [neg]
    exact hx

theorem digits_mem (exp : ∀ t : E, t + t = 0) (i : Fin 7) (H : AddSubgroup (W × E))
    (ne : (projImage H : Set V) ≠ plane i) (x : W × E) :
    digits E i x ∈ binaryImage exp i H ne ↔ x ∈ H :=
  (digits E i).injective.mem_set_image

theorem binary_module (exp : ∀ t : E, t + t = 0) :
    Nonempty (Module (ZMod 2) ((V × V) × E)) := by
  refine ⟨AddCommGroup.zmodModule (fun x => ?_)⟩
  rw [two_smul]
  exact Prod.ext (Prod.ext (twice _) (twice _)) (exp _)

end
end B0017.Z4Cube
