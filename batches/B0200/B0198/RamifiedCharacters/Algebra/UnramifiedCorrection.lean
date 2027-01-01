module

public import B0198.RamifiedCharacters.Algebra.LocalDivisibility
import Mathlib.Tactic.Abel

public section

namespace B0198.RamifiedCharacters

variable {V : Type} [AddCommGroup V] {k : ℕ}

theorem transverse_add (b : Bool) (x y : V) :
    transverse b (x + y) = transverse b x + transverse b y := by
  cases b <;> simp [transverse, interchange, Prod.mk_add_mk]

theorem transverse_mem {L : AddSubgroup V} {x : V} (hx : x ∈ L) (b : Bool) :
    coefficientsIn L (transverse b x) := by
  cases b <;> simp [coefficientsIn, transverse, interchange, hx]

theorem transverse_defect {L : AddSubgroup V} {x : V} (hx : x ∈ L)
    (h4 : x + x + (x + x) = 0) (b s : Bool) (i : Bits) :
    Defect L (translate i (sign s (transverse b x)) - transverse b x) := by
  have hn := L.neg_mem hx
  have hm := L.sub_mem hn hx
  have he : -x - x + (-x - x) = 0 := by
    calc
      _ = -(x + x + (x + x)) := by abel
      _ = 0 := by rw [h4, neg_zero]
  cases b <;> cases s <;> rcases i with ⟨_ | _, _ | _⟩ <;>
    simp [Defect, transverse, interchange, translate, sign, hx, hn, hm, he]

namespace LocalValues

variable (v : LocalValues k V)

theorem lift_sub (b : Bool) (g : InertiaProduct k) :
    v.lift b g - v.c g = transverse b (v.J g) := add_sub_cancel_left _ _

theorem lift_diff (b : Bool) (g h : InertiaProduct k) :
    v.a.diff (v.lift b) g h = v.a.act g (transverse b (v.J h)) - transverse b (v.J h) := by
  rw [SignedTranslation.diff, lift, lift, lift, v.crossed, v.additive, transverse_add,
    v.a.act_add]
  abel

theorem corrected_cocycle (h4 : ∀ w : V, w + w + (w + w) = 0) (q : Refinement V)
    {b lam t : Bool} {p m l : V} (hv : v.Prescribed b lam t p m l)
    (hq : q.Q (v.J (frobeniusBasis k)) = 0) :
    ∀ g h r, v.value q b g h + v.value q b (g * h) r =
      v.value q b h r + v.value q b g (h * r) := by
  apply local_cocycle q v.a _ (isotropic_multiples q _ hq) _ _ _ v.crossed
  · intro g
    rw [lift_sub]
    exact transverse_mem (v.cyclic g) b
  · intro g h
    rw [lift_diff]
    exact transverse_defect (v.cyclic h) (h4 _) b _ _
  intro g h
  rw [v.central_add, double_centre]
  obtain ⟨w, hw⟩ := v.even_fst hv g
  refine ⟨w, ?_⟩
  cases b <;> simp [lift, transverse, interchange, hw]

end LocalValues

end B0198.RamifiedCharacters
