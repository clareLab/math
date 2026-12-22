module

public import B0051.FanoRank
public import B0017.KernelSplit
public import B0017.SevenSubgroups
public import B0017.Shift

@[expose] public section

namespace B0051
open B0017.Statements B0017.Z4Cube
open Finset

def embed (u : V) : W :=
  (Fin.castLE (by norm_num) u.1, Fin.castLE (by norm_num) u.2.1, Fin.castLE (by norm_num) u.2.2)

theorem low_embed : ∀ u : V, low (embed u) = u := by decide +kernel

theorem embed_add : ∀ u v : V, embed u + embed v = embed (u + v) + up (carry u v) := by
  decide +kernel

theorem up_twice : ∀ c : V, up c + up c = 0 := by decide +kernel

variable {E : Type} [AddCommGroup E]

def kernelLift (E : Type) [AddCommGroup E] : V →+ (proj (E := E)).ker :=
  (lift E).codRestrict _ fun v => proj_lift v

theorem proj_val (k : (proj (E := E)).ker) : proj k.val = 0 := k.property

variable (exp : ∀ t : E, t + t = 0)

include exp in
theorem kernel_twice (k : (proj (E := E)).ker) : k + k = 0 := kerRestrict_exponent exp k

def sectionEquiv (β : V → (proj (E := E)).ker) : W × E ≃ V × (proj (E := E)).ker where
  toFun x := (proj x, ⟨x - (embed (proj x), 0), by
    rw [AddMonoidHom.mem_ker, map_sub]
    change proj x - low (embed (proj x)) = 0
    rw [low_embed, sub_self]⟩ + β (proj x))
  invFun y := (embed y.1, 0) + (y.2 + β y.1).val
  left_inv x := by
    change (embed (proj x), 0) + ((⟨x - (embed (proj x), 0), _⟩ + β (proj x)) +
      β (proj x)).val = x
    rw [add_assoc, kernel_twice exp, add_zero]
    exact add_sub_cancel _ x
  right_inv y := by
    have hp : proj ((embed y.1, (0 : E)) + (y.2 + β y.1).val) = y.1 := by
      rw [map_add, proj_val, add_zero]
      exact low_embed y.1
    refine Prod.ext hp (Subtype.ext ?_)
    change (embed y.1, 0) + (y.2 + β y.1).val -
        (embed (proj ((embed y.1, (0 : E)) + (y.2 + β y.1).val)), 0) +
      (β (proj ((embed y.1, (0 : E)) + (y.2 + β y.1).val))).val = y.2.val
    rw [hp, add_sub_cancel_left, ← AddSubgroup.coe_add, add_assoc, kernel_twice exp, add_zero]

theorem sectionEquiv_symm_apply (β : V → (proj (E := E)).ker) (y : V × (proj (E := E)).ker) :
    (sectionEquiv exp β).symm y = (embed y.1, 0) + (y.2 + β y.1).val := rfl

theorem proj_sectionEquiv_symm (β : V → (proj (E := E)).ker) (y : V × (proj (E := E)).ker) :
    proj ((sectionEquiv exp β).symm y) = y.1 := by
  rw [sectionEquiv_symm_apply, map_add, proj_val, add_zero]
  exact low_embed y.1

theorem sectionEquiv_symm_add (β : V → (proj (E := E)).ker) (y z : V × (proj (E := E)).ker) :
    (sectionEquiv exp β).symm (y + z) = (sectionEquiv exp β).symm y + (sectionEquiv exp β).symm z +
      (kernelLift E (carry y.1 z.1) + β y.1 + β z.1 + β (y.1 + z.1)).val := by
  simp only [sectionEquiv_symm_apply, Prod.fst_add, Prod.snd_add]
  set c := carry y.1 z.1
  have hK : y.2 + β y.1 + (z.2 + β z.1) + (kernelLift E c + β y.1 + β z.1 + β (y.1 + z.1)) =
      y.2 + z.2 + β (y.1 + z.1) + kernelLift E c := by
    have e : y.2 + β y.1 + (z.2 + β z.1) + (kernelLift E c + β y.1 + β z.1 + β (y.1 + z.1)) =
        y.2 + z.2 + β (y.1 + z.1) + kernelLift E c + (β y.1 + β y.1) + (β z.1 + β z.1) := by
      abel
    rw [e, kernel_twice exp, kernel_twice exp, add_zero, add_zero]
  have hW : ((embed y.1, (0 : E)) : W × E) + (embed z.1, 0) =
      (embed (y.1 + z.1), 0) + (up c, 0) := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add]
      exact embed_add _ _
    · simp only [Prod.snd_add, add_zero]
  have hC : ((up c, (0 : E)) : W × E) + (kernelLift E c).val = 0 := by
    change (up c, (0 : E)) + (up c, 0) = 0
    rw [Prod.mk_add_mk, up_twice, add_zero]
    rfl
  symm
  calc (embed y.1, (0 : E)) + (y.2 + β y.1).val + ((embed z.1, 0) + (z.2 + β z.1).val) +
        (kernelLift E c + β y.1 + β z.1 + β (y.1 + z.1)).val
      = ((embed y.1, (0 : E)) + (embed z.1, 0)) + (y.2 + β y.1 + (z.2 + β z.1) +
          (kernelLift E c + β y.1 + β z.1 + β (y.1 + z.1))).val := by
        simp only [AddSubgroup.coe_add]
        abel
    _ = (embed (y.1 + z.1), 0) + (y.2 + z.2 + β (y.1 + z.1)).val +
          (((up c, (0 : E)) : W × E) + (kernelLift E c).val) := by
        rw [hW, hK, AddSubgroup.coe_add]
        abel
    _ = (embed (y.1 + z.1), 0) + (y.2 + z.2 + β (y.1 + z.1)).val := by
        rw [hC, add_zero]

def sectionSubgroup (β : V → (proj (E := E)).ker) (zero : β 0 = 0) (i : Label)
    (L : AddSubgroup (W × E)) (shape : (projImage L : Set V) = plane i)
    (cocycle : ∀ u v, ortho i u → ortho i v →
      (kernelLift E (carry u v) + β u + β v + β (u + v)).val ∈ L) :
    AddSubgroup (V × (proj (E := E)).ker) where
  carrier := {y | (sectionEquiv exp β).symm y ∈ L}
  zero_mem' := by
    change (sectionEquiv exp β).symm 0 ∈ L
    rw [sectionEquiv_symm_apply]
    simp only [Prod.fst_zero, Prod.snd_zero, (show embed 0 = 0 by decide +kernel), zero, add_zero,
      ZeroMemClass.coe_zero, Prod.mk_zero_zero]
    exact L.zero_mem
  add_mem' := by
    intro y z hy hz
    have on (w : V × (proj (E := E)).ker) (hw : (sectionEquiv exp β).symm w ∈ L) : ortho i w.1 := by
      change w.1 ∈ plane i
      rw [← shape, ← proj_sectionEquiv_symm exp β w]
      exact ⟨_, hw, rfl⟩
    change (sectionEquiv exp β).symm (y + z) ∈ L
    rw [sectionEquiv_symm_add]
    exact L.add_mem (L.add_mem hy hz) (cocycle _ _ (on y hy) (on z hz))
  neg_mem' := by
    intro y hy
    have neg : -y = y := by
      apply neg_eq_of_add_eq_zero_right
      exact Prod.ext (twice _) (kernel_twice exp _)
    rw [neg]
    exact hy

variable [Finite E]

include exp in
theorem binary_of_section {H : Label → AddSubgroup (W × E)} (al : PlaneImages H)
    (β : V → (proj (E := E)).ker) (zero : β 0 = 0)
    (cocycle : ∀ i u v, ortho i u → ortho i v →
      kernelLift E (carry u v) + β u + β v + β (u + v) ∈ kerRestrict H i) :
    IsRepresentable 2 (logIndex 2 H) := by
  let U (i : Label) := sectionSubgroup exp β zero i (H i) (al i) (cocycle i)
  have mem (i : Label) (x : W × E) : sectionEquiv exp β x ∈ U i ↔ x ∈ H i := by
    change (sectionEquiv exp β).symm (sectionEquiv exp β x) ∈ H i ↔ _
    rw [Equiv.symm_apply_apply]
  have card (s : Finset Label) : Nat.card ↥(s.inf H) = Nat.card ↥(s.inf U) :=
    Nat.card_congr ((sectionEquiv exp β).subtypeEquiv fun x => by
      rw [mem_meet, mem_meet]
      simp only [mem])
  have eq : logIndex 2 H = logIndex 2 U := by
    funext s
    rw [logIndex, logIndex, Nat.card_congr (sectionEquiv exp β), card]
  rw [eq]
  apply of_exponent
  intro y
  rw [two_smul]
  exact Prod.ext (twice _) (kernel_twice exp _)

end B0051
