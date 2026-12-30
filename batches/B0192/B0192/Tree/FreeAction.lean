module

public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic

public section

namespace B0192

variable {G : Type*} [Group G] {M : Type*}

theorem freeGroup_induction {H : Type*} [Group H] [IsFreeGroup H] (P : H → Prop)
    (h₁ : P 1) (hg : ∀ i, P (IsFreeGroup.of i)) (hi : ∀ x, P x → P x⁻¹)
    (hm : ∀ x y, P x → P y → P (x * y)) (x : H) : P x := by
  obtain ⟨w, rfl⟩ := (IsFreeGroup.mulEquiv H).surjective x
  induction w with
  | one => rwa [map_one]
  | of i => exact hg i
  | inv_of _ h => rw [map_inv]; exact hi _ h
  | mul _ _ h h' => rw [map_mul]; exact hm _ _ h h'

theorem exists_equivariant_section_of_free (H : Subgroup G) [IsFreeGroup H]
    (P : G → M → Prop) (hn : ∀ x, ∃ m, P x m)
    (e : H → G → Equiv.Perm M)
    (he : ∀ h x m, P (h.val * x) (e h x m) ↔ P x m) :
    ∃ b : G → M, (∀ x, P x (b x)) ∧ ∀ i : IsFreeGroup.Generators H, ∀ x,
      b ((IsFreeGroup.of i).val * x) = e (IsFreeGroup.of i) x (b x) := by
  let a (h : H) : Equiv.Perm (G × M) :=
    { toFun := fun z => (h.val * z.1, e h z.1 z.2)
      invFun := fun z => (h.val⁻¹ * z.1, (e h (h.val⁻¹ * z.1)).symm z.2)
      left_inv := fun z => by simp
      right_inv := fun z => by simp }
  let t : H →* Equiv.Perm (G × M) := IsFreeGroup.lift fun i => a (IsFreeGroup.of i)
  have ht (i : IsFreeGroup.Generators H) : t (IsFreeGroup.of i) = a (IsFreeGroup.of i) :=
    IsFreeGroup.lift_of _ _
  have hp (h : H) (z : G × M) :
      (t h z).1 = h.val * z.1 ∧ (P (t h z).1 (t h z).2 ↔ P z.1 z.2) := by
    revert z
    induction h using freeGroup_induction with
    | h₁ => simp
    | hg i =>
      intro z
      rw [ht]
      exact ⟨rfl, he _ _ _⟩
    | hi h ih =>
      intro z
      have hh := ih (t h⁻¹ z)
      rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one,
        Equiv.Perm.one_apply] at hh
      exact ⟨(inv_mul_eq_iff_eq_mul.mpr hh.1).symm, hh.2.symm⟩
    | hm g h ih jh =>
      intro z
      rw [map_mul, Equiv.Perm.mul_apply, Subgroup.coe_mul]
      exact ⟨(ih _).1.trans (by rw [(jh _).1, mul_assoc]), (ih _).2.trans (jh _).2⟩
  let r (x : G) := (QuotientGroup.mk x⁻¹ : G ⧸ H).out⁻¹
  have hx (x : G) : x * (r x)⁻¹ ∈ H := by
    have hh := QuotientGroup.eq.mp (QuotientGroup.out_eq' (↑x⁻¹ : G ⧸ H)).symm
    simpa [r] using hh
  let d (x : G) : H := ⟨_, hx x⟩
  choose m hm using hn
  let z (x : G) := t (d x) (r x, m (r x))
  have hz (x : G) : (z x).1 = x := (hp _ _).1.trans (inv_mul_cancel_right x (r x))
  refine ⟨fun x => (z x).2, fun x => ?_, fun i x => ?_⟩
  · have hh : P (z x).1 (z x).2 := (hp _ _).2.mpr (hm _)
    rwa [hz] at hh
  let h := IsFreeGroup.of i
  have hr : r (h.val * x) = r x := by
    unfold r
    rw [mul_inv_rev, QuotientGroup.mk_mul_of_mem _ (H.inv_mem h.2)]
  have hd : d (h.val * x) = h * d x := by
    apply Subtype.ext
    change h.val * x * (r (h.val * x))⁻¹ = h.val * (x * (r x)⁻¹)
    rw [hr, mul_assoc]
  have hstep : z (h.val * x) = a h (z x) := by
    unfold z
    rw [hd, hr, map_mul, Equiv.Perm.mul_apply, show t h = a h from ht i]
  change (z (h.val * x)).2 = e h x (z x).2
  rw [hstep]
  exact congrArg (fun y => e h y (z x).2) (hz x)

end B0192
