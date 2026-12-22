module

public import B0045.Images
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index

@[expose] public section

namespace B0045

open Statements

theorem nsmulRange_eq_nsmulKernel (k : ℕ) [NeZero (k ^ 2)] :
    nsmulRange (M := ZMod (k ^ 2)) k = nsmulKernel k := by
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => NeZero.ne (k ^ 2) (by simp [h])
  refine le_antisymm (fun x hx => ?_) (fun x hx => ?_)
  · obtain ⟨y, rfl⟩ := mem_nsmulRange.mp hx
    rw [mem_nsmulKernel, smul_smul, nsmul_eq_mul, ← sq, ZMod.natCast_self, zero_mul]
  · rw [mem_nsmulKernel] at hx
    rw [mem_nsmulRange]
    rw [← ZMod.natCast_zmod_val x, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hx
    have hx' : k * k ∣ k * x.val := by rw [← sq]; exact hx
    obtain ⟨m, hm⟩ := Nat.dvd_of_mul_dvd_mul_left hk hx'
    refine ⟨m, ?_⟩
    rw [← ZMod.natCast_zmod_val x, hm, nsmul_eq_mul, Nat.cast_mul]

theorem card_nsmulRange_inf (k : ℕ) [NeZero (k ^ 2)] :
    Nat.card ↥(nsmulRange (M := ZMod (k ^ 2)) k ⊓ nsmulKernel k) = k := by
  have h : Nat.card ↥(nsmulKernel (M := ZMod (k ^ 2)) k) *
      Nat.card ↥(nsmulRange (M := ZMod (k ^ 2)) k) = Nat.card (ZMod (k ^ 2)) :=
    AddSubgroup.card_ker_mul_card_range _
  rw [Nat.card_zmod, nsmulRange_eq_nsmulKernel] at h
  rw [nsmulRange_eq_nsmulKernel, inf_idem]
  exact Nat.mul_self_inj.mp (h.trans (sq k))

end B0045
