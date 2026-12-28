module

public import B0041.Statements.Main
public import Mathlib.GroupTheory.NoncommPiCoprod
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.GroupTheory.Perm.Support

@[expose] public section

namespace B0041

open Finset Statements

variable {X : Type*} {d : ℕ}

def zAct (t : Fin d → Equiv.Perm X) (ht : PairwiseCommuting t) :
    (Fin d → Multiplicative ℤ) →* Equiv.Perm X :=
  MonoidHom.noncommPiCoprod (fun i => zpowersHom (Equiv.Perm X) (t i)) (by
    intro i j _ x y
    have hc : Commute (t i) (t j) := ht i j
    simpa only [zpowersHom_apply] using hc.zpow_zpow _ _)

variable (t : Fin d → Equiv.Perm X) (ht : PairwiseCommuting t)

theorem zAct_single (i : Fin d) (n : ℤ) :
    zAct t ht (Pi.mulSingle i (Multiplicative.ofAdd n)) = t i ^ n := by
  simp [zAct]

theorem zAct_comm (a b : Fin d → Multiplicative ℤ) :
    zAct t ht a * zAct t ht b = zAct t ht b * zAct t ht a := by
  rw [← map_mul, ← map_mul, mul_comm]

theorem zAct_pow_comm (i : Fin d) (n : ℕ) (a : Fin d → Multiplicative ℤ) (x : X) :
    (t i ^ n) (zAct t ht a x) = zAct t ht a ((t i ^ n) x) := by
  have h := zAct_comm t ht (Pi.mulSingle i (Multiplicative.ofAdd (n : ℤ))) a
  rw [zAct_single, zpow_natCast] at h
  rw [← Equiv.Perm.mul_apply, h, Equiv.Perm.mul_apply]

variable [Fintype X]

open Classical in
noncomputable def orbitFin (x : X) : Finset X :=
  univ.filter fun y => ∃ m, zAct t ht m x = y

theorem mem_orbitFin {x y : X} : y ∈ orbitFin t ht x ↔ ∃ m, zAct t ht m x = y := by
  simp [orbitFin]

theorem self_mem_orbitFin (x : X) : x ∈ orbitFin t ht x :=
  (mem_orbitFin t ht).2 ⟨1, by simp⟩

theorem orbitFin_eq_of_mem {x y : X} (h : y ∈ orbitFin t ht x) :
    orbitFin t ht y = orbitFin t ht x := by
  obtain ⟨m, rfl⟩ := (mem_orbitFin t ht).1 h
  ext z
  simp only [mem_orbitFin]
  constructor
  · rintro ⟨m', rfl⟩
    exact ⟨m' * m, by rw [map_mul, Equiv.Perm.mul_apply]⟩
  · rintro ⟨m', rfl⟩
    refine ⟨m' * m⁻¹, ?_⟩
    rw [map_mul, Equiv.Perm.mul_apply, map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_apply]

theorem zAct_mem_orbitFin {x y : X} (h : y ∈ orbitFin t ht x) (m : Fin d → Multiplicative ℤ) :
    zAct t ht m y ∈ orbitFin t ht x := by
  rw [← orbitFin_eq_of_mem t ht h]
  exact (mem_orbitFin t ht).2 ⟨m, rfl⟩

theorem pow_mem_orbitFin {x y : X} (h : y ∈ orbitFin t ht x) (i : Fin d) (n : ℕ) :
    (t i ^ n) y ∈ orbitFin t ht x := by
  have := zAct_mem_orbitFin t ht h (Pi.mulSingle i (Multiplicative.ofAdd (n : ℤ)))
  rwa [zAct_single, zpow_natCast] at this

theorem card_orbitFin_dvd (k : ℕ) [NeZero k] (x : X) (hx : ∀ i, (t i ^ k) x = x) :
    (orbitFin t ht x).card ∣ k ^ d := by
  classical
  let _ : MulAction (Fin d → Multiplicative ℤ) X := MulAction.compHom X (zAct t ht)
  let ρ : (Fin d → Multiplicative ℤ) →* (Fin d → Multiplicative (ZMod k)) :=
    { toFun := fun m i => Multiplicative.ofAdd ((Multiplicative.toAdd (m i) : ℤ) : ZMod k)
      map_one' := by
        funext i
        simp
      map_mul' := by
        intro a b
        funext i
        simp [Int.cast_add] }
  have hρ : Function.Surjective ρ := by
    intro y
    refine ⟨fun i => Multiplicative.ofAdd ((Multiplicative.toAdd (y i)).val : ℤ), ?_⟩
    funext i
    simp [ρ]
  have hidx : ρ.ker.index = k ^ d := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hρ, Subgroup.card_top, Nat.card_pi]
    simp [Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod k) ≃ ZMod k)]
  have hker : ρ.ker ≤ MulAction.stabilizer (Fin d → Multiplicative ℤ) x := by
    intro m hm
    rw [MonoidHom.mem_ker] at hm
    have hm' : ∀ i, ((Multiplicative.toAdd (m i) : ℤ) : ZMod k) = 0 := by
      intro i
      have := congrFun hm i
      simpa [ρ] using this
    rw [← Finset.univ_prod_mulSingle m]
    refine prod_mem fun i _ => ?_
    rw [MulAction.mem_stabilizer_iff]
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ k).1 (hm' i)
    have hmi : m i = Multiplicative.ofAdd ((k : ℤ) * c) := by
      rw [← hc]
      rfl
    show zAct t ht (Pi.mulSingle i (m i)) x = x
    rw [hmi, zAct_single, zpow_mul, zpow_natCast]
    exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self (hx i) c
  have horb : (orbitFin t ht x).card =
      (MulAction.stabilizer (Fin d → Multiplicative ℤ) x).index := by
    have hset : MulAction.orbit (Fin d → Multiplicative ℤ) x = ↑(orbitFin t ht x) := by
      ext y
      rw [MulAction.mem_orbit_iff, Finset.mem_coe, mem_orbitFin]
      rfl
    rw [Subgroup.index, ← Nat.card_congr (MulAction.orbitEquivQuotientStabilizer _ x), hset,
      Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [horb, ← hidx]
  exact Subgroup.index_dvd_of_le hker

end B0041
