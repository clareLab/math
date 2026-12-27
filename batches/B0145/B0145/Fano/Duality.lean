module

public import B0017.FanoPlane
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace B0145.Fano

open B0017.Z4Cube Finset Module

noncomputable section

def planeSum {M : Type*} [AddCommMonoid M] (x : Label) (β : V → M) : M :=
  ∑ u ∈ univ.filter (fun u => ortho x u ∧ u ≠ 0), β u

variable {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]

theorem self_add_self (m : M) : m + m = 0 := by
  rw [← two_smul (ZMod 2) m, show (2 : ZMod 2) = 0 by decide, zero_smul]

theorem solvable_or_dual (U : Label → Submodule (ZMod 2) M) (T : Submodule (ZMod 2) M)
    (k : Label) (τ : Label → M) :
    (∃ β : V → M, ∃ t ∈ T, ∀ x, planeSum x β + (if x = k then t else 0) + τ x ∈ U x) ∨
    ∃ l : Label → Dual (ZMod 2) M, (∀ x, ∀ m ∈ U x, l x m = 0) ∧ (∀ m ∈ T, l k m = 0) ∧
      (∀ a m, ∑ x ∈ line a, l x m = 0) ∧ ∑ x, l x (τ x) ≠ 0 := by
  classical
  let L : (V → M) →ₗ[ZMod 2] (Label → M) :=
    LinearMap.pi fun x => ∑ u ∈ univ.filter (fun u => ortho x u ∧ u ≠ 0), LinearMap.proj u
  have hL : ∀ β x, L β x = planeSum x β := fun β x => by
    simp only [L, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.proj_apply, planeSum]
  let S := LinearMap.range L ⊔ T.map (LinearMap.single (ZMod 2) (fun _ : Label => M) k) ⊔
    Submodule.pi Set.univ U
  have key : ∀ a b : M, a + (a + b) = b := fun a b => by
    rw [← add_assoc, self_add_self, zero_add]
  by_cases mem : τ ∈ S
  · left
    obtain ⟨y, hy, z, hz, eq⟩ := Submodule.mem_sup.mp mem
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨β, rfl⟩ := LinearMap.mem_range.mp ha
    obtain ⟨t, ht, rfl⟩ := Submodule.mem_map.mp hb
    refine ⟨β, t, ht, fun x => ?_⟩
    have hx := congrFun eq x
    have hzx : z x ∈ U x := (Submodule.mem_pi.mp hz) x (Set.mem_univ x)
    rw [Pi.add_apply, Pi.add_apply, hL, LinearMap.single_apply, Pi.single_apply] at hx
    rw [← hx, key]
    exact hzx
  · right
    obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem mem inferInstance
    have hzero : ∀ y ∈ S, f y = 0 := fun y hy => by
      have h : f y ∈ S.map f := Submodule.mem_map_of_mem hy
      rw [hmap] at h
      exact (Submodule.mem_bot _).mp h
    let l : Label → Dual (ZMod 2) M := fun x =>
      f.comp (LinearMap.single (ZMod 2) (fun _ : Label => M) x)
    have sum_eq : ∀ v : Label → M, f v = ∑ x, l x (v x) := fun v => by
      conv_lhs => rw [← Finset.univ_sum_single v]
      rw [map_sum]
      rfl
    refine ⟨l, fun x m hm => ?_, fun m hm => ?_, fun a m => ?_, by rwa [← sum_eq]⟩
    · change f (Pi.single x m) = 0
      apply hzero
      apply Submodule.mem_sup_right
      rw [Submodule.mem_pi]
      intro y _
      by_cases h : y = x
      · rw [h, Pi.single_eq_same]
        exact hm
      · rw [Pi.single_eq_of_ne h]
        exact (U y).zero_mem
    · change f (Pi.single k m) = 0
      apply hzero
      exact Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_map_of_mem hm))
    · have h0 := hzero (L (Pi.single (normal a) m))
        (Submodule.mem_sup_left (Submodule.mem_sup_left (LinearMap.mem_range_self L _)))
      rw [sum_eq] at h0
      have term : ∀ x, l x (L (Pi.single (normal a) m) x) =
          if ortho x (normal a) then l x m else 0 := fun x => by
        rw [hL, planeSum, Finset.sum_congr rfl (fun u _ => Pi.single_apply (normal a) m u),
          Finset.sum_ite_eq']
        by_cases h : ortho x (normal a)
        · rw [ite_eq_left (mem_filter.mpr ⟨mem_univ _, h, normal_ne a⟩), ite_eq_left h]
        · rw [ite_eq_right (fun hm => h (mem_filter.mp hm).2.1), ite_eq_right h, map_zero]
      simp only [term] at h0
      rw [← Finset.sum_filter] at h0
      exact h0

end

end B0145.Fano
