module

public import B0188.ProP.TensorInduction
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis

@[expose] public section

noncomputable section

namespace B0188

open PiTensorProduct Module

variable {G : Type*} [Group G] (H : Subgroup G)
  {k V α : Type*} [Field k] [AddCommGroup V] [Module k V]
  (ρ : H →* Module.End k V) (b : Basis α k V) [Finite (G ⧸ H)]

def inducedBasis : Basis (G ⧸ H → α) k (PiTensorProduct k (fun _ : G ⧸ H => V)) :=
  Basis.piTensorProduct (fun _ => b)

theorem inducedBasis_apply (x : G ⧸ H → α) :
    inducedBasis H b x = tprod k (fun i => b (x i)) :=
  Basis.piTensorProduct_apply _ _

theorem tensorInduction_basis (g : G) (x : G ⧸ H → α) (r : H → α → α)
    (hr : ∀ h j, ρ h (b j) = b (r h j)) :
    tensorInduction H ρ g (inducedBasis H b x) =
      inducedBasis H b (fun i => r (cosetCocycle H g i) (x (g⁻¹ • i))) := by
  rw [inducedBasis_apply, inducedBasis_apply]
  exact (tensorAction_tprod H ρ g _).trans
    (congrArg (tprod k (s := fun _ : G ⧸ H => V)) (funext fun i => hr _ _))

variable (W : Subgroup G) [hw : W.Normal]

omit [Finite (G ⧸ H)] in
theorem cosetCocycle_mem (g : G) (hg : g ∈ W) (hle : W ≤ H) (i : G ⧸ H) :
    g⁻¹ • i = i ∧ (cosetCocycle H g i).val ∈ W := by
  have he : i = g⁻¹ • i := by
    have hh := hw.conj_mem' _ (W.inv_mem hg) i.out
    have hx : (QuotientGroup.mk i.out : G ⧸ H) = QuotientGroup.mk (g⁻¹ * i.out) :=
      QuotientGroup.eq.mpr (hle (by rw [← mul_assoc]; exact hh))
    change (QuotientGroup.mk i.out : G ⧸ H) = g⁻¹ • QuotientGroup.mk i.out at hx
    rwa [QuotientGroup.out_eq'] at hx
  refine ⟨he.symm, ?_⟩
  change i.out⁻¹ * (g * (g⁻¹ • i).out) ∈ W
  rw [← he, ← mul_assoc]
  exact hw.conj_mem' _ hg _

omit [Finite (G ⧸ H)] in
theorem tensorInduction_kernel (hle : W ≤ H) (hρ : ∀ h : H, h.val ∈ W → ρ h = 1)
    (g : G) (hg : g ∈ W) : tensorInduction H ρ g = 1 := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  change tensorAction H ρ g (tprod k x) = tprod k x
  rw [tensorAction_tprod]
  apply congrArg (tprod k (s := fun _ : G ⧸ H => V))
  funext i
  obtain ⟨hi, hc⟩ := cosetCocycle_mem H W g hg hle i
  rw [hρ _ hc, hi, one_apply_eq_self]

theorem tensorInduction_stabilizer (r : H → α → α) (hr : ∀ h j, ρ h (b j) = b (r h j))
    (hf : ∀ h j, r h j = j → h.val ∈ W) (p : ℕ) (hp : ∀ g : G, g ^ p ∈ W → g ∈ H)
    (x : G ⧸ H → α) (g : G) (hg : ∃ n : ℕ, g ^ (p ^ n) ∈ W)
    (hx : tensorInduction H ρ g (inducedBasis H b x) = inducedBasis H b x) : g ∈ W := by
  obtain ⟨n, hn⟩ := hg
  induction n generalizing g with
  | zero => simpa using hn
  | succ n ih =>
    have hpow : g ^ p ∈ W := by
      apply ih
      swap
      · rwa [← pow_mul, ← pow_succ']
      · rw [map_pow]
        suffices ∀ m : ℕ, (tensorInduction H ρ g ^ m) (inducedBasis H b x) =
            inducedBasis H b x from this p
        intro m
        induction m with
        | zero => simp
        | succ m hm => rw [pow_succ, mul_apply_eq_comp, hx, hm]
    let i := (QuotientGroup.mk (1 : G) : G ⧸ H)
    have hi : g⁻¹ • i = i := by
      change QuotientGroup.mk (g⁻¹ * 1) = (QuotientGroup.mk (1 : G) : G ⧸ H)
      rw [mul_one, QuotientGroup.eq]
      simpa using hp g hpow
    rw [tensorInduction_basis H ρ b g x r hr] at hx
    have hh : r (cosetCocycle H g i) (x (g⁻¹ • i)) = x i :=
      congrFun ((inducedBasis H b).injective hx) i
    rw [hi] at hh
    have hm := hf _ _ hh
    change i.out⁻¹ * (g * (g⁻¹ • i).out) ∈ W at hm
    rw [hi] at hm
    have ht := hw.mem_comm hm
    rwa [mul_inv_cancel_right] at ht

end B0188
