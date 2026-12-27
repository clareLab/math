module

public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.RepresentationTheory.Basic

@[expose] public section

namespace B0169

open Finset

variable {F G U X : Type*} [Field F] [Group G] [AddCommGroup U] [Module F U]

theorem exists_eq_sub_of_cocycle [Finite G] [MulAction G X] [Fintype X] [DecidableEq X]
    (ρ : Representation F G U) (π : X → U →ₗ[F] U) (hsum : ∀ u, ∑ k, π k u = u)
    (horth : ∀ k j u, π k (π j u) = if k = j then π j u else 0)
    (hρ : ∀ g k u, π (g • k) (ρ g u) = ρ g (π k u)) (x₀ : X)
    (htrans : ∀ k, ∃ g : G, g • x₀ = k)
    (hH : (Nat.card (MulAction.stabilizer G x₀) : F) ≠ 0) (c : G → U)
    (hc : ∀ σ τ, c (σ * τ) = c σ + ρ σ (c τ)) :
    ∃ a, ∀ σ, c σ = ρ σ a - a := by
  choose g hg using htrans
  set H := MulAction.stabilizer G x₀
  have : Fintype H := Fintype.ofFinite H
  set n : F := (Fintype.card H : F)
  have hn : n ≠ 0 := by
    simpa [n, Nat.card_eq_fintype_card] using hH
  set y : U := -(n⁻¹ • ∑ h : H, π x₀ (c h))
  have hπ₀ : ∀ v, π x₀ (π x₀ v) = π x₀ v := fun v => by
    simp [horth]
  have hy : π x₀ y = y := by
    simp only [y, map_neg, map_smul, map_sum, hπ₀]
  have hHy : ∀ h : H, ρ h y - y = π x₀ (c h) := by
    intro h
    have hx : (h : G) • x₀ = x₀ := h.2
    have e1 : ∀ v, ρ h (π x₀ v) = π x₀ (ρ h v) := fun v => by
      have := hρ h x₀ v
      rw [hx] at this
      exact this.symm
    have e2 : ∑ h' : H, π x₀ (c ((h : G) * h')) = ∑ h' : H, π x₀ (c h') :=
      Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun _ => rfl
    have e3 : ∑ _h' : H, π x₀ (c h) = n • π x₀ (c h) := by
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul F]
    have e4 : ∀ h' : H, π x₀ (ρ h (c h')) = π x₀ (c ((h : G) * h')) - π x₀ (c h) :=
      fun h' => by
        rw [hc, map_add]
        abel
    have e5 : ρ h y = -(n⁻¹ • ∑ h' : H, π x₀ (ρ h (c h'))) := by
      simp only [y, map_neg, map_smul, map_sum, e1]
    rw [e5]
    simp only [e4, Finset.sum_sub_distrib, e2, e3, smul_sub, smul_smul, inv_mul_cancel₀ hn,
      one_smul, y]
    abel
  set a : U := ∑ k, (ρ (g k) y - π k (c (g k)))
  have hgy : ∀ k, π k (ρ (g k) y) = ρ (g k) y := fun k => by
    have := hρ (g k) x₀ y
    rw [hg k, hy] at this
    exact this
  have hcomp : ∀ k, π k a = ρ (g k) y - π k (c (g k)) := fun k => by
    simp only [a, map_sum, map_sub]
    rw [Finset.sum_sub_distrib]
    congr 1
    · rw [Fintype.sum_eq_single k fun k' hk' => ?_]
      · exact hgy k
      · rw [← hgy k', horth]
        simp [Ne.symm hk']
    · rw [Fintype.sum_eq_single k fun k' hk' => ?_]
      · simp [horth]
      · rw [horth]
        simp [Ne.symm hk']
  refine ⟨a, fun σ => ?_⟩
  have key : ∀ k, π k (ρ σ a - a - c σ) = 0 := by
    intro k
    set j := σ⁻¹ • k
    have hj : σ • j = k := smul_inv_smul σ k
    set h : G := (g k)⁻¹ * σ * g j
    have hh : h • x₀ = x₀ := by
      rw [mul_smul, mul_smul, hg j, hj, inv_smul_eq_iff]
      exact (hg k).symm
    have hgh : g k * h = σ * g j := by
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
    have hHy' := hHy ⟨h, hh⟩
    have e1 : π k (ρ σ a) = ρ σ (π j a) := by
      have := hρ σ j a
      rwa [hj] at this
    have e2 : ρ σ (ρ (g j) y) = ρ (g k) y + π k (ρ (g k) (c h)) := by
      rw [← mul_apply_eq_comp, ← map_mul, ← hgh, map_mul, mul_apply_eq_comp]
      rw [show ρ h y = y + π x₀ (c h) by rw [← hHy']; abel, map_add]
      have := hρ (g k) x₀ (c h)
      rw [hg k] at this
      rw [this]
    have e3 : c (g k) + ρ (g k) (c h) = c σ + ρ σ (c (g j)) := by
      rw [← hc, ← hc, hgh]
    have e4 : ρ σ (π j (c (g j))) = π k (ρ σ (c (g j))) := by
      have := hρ σ j (c (g j))
      rw [hj] at this
      exact this.symm
    have e5 := congrArg (π k) e3
    rw [map_add, map_add] at e5
    have e6 : π k (ρ (g k) (c h)) = π k (c σ) + π k (ρ σ (c (g j))) - π k (c (g k)) := by
      rw [← e5]
      abel
    rw [map_sub, map_sub, e1, hcomp j, map_sub, e2, e4, hcomp k, e6]
    abel
  have hz : ρ σ a - a - c σ = 0 := by
    rw [← hsum (ρ σ a - a - c σ)]
    exact Finset.sum_eq_zero fun k _ => key k
  exact (sub_eq_zero.1 hz).symm

theorem smul_sum_quotient_out (ρ : Representation F G U) (H : Subgroup G) [Fintype (G ⧸ H)]
    (u : U) (hu : ∀ h ∈ H, ρ h u = u) (σ : G) :
    ρ σ (∑ q : G ⧸ H, ρ q.out u) = ∑ q : G ⧸ H, ρ q.out u := by
  have e : ∀ q : G ⧸ H, ρ σ (ρ q.out u) = ρ (σ • q).out u := by
    intro q
    have hq : ((σ * q.out : G) : G ⧸ H) = σ • q := by
      rw [← smul_eq_mul, ← MulAction.Quotient.smul_mk, QuotientGroup.out_eq']
    have hmem : (σ • q).out⁻¹ * (σ * q.out) ∈ H := by
      rw [← QuotientGroup.eq, hq, QuotientGroup.out_eq']
    rw [← mul_apply_eq_comp, ← map_mul]
    rw [← mul_inv_cancel_left (σ • q).out (σ * q.out), map_mul, mul_apply_eq_comp,
      hu _ hmem]
  rw [map_sum]
  simp only [e]
  exact Equiv.sum_comp (MulAction.toPerm σ) (fun q : G ⧸ H => ρ q.out u)

theorem sum_quotient_out_sub_mem (ρ : Representation F G U) (H : Subgroup G) [Fintype (G ⧸ H)]
    (A : Submodule F U) (u : U) (hu : ∀ g, ρ g u - u ∈ A) :
    ∑ q : G ⧸ H, ρ q.out u - (Fintype.card (G ⧸ H) : F) • u ∈ A := by
  rw [Nat.cast_smul_eq_nsmul, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_sub_distrib]
  exact A.sum_mem fun q _ => hu q.out

end B0169
