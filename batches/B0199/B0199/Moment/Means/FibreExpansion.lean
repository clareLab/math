module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace B0199.Moment.Means

open Finset

theorem sum_fibres_eq {Ω I : Type} [Fintype Ω] [Fintype I] [DecidableEq Ω] (B : I → Type)
    [∀ i, Fintype (B i)] (τ : ∀ i, B i → Ω) (κ : I → ℂ) (F : ∀ i, B i → ℂ) :
    ∑ a, ∑ i, κ i * ∑ t ∈ univ.filter (fun t => τ i t = a), F i t =
      ∑ i, κ i * ∑ t, F i t := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, Finset.sum_fiberwise]

theorem norm_sum_le_of_fibres {Ω I : Type} [Fintype Ω] [Fintype I] [DecidableEq Ω] (B : I → Type)
    [∀ i, Fintype (B i)] (τ : ∀ i, B i → Ω) (κ : I → ℂ) (F : ∀ i, B i → ℂ) (w : Ω → ℂ)
    (G : Finset Ω) (R : ℝ)
    (hG : ∀ a ∈ G, w a = ∑ i, κ i * ∑ t ∈ univ.filter (fun t => τ i t = a), F i t)
    (hw : ∀ a, ‖w a‖ ≤ R)
    (hbad : ∀ a ∉ G, ‖∑ i, κ i * ∑ t ∈ univ.filter (fun t => τ i t = a), F i t‖ ≤ R) :
    ‖∑ a, w a‖ ≤ 2 * R * (univ \ G).card + ∑ i, ‖κ i‖ * ‖∑ t, F i t‖ := by
  set E : Ω → ℂ := fun a => ∑ i, κ i * ∑ t ∈ univ.filter (fun t => τ i t = a), F i t
  have hG' : ∀ a ∈ G, w a = E a := hG
  have hbad' : ∀ a ∉ G, ‖E a‖ ≤ R := hbad
  have hsplit : ∑ a, w a = ∑ a, E a + ∑ a ∈ univ \ G, (w a - E a) := by
    have h1 : ∑ a, w a = ∑ a, (E a + (w a - E a)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    rw [h1, Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_sdiff (Finset.subset_univ G)]
    have h0 : ∑ a ∈ G, (w a - E a) = 0 :=
      Finset.sum_eq_zero fun a ha => by rw [hG' a ha, sub_self]
    rw [h0, add_zero]
  have hE : ∑ a, E a = ∑ i, κ i * ∑ t, F i t := sum_fibres_eq B τ κ F
  rw [hsplit, hE]
  have hb : ‖∑ a ∈ univ \ G, (w a - E a)‖ ≤ 2 * R * (univ \ G).card := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ a ∈ univ \ G, ‖w a - E a‖ ≤ 2 * R := by
      intro a ha
      have haG : a ∉ G := (Finset.mem_sdiff.mp ha).2
      calc ‖w a - E a‖ ≤ ‖w a‖ + ‖E a‖ := norm_sub_le _ _
        _ ≤ R + R := add_le_add (hw a) (hbad' a haG)
        _ = 2 * R := by ring
    calc ∑ a ∈ univ \ G, ‖w a - E a‖ ≤ ∑ _a ∈ univ \ G, 2 * R := Finset.sum_le_sum this
      _ = 2 * R * (univ \ G).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hm : ‖∑ i, κ i * ∑ t, F i t‖ ≤ ∑ i, ‖κ i‖ * ‖∑ t, F i t‖ :=
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => norm_mul _ _))
  calc ‖∑ i, κ i * ∑ t, F i t + ∑ a ∈ univ \ G, (w a - E a)‖
      ≤ ‖∑ i, κ i * ∑ t, F i t‖ + ‖∑ a ∈ univ \ G, (w a - E a)‖ := norm_add_le _ _
    _ ≤ _ := by linarith

end B0199.Moment.Means
