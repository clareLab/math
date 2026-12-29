module

public import B0188.ProP.AugmentationSpan

@[expose] public section

open B0176 B0183

namespace B0188

universe u v

variable {k : Type u} [Field k] {Y : Type v} [AddCommGroup Y] [Module k Y]

theorem exists_generators_modulo (P : Set Y) (K : Submodule k Y) (r : ℝ)
    (h : ∀ {l : ℕ}, r < l → ∀ u : Fin l → Y, (∀ j, u j ∈ P) →
      ∃ d ≠ (0 : Fin l → k), ∑ j, d j • u j ∈ K) :
    ∃ (l : ℕ) (u : Fin l → Y), (l : ℝ) ≤ r ∧
      ∀ y ∈ P, ∃ d : Fin l → k, y - ∑ j, d j • u j ∈ K := by
  classical
  let S : Set ℕ := {l | ∃ u : Fin l → Y, (∀ j, u j ∈ P) ∧
    ∀ d : Fin l → k, ∑ j, d j • u j ∈ K → d = 0}
  have h0 : 0 ∈ S := ⟨fun _ => 0, fun j => Fin.elim0 j, fun _ _ => Subsingleton.elim _ _⟩
  have hb (l : ℕ) (hl : l ∈ S) : (l : ℝ) ≤ r := by
    obtain ⟨u, hu, hi⟩ := hl
    by_contra! hlt
    obtain ⟨d, hd, he⟩ := h hlt u hu
    exact hd (hi d he)
  obtain ⟨m, hm⟩ := exists_nat_gt r
  have hbd : BddAbove S := ⟨m, fun {l} hl => Nat.cast_le.mp ((hb l hl).trans hm.le)⟩
  let l := sSup S
  have hl : l ∈ S := Nat.sSup_mem ⟨0, h0⟩ hbd
  obtain ⟨u, hu, hi⟩ := hl
  refine ⟨l, u, hb _ ⟨_, hu, hi⟩, fun y hy => ?_⟩
  let v : Fin (l + 1) → Y := Fin.cons y u
  have hv : ∀ j, v j ∈ P := by
    intro j
    cases j using Fin.cases with
    | zero => simpa [v] using hy
    | succ i => simpa [v] using hu i
  have hn : ¬ ∀ d : Fin (l + 1) → k, ∑ j, d j • v j ∈ K → d = 0 :=
    fun he => Nat.not_succ_le_self l (le_csSup hbd (show l + 1 ∈ S from ⟨v, hv, he⟩))
  push Not at hn
  obtain ⟨d, hd, hne⟩ := hn
  simp only [Fin.sum_univ_succ, v, Fin.cons_zero, Fin.cons_succ] at hd
  have hd0 : d 0 ≠ 0 := by
    intro e
    rw [e, zero_smul, zero_add] at hd
    have hh := hi (fun j => d j.succ) hd
    exact hne (funext fun j => Fin.cases e (fun i => congrFun hh i) j)
  refine ⟨fun j => -((d 0)⁻¹ * d j.succ), ?_⟩
  have he := K.smul_mem (d 0)⁻¹ hd
  rw [smul_add, inv_smul_smul₀ hd0, Finset.smul_sum] at he
  simpa only [neg_smul, Finset.sum_neg_distrib, sub_neg_eq_add, mul_smul] using he

end B0188
