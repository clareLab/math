module

public import B0076.MixedCharpoly.Interlacing
public import B0076.MixedCharpoly.NormBound

@[expose] public section

namespace B0076

open Polynomial Matrix Function
open scoped ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]

theorem evalAt_ne_zero_of_roots_le {N : ℕ} {F : Fin N → Matrix n n ℂ} {ρ : ℝ}
    (h : ∀ w : ℂ, (mixedCharpoly F).IsRoot w → w.im = 0 ∧ w.re ≤ ρ) :
    ∀ x : ℝ, ρ < x → evalAt (prodOneSubPderiv (List.finRange N) (detPoly 0 F)) x 0 ≠ 0 := by
  intro x hx h0
  have hr : (mixedCharpoly F).IsRoot (x : ℂ) := by
    rw [IsRoot, mixedCharpoly, eval_specializeVars]
    exact h0
  have := (h _ hr).2
  simp at this
  linarith

theorem evalAt_ne_zero_perm_iff {N : ℕ} (F : Fin N → Matrix n n ℂ) (i₀ : Fin N) {ρ : ℝ} :
    (∀ x : ℝ, ρ < x → evalAt (prodOneSubPderiv (List.finRange N) (detPoly 0 F)) x 0 ≠ 0) ↔
      ∀ x : ℝ, ρ < x → evalAt (prodOneSubPderiv (i₀ :: (List.finRange N).erase i₀)
        (detPoly 0 F)) x 0 ≠ 0 := by
  rw [prodOneSubPderiv_perm (List.perm_cons_erase (List.mem_finRange i₀))]

theorem exists_summand_root_bound_fin [Nonempty n] {N : ℕ} {F : Fin N → Matrix n n ℂ}
    (hF : ∀ k, (F k).PosSemidef) (i₀ : Fin N) {Ω : Type} [Fintype Ω] {t : Ω → ℝ}
    (ht : ∀ ω, 0 ≤ t ω) (ht1 : ∑ ω, t ω = 1) {B : Ω → Matrix n n ℂ}
    (hB : ∀ ω, (B ω).PosSemidef) (hFi : F i₀ = ∑ ω, (t ω : ℂ) • B ω) {ρ : ℝ}
    (hρ : ∀ x : ℝ, ρ < x → evalAt (prodOneSubPderiv (List.finRange N) (detPoly 0 F)) x 0 ≠ 0) :
    ∃ ω, 0 < t ω ∧ ∀ x : ℝ, ρ < x →
      evalAt (prodOneSubPderiv (List.finRange N) (detPoly 0 (update F i₀ (B ω)))) x 0 ≠ 0 := by
  have hL : i₀ ∉ (List.finRange N).erase i₀ := (List.nodup_finRange N).not_mem_erase
  rw [evalAt_ne_zero_perm_iff F i₀] at hρ
  rw [show F = update F i₀ (∑ ω, (t ω : ℂ) • B ω) by rw [← hFi, update_eq_self]] at hρ
  obtain ⟨ω, hω, h⟩ := exists_summand_root_bound hF i₀ hL ht ht1 hB hρ
  exact ⟨ω, hω, (evalAt_ne_zero_perm_iff _ i₀).mpr h⟩

theorem exists_choice_posSemidef_sum (n : Type) [Fintype n] [DecidableEq n] (m : ℕ)
    (Ω : Fin m → Type) [∀ i, Fintype (Ω i)] (p : ∀ i, Ω i → ℝ) (X : ∀ i, Ω i → Matrix n n ℂ)
    (ε : ℝ) (hp : ∀ i ω, 0 ≤ p i ω) (hp1 : ∀ i, ∑ ω, p i ω = 1)
    (hX : ∀ i ω, (X i ω).PosSemidef)
    (hE : ((1 : Matrix n n ℂ) - ∑ i, ∑ ω, (p i ω : ℂ) • X i ω).PosSemidef)
    (htr : ∀ i, ∑ ω, p i ω * (X i ω).trace.re ≤ ε) :
    ∃ ω : ∀ i, Ω i, (∀ i, 0 < p i (ω i)) ∧
      (((1 + Real.sqrt ε) ^ 2 : ℝ) • (1 : Matrix n n ℂ) - ∑ i, X i (ω i)).PosSemidef := by
  have hex : ∀ i, ∃ ω, 0 < p i ω := by
    intro i
    by_contra h
    simp only [not_exists, not_lt] at h
    have : ∑ ω, p i ω = 0 := Finset.sum_eq_zero fun ω _ => le_antisymm (h ω) (hp i ω)
    rw [hp1 i] at this
    exact one_ne_zero this
  choose ω₀ hω₀ using hex
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨ω₀, hω₀, posSemidef_of_isEmpty _⟩
  have htrX : ∀ i ω, 0 ≤ (X i ω).trace.re := fun i ω =>
    (Complex.nonneg_iff.mp (hX i ω).trace_nonneg).1
  have hρ0 : (0 : ℝ) ≤ (1 + Real.sqrt ε) ^ 2 := sq_nonneg _
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    refine ⟨ω₀, hω₀, ?_⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    exact PosSemidef.one.smul hρ0
  have hε0 : 0 ≤ ε := le_trans (Finset.sum_nonneg fun ω _ =>
    mul_nonneg (hp ⟨0, hm⟩ ω) (htrX ⟨0, hm⟩ ω)) (htr ⟨0, hm⟩)
  rcases hε0.eq_or_lt with hε | hε
  · refine ⟨ω₀, hω₀, ?_⟩
    have hzero : ∀ i, X i (ω₀ i) = 0 := by
      intro i
      have hsum : ∑ ω, p i ω * (X i ω).trace.re = 0 :=
        le_antisymm ((htr i).trans_eq hε.symm)
          (Finset.sum_nonneg fun ω _ => mul_nonneg (hp i ω) (htrX i ω))
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun ω _ =>
        mul_nonneg (hp i ω) (htrX i ω)).mp hsum (ω₀ i) (Finset.mem_univ _)
      have hre : (X i (ω₀ i)).trace.re = 0 :=
        (mul_eq_zero.mp hterm).resolve_left (hω₀ i).ne'
      have him : (X i (ω₀ i)).trace.im = 0 :=
        (Complex.nonneg_iff.mp (hX i (ω₀ i)).trace_nonneg).2.symm
      exact (hX i (ω₀ i)).trace_eq_zero_iff.mp (Complex.ext hre him)
    simp only [hzero, Finset.sum_const_zero, sub_zero]
    exact PosSemidef.one.smul hρ0
  have hτ : 0 ≤ (trace (1 - ∑ i, ∑ ω, (p i ω : ℂ) • X i ω)).re :=
    (Complex.nonneg_iff.mp hE.trace_nonneg).1
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ,
      N = ⌈(trace (1 - ∑ i, ∑ ω, (p i ω : ℂ) • X i ω)).re / ε⌉₊ + 1 := ⟨_, rfl⟩
  have hNpos : (0 : ℝ) < N := by
    rw [hNdef]
    positivity
  have hNε : (trace (1 - ∑ i, ∑ ω, (p i ω : ℂ) • X i ω)).re / N ≤ ε := by
    rw [div_le_iff₀ hNpos]
    have h1 := Nat.le_ceil ((trace (1 - ∑ i, ∑ ω, (p i ω : ℂ) • X i ω)).re / ε)
    rw [div_le_iff₀ hε] at h1
    have h2 : (⌈(trace (1 - ∑ i, ∑ ω, (p i ω : ℂ) • X i ω)).re / ε⌉₊ : ℝ) ≤ N := by
      rw [hNdef]
      push_cast
      linarith
    nlinarith
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hsumP : ∑ _j : Fin N, ((N : ℂ)⁻¹) • (1 - ∑ i, ∑ ω, (p i ω : ℂ) • X i ω) =
      1 - ∑ i, ∑ ω, (p i ω : ℂ) • X i ω := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul, mul_inv_cancel₀ hN0, one_smul]
  obtain ⟨F, hFdef⟩ : ∃ F : Finset (Fin m) → (∀ i, Ω i) → Fin (m + N) → Matrix n n ℂ,
      F = fun S ω => Fin.append (fun i => if i ∈ S then X i (ω i) else ∑ ω', (p i ω' : ℂ) • X i ω')
        (fun _ => ((N : ℂ)⁻¹) • (1 - ∑ i, ∑ ω, (p i ω : ℂ) • X i ω)) := ⟨_, rfl⟩
  have hFpsd : ∀ S ω k, (F S ω k).PosSemidef := by
    intro S ω k
    rw [hFdef]
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [Fin.append_left]
      split_ifs
      · exact hX i (ω i)
      · exact posSemidef_sum _ fun ω' _ => (hX i ω').smul (Complex.zero_le_real.mpr (hp i ω'))
    · simp only [Fin.append_right]
      exact hE.smul (by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
        exact Complex.zero_le_real.mpr (inv_nonneg.mpr hNpos.le))
  have hbase : ∀ x : ℝ, (1 + Real.sqrt ε) ^ 2 < x →
      evalAt (prodOneSubPderiv (List.finRange (m + N)) (detPoly 0 (F ∅ ω₀))) x 0 ≠ 0 := by
    refine evalAt_ne_zero_of_roots_le (mixedCharpoly_roots_le n (m + N) ε (F ∅ ω₀) (hFpsd ∅ ω₀)
      ?_ ?_)
    · rw [hFdef, Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, Finset.notMem_empty, ite_false]
      rw [hsumP]
      abel
    · intro k
      rw [hFdef]
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simp only [Fin.append_left, Finset.notMem_empty, ite_false]
        rw [trace_sum, Complex.re_sum]
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun ω _ => ?_)) (htr i)
        rw [trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      · simp only [Fin.append_right]
        rw [trace_smul, smul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
          Complex.re_ofReal_mul, inv_mul_eq_div]
        exact hNε
  have hind : ∀ S : Finset (Fin m), ∃ ω : ∀ i, Ω i, (∀ i ∈ S, 0 < p i (ω i)) ∧
      ∀ x : ℝ, (1 + Real.sqrt ε) ^ 2 < x →
        evalAt (prodOneSubPderiv (List.finRange (m + N)) (detPoly 0 (F S ω))) x 0 ≠ 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨ω₀, by simp, hbase⟩
    | @insert a S ha ih =>
      obtain ⟨ω, hωpos, hno⟩ := ih
      have hFa : F S ω (Fin.castAdd N a) = ∑ ω', (p a ω' : ℂ) • X a ω' := by
        rw [hFdef]
        simp [Fin.append_left, ha]
      obtain ⟨ωa, hωa, hnew⟩ := exists_summand_root_bound_fin (hFpsd S ω) (Fin.castAdd N a) (hp a)
        (hp1 a) (hX a) hFa hno
      refine ⟨update ω a ωa, fun i hi => ?_, ?_⟩
      · by_cases hia : i = a
        · subst hia
          simpa using hωa
        · rw [update_of_ne hia]
          exact hωpos i (Finset.mem_of_mem_insert_of_ne hi hia)
      · have hfam : F (insert a S) (update ω a ωa) = update (F S ω) (Fin.castAdd N a) (X a ωa) := by
          rw [hFdef]
          funext k
          refine Fin.addCases (fun i => ?_) (fun j => ?_) k
          · by_cases hia : i = a
            · subst hia
              simp [Fin.append_left]
            · have hne : (Fin.castAdd N i : Fin (m + N)) ≠ Fin.castAdd N a := fun h =>
                hia (Fin.castAdd_injective _ _ h)
              rw [update_of_ne hne]
              simp [Fin.append_left, hia]
          · have hne : (Fin.natAdd m j : Fin (m + N)) ≠ Fin.castAdd N a := fun h => by
              have := congrArg Fin.val h
              simp at this
              omega
            rw [update_of_ne hne]
            simp [Fin.append_right]
        rw [hfam]
        exact hnew
  obtain ⟨ω, hωpos, hno⟩ := hind Finset.univ
  refine ⟨ω, fun i => hωpos i (Finset.mem_univ i), ?_⟩
  have hpsd := posSemidef_of_mixedCharpoly_roots_le n (m + N) (F Finset.univ ω)
    ((1 + Real.sqrt ε) ^ 2) (hFpsd _ ω) fun x hx => by
      rw [mixedCharpoly, eval_specializeVars]
      exact hno x hx
  have hsumF : ∑ k, F Finset.univ ω k =
      ∑ i, X i (ω i) + (1 - ∑ i, ∑ ω, (p i ω : ℂ) • X i ω) := by
    rw [hFdef, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Finset.mem_univ, ite_true]
    rw [hsumP]
  rw [hsumF] at hpsd
  rw [show ((1 + Real.sqrt ε) ^ 2 : ℝ) • (1 : Matrix n n ℂ) - ∑ i, X i (ω i) =
      (((1 + Real.sqrt ε) ^ 2 : ℝ) • (1 : Matrix n n ℂ) -
        (∑ i, X i (ω i) + (1 - ∑ i, ∑ ω, (p i ω : ℂ) • X i ω))) +
          (1 - ∑ i, ∑ ω, (p i ω : ℂ) • X i ω) by abel]
  exact hpsd.add hE

end B0076
