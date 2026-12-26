module

public import B0055.Main
public import B0138.Bias.Character
public import B0138.Statements.Main
public import B0105.Multilinear.PartitionRank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace B0138

open Finset B0055.Statements

theorem symProd_fin_zero {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    {k : Fin 0 → ℕ} (S : (i : Fin 0) → (Fin (k i) → V) →ₘₗ[K] K) (μ : Fin 0 → ℕ)
    (h : Fin 0 → V) : symProd S μ h = 1 := by
  classical
  have hparts : ∀ P : Finpartition (univ : Finset (Fin 0)), P.parts = ∅ := fun P =>
    P.parts_eq_empty_iff.2 (by simp)
  have : Unique (Finpartition (univ : Finset (Fin 0))) :=
    { default := ⊥
      uniq := fun P => Finpartition.ext (by rw [hparts, hparts]) }
  have : IsEmpty (default : Finpartition (univ : Finset (Fin 0))).parts :=
    Finset.isEmpty_coe_sort.2 (hparts _)
  rw [symProd, Fintype.sum_unique, Fintype.sum_unique, ite_eq_left fun i => Fin.elim0 i,
    Fintype.prod_empty]

theorem real_bound {Ca Cs C r : ℕ} {s : ℝ} (hs : 0 ≤ s) (hr : (r : ℝ) ≤ s + 1)
    (hC1 : Cs * (1 + Ca) ^ Cs * 2 ^ (Ca * Cs) ≤ C) (hC2 : Ca * Cs ≤ C) :
    (Cs : ℝ) * (1 + Ca * (1 + r) ^ Ca) ^ Cs ≤ C * (1 + s) ^ C := by
  have h1s : (1 : ℝ) ≤ 1 + s := by linarith
  have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
  have hr' : 1 + (r : ℝ) ≤ 2 * (1 + s) := by linarith
  have hpow1 : (1 : ℝ) ≤ (1 + (r : ℝ)) ^ Ca := one_le_pow₀ (by linarith)
  have hCa : (0 : ℝ) ≤ Ca := Ca.cast_nonneg
  have hN : 1 + (Ca : ℝ) * (1 + r) ^ Ca ≤ (1 + Ca) * 2 ^ Ca * (1 + s) ^ Ca := by
    calc 1 + (Ca : ℝ) * (1 + r) ^ Ca ≤ (1 + Ca) * (1 + r) ^ Ca := by nlinarith
      _ ≤ (1 + Ca) * (2 * (1 + s)) ^ Ca := by gcongr
      _ = (1 + Ca) * 2 ^ Ca * (1 + s) ^ Ca := by rw [mul_pow, mul_assoc]
  have hN2 : (1 + (Ca : ℝ) * (1 + r) ^ Ca) ^ Cs ≤
      (1 + Ca) ^ Cs * 2 ^ (Ca * Cs) * (1 + s) ^ (Ca * Cs) := by
    calc (1 + (Ca : ℝ) * (1 + r) ^ Ca) ^ Cs ≤ ((1 + Ca) * 2 ^ Ca * (1 + s) ^ Ca) ^ Cs := by
          exact pow_le_pow_left₀ (by positivity) hN Cs
      _ = (1 + Ca) ^ Cs * 2 ^ (Ca * Cs) * (1 + s) ^ (Ca * Cs) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  have hK : (1 + s) ^ (Ca * Cs) ≤ (1 + s) ^ C := pow_le_pow_right₀ h1s hC2
  have hC1' : (Cs : ℝ) * (1 + Ca) ^ Cs * 2 ^ (Ca * Cs) ≤ C := by exact_mod_cast hC1
  calc (Cs : ℝ) * (1 + Ca * (1 + r) ^ Ca) ^ Cs ≤
        Cs * ((1 + Ca) ^ Cs * 2 ^ (Ca * Cs) * (1 + s) ^ (Ca * Cs)) := by gcongr
    _ = (Cs * (1 + Ca) ^ Cs * 2 ^ (Ca * Cs)) * (1 + s) ^ (Ca * Cs) := by ring
    _ ≤ C * (1 + s) ^ C := mul_le_mul hC1' hK (by positivity) (by positivity)

theorem biasSymmetrisedProducts
    (hA : B0105.PolynomialPartitionRankBound) :
    Statements.BiasSymmetrisedProducts := by
  intro d
  rcases d with _ | e
  · refine ⟨1, fun K V _ _ _ _ _ χ s T _ hs _ _ => ?_⟩
    have h0 : ((0 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) * (1 + s) ^ 1 := by
      norm_num
      linarith
    refine ⟨0, 0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun _ => T Fin.elim0, h0, h0,
      fun i => Fin.elim0 i, fun _ _ i => Fin.elim0 i, fun h _ => ?_⟩
    rw [Finset.sum_eq_single_of_mem (fun i => Fin.elim0 i)
      (Fintype.mem_piFinset.2 fun i => Fin.elim0 i)
      (fun μ _ hμ => absurd (Subsingleton.elim _ _) hμ), symProd_fin_zero, mul_one]
    exact congrArg T (Subsingleton.elim _ _)
  · obtain ⟨Ca, hCa⟩ := hA e
    obtain ⟨Cs, hCs⟩ := B0055.symmetrisedProducts (e + 1)
    refine ⟨Cs * (1 + Ca) ^ Cs * 2 ^ (Ca * Cs) + Ca * Cs,
      fun K V _ _ _ _ _ χ s T hχ hs hsym hbias => ?_⟩
    rw [expect_addChar_multilinearMap hχ T, norm_div, norm_pow, Complex.norm_natCast,
      Complex.norm_natCast] at hbias
    set N := Nat.card {h : Fin e → V // ∀ y, T (Fin.snoc (α := fun _ => V) h y) = 0}
    set q := Fintype.card K
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Fintype.card_pos
    have hqpos : (0 : ℝ) < (q : ℝ) ^ s := Real.rpow_pos_of_pos (by linarith) s
    have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) ^ e := by
      have : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
      positivity
    rw [inv_eq_one_div, div_le_div_iff₀ hqpos hVpos, one_mul] at hbias
    have hqs : (q : ℝ) ^ s ≤ (q : ℝ) ^ ⌈s⌉₊ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hq1 (Nat.le_ceil s)
    have hcount : Fintype.card V ^ e ≤ q ^ ⌈s⌉₊ * N := by
      have h1 : ((Fintype.card V ^ e : ℕ) : ℝ) ≤ ((q ^ ⌈s⌉₊ * N : ℕ) : ℝ) := by
        push_cast
        calc (Fintype.card V : ℝ) ^ e ≤ N * (q : ℝ) ^ s := hbias
          _ ≤ N * (q : ℝ) ^ ⌈s⌉₊ := by gcongr
          _ = (q : ℝ) ^ ⌈s⌉₊ * N := mul_comm _ _
      exact_mod_cast h1
    have hPR := hCa K V ⌈s⌉₊ T hcount
    obtain ⟨m, M, ℓ, k, S, c, hm, hM, hk, hcl, hT⟩ := hCs K V T _ hsym hPR
    have hr : ((⌈s⌉₊ : ℕ) : ℝ) ≤ s + 1 := (Nat.ceil_lt_add_one hs).le
    have hB := real_bound (Ca := Ca) (Cs := Cs)
      (C := Cs * (1 + Ca) ^ Cs * 2 ^ (Ca * Cs) + Ca * Cs) hs hr le_self_add le_add_self
    refine ⟨m, M, ℓ, k, S, c, ?_, ?_, hk, hcl, hT⟩
    · have hm' : (m : ℝ) ≤ (Cs : ℝ) * (1 + Ca * (1 + (⌈s⌉₊ : ℝ)) ^ Ca) ^ Cs := by
        exact_mod_cast hm
      exact hm'.trans hB
    · have hM' : (M : ℝ) ≤ (Cs : ℝ) * (1 + Ca * (1 + (⌈s⌉₊ : ℝ)) ^ Ca) ^ Cs := by
        exact_mod_cast hM
      exact hM'.trans hB

end B0138
