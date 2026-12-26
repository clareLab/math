module

public import B0055.TopForm
public import B0066.Main
public import B0066.Multilinear
public import B0138.Rank.Partition
public import B0138.Statements.Main
public import B0105.Gowers.Inverse
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace B0138

open Finset B0055 B0055.Statements

def QuarticGowersBound : Prop :=
  ∃ C : ℕ, ∀ (p n : ℕ) [Fact p.Prime] (P : (Fin n → ZMod p) → UnitAddCircle) (δ : ℝ),
    p ≠ 2 → IsNonclassicalPoly 4 P → 0 < δ →
    δ ^ 16 ≤ ‖B0057.gowersAvg 4 (fun x => (AddCircle.toCircle (P x) : ℂ))‖ →
    ∃ (m : ℕ) (Q : Fin m → (Fin n → ZMod p) → UnitAddCircle)
      (F : (Fin m → UnitAddCircle) → UnitAddCircle),
      (m : ℝ) ≤ C * (1 + Real.logb p δ⁻¹) ∧ (∀ i, IsNonclassicalPoly 3 (Q i)) ∧
        ∀ x, P x = F fun i => Q i x

def QuarticLinearRankBound : Prop :=
  ∃ C : ℕ, ∀ (p n : ℕ) [Fact p.Prime] (T : (Fin 4 → Fin n → ZMod p) →ₘₗ[ZMod p] ZMod p)
    (s : ℝ), 0 ≤ s → (p : ℝ) ^ (3 * n) ≤ (p : ℝ) ^ s *
      #(univ.filter fun h : Fin 3 → Fin n → ZMod p => ∀ y, T (Fin.snoc h y) = 0) →
    PartitionRankLE (⇑T) ⌊C * s⌋₊

theorem quarticGowersBound (hL : QuarticLinearRankBound) :
    QuarticGowersBound := by
  obtain ⟨CL, hCL⟩ := hL
  refine ⟨166 * CL + 1, fun p n _ P δ hp2 hP hδ hnorm => ?_⟩
  have hT0 : ∀ h x, cubeDiff P h x = toCircle p (topForm p P 4 h) := fun h x =>
    (toCircle_topForm (p := p) hP (by norm_num) h x).symm
  obtain ⟨M, hM, -⟩ := B0066.exists_multilinearMap_of_cubeDiff (p := p) (P := P)
    (T := topForm p P 4) fun h x => (hT0 h x).trans (B0066.toCircle_eq_toAddCircle _)
  have hT : ∀ h x, cubeDiff P h x = toCircle p (M h) := fun h x => by
    rw [hM]
    exact hT0 h x
  have hcount := B0105.gowersAvg_eq_card (d := 3) P M hT
  set Z := #(univ.filter fun h : Fin 3 → Fin n → ZMod p => ∀ y, M (Fin.snoc h y) = 0) with hZ
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hcard : (Fintype.card (Fin n → ZMod p) : ℝ) = (p : ℝ) ^ n := by
    norm_num [Fintype.card_fun, ZMod.card]
  have hVpos : (0 : ℝ) < ((p : ℝ) ^ n) ^ 3 := by positivity
  have h1 : δ ^ 16 ≤ Z / ((p : ℝ) ^ n) ^ 3 := by
    have h2 : δ ^ 16 ≤ ‖((Z : ℂ) / ((Fintype.card (Fin n → ZMod p) : ℂ) ^ 3))‖ := by
      rw [← hcount]
      exact hnorm
    rwa [norm_div, Complex.norm_natCast, norm_pow, Complex.norm_natCast, hcard] at h2
  have hZle : (Z : ℝ) ≤ ((p : ℝ) ^ n) ^ 3 := by
    have h3 : Z ≤ Fintype.card (Fin 3 → Fin n → ZMod p) := card_le_univ _
    have h4 : ((Fintype.card (Fin 3 → Fin n → ZMod p) : ℕ) : ℝ) = ((p : ℝ) ^ n) ^ 3 := by
      rw [Fintype.card_fun, Fintype.card_fin]
      push_cast
      rw [hcard]
    rw [← h4]
    exact_mod_cast h3
  have hδ1 : δ ≤ 1 := by
    have h5 : δ ^ 16 ≤ 1 := h1.trans ((div_le_one hVpos).2 hZle)
    exact (pow_le_one_iff_of_nonneg hδ.le (by norm_num)).1 h5
  set l := Real.logb p δ⁻¹ with hl
  have hl0 : 0 ≤ l := Real.logb_nonneg hp1 (one_le_inv_iff₀.2 ⟨hδ, hδ1⟩)
  have hps : (p : ℝ) ^ (l * ((16 : ℕ) : ℝ)) = (δ⁻¹) ^ 16 := by
    rw [Real.rpow_mul_natCast hp0.le, hl, Real.rpow_logb hp0 hp1.ne' (inv_pos.2 hδ)]
  have hs0 : 0 ≤ l * ((16 : ℕ) : ℝ) := by positivity
  have hhyp : (p : ℝ) ^ (3 * n) ≤ (p : ℝ) ^ (l * ((16 : ℕ) : ℝ)) * Z := by
    have hpn : (p : ℝ) ^ (3 * n) = ((p : ℝ) ^ n) ^ 3 := by rw [mul_comm, pow_mul]
    have h6 : δ ^ 16 * ((p : ℝ) ^ n) ^ 3 ≤ Z := (le_div_iff₀ hVpos).1 h1
    rw [hps, hpn]
    calc ((p : ℝ) ^ n) ^ 3 = (δ⁻¹) ^ 16 * (δ ^ 16 * ((p : ℝ) ^ n) ^ 3) := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hδ.ne', one_pow, one_mul]
      _ ≤ (δ⁻¹) ^ 16 * Z := by gcongr
  have hPR := hCL p n M _ hs0 hhyp
  obtain ⟨m, Q, F, hm, hQ, hPQ⟩ :=
    B0066.quarticRankBound p n _ P (⇑M) Fact.out hp2 hP hPR hT
  refine ⟨m, Q, F, ?_, hQ, hPQ⟩
  have hR : ((⌊(CL : ℝ) * (l * ((16 : ℕ) : ℝ))⌋₊ : ℕ) : ℝ) ≤ CL * (l * 16) := by
    have := Nat.floor_le (mul_nonneg (Nat.cast_nonneg CL) hs0)
    push_cast at this
    exact this
  have hm' : 3 * (m : ℝ) ≤ 31 * ((⌊(CL : ℝ) * (l * ((16 : ℕ) : ℝ))⌋₊ : ℕ) : ℝ) + 3 := by
    exact_mod_cast hm
  have hCL0 : (0 : ℝ) ≤ CL := Nat.cast_nonneg CL
  push_cast
  nlinarith [mul_nonneg hCL0 hl0]

theorem quarticGowersRankBound (h : QuarticGowersBound) : Statements.QuarticGowersRankBound := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun p _ n r P hp2 hr hP hnorm => ?_⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hδ0 : 0 < (p : ℝ) ^ (-(r / 16)) := Real.rpow_pos_of_pos hp0 _
  have hδ16 : ((p : ℝ) ^ (-(r / 16))) ^ 16 = ((p : ℝ) ^ r)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le,
      show -(r / 16) * ((16 : ℕ) : ℝ) = -r by push_cast; ring, Real.rpow_neg hp0.le]
  have hlog : Real.logb p ((p : ℝ) ^ (-(r / 16)))⁻¹ = r / 16 := by
    rw [← Real.rpow_neg hp0.le, neg_neg, Real.logb_rpow hp0 hp1.ne']
  obtain ⟨m, Q, F, hm, hQ, hPQ⟩ := hC p n P _ hp2 hP hδ0 (by rw [hδ16]; exact hnorm)
  refine ⟨m, Q, F, ?_, hQ, hPQ⟩
  rw [hlog] at hm
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  nlinarith [mul_nonneg hC0 hr]

end B0138
