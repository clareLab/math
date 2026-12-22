module

public import B0035.Circle
import Mathlib.Algebra.Order.Star.Int

@[expose] public section

open Finset

namespace B0035
open Statements

theorem abs_sub_le_of_two_refs (U V S δ R a n dup dvp : ℤ) (hδ : 0 ≤ δ) (hV : |V| ≤ R)
    (hUV : |(|U| - |V|)| ≤ δ) (hs : 2 * δ < |S|) (hR : R + |S| + δ < a) (han : 2 * a ≤ n)
    (hdup1 : dup ≤ |U - S|) (hdup2 : 2 * |U - S| ≤ n → dup = |U - S|)
    (hdvp1 : dvp ≤ |V - S|) (hdvp2 : 2 * |V - S| ≤ n → dvp = |V - S|)
    (h2 : |min dup a - min dvp a| ≤ δ) : |U - V| ≤ δ := by
  obtain ⟨hUV1, hUV2⟩ := abs_le.mp hUV
  obtain ⟨h21, h22⟩ := abs_le.mp h2
  have hm1 := min_le_left dup a
  have hm2 := min_le_left dvp a
  rw [abs_le]
  rcases le_total 0 U with hU | hU <;> rcases le_total 0 V with hV0 | hV0
  · rw [abs_of_nonneg hU, abs_of_nonneg hV0] at hUV1 hUV2
    constructor <;> linarith
  · rw [abs_of_nonneg hU, abs_of_nonpos hV0] at hUV1 hUV2
    rw [abs_of_nonpos hV0] at hV
    rcases lt_trichotomy S 0 with hS | hS | hS
    · rw [abs_of_neg hS] at hs hR
      have e1 : |U - S| = U - S := abs_of_nonneg (by linarith)
      have e2 : dup = U - S := by rw [← e1]; exact hdup2 (by rw [e1]; linarith)
      have e3 : min dup a = U - S := by rw [e2]; exact min_eq_left (by linarith)
      rcases le_total V S with hVS | hVS
      · have e4 : |V - S| = S - V := by rw [abs_of_nonpos (by linarith)]; ring
        rw [e4] at hdvp1
        constructor <;> linarith
      · have e4 : |V - S| = V - S := abs_of_nonneg (by linarith)
        rw [e4] at hdvp1
        constructor <;> linarith
    · rw [hS, abs_zero] at hs; linarith
    · rw [abs_of_pos hS] at hs hR
      have e1 : |V - S| = S - V := by rw [abs_of_nonpos (by linarith)]; ring
      have e2 : dvp = S - V := by rw [← e1]; exact hdvp2 (by rw [e1]; linarith)
      have e3 : min dvp a = S - V := by rw [e2]; exact min_eq_left (by linarith)
      rcases le_total U S with hUS | hUS
      · have e4 : |U - S| = S - U := by rw [abs_of_nonpos (by linarith)]; ring
        rw [e4] at hdup1
        constructor <;> linarith
      · have e4 : |U - S| = U - S := abs_of_nonneg (by linarith)
        rw [e4] at hdup1
        constructor <;> linarith
  · rw [abs_of_nonpos hU, abs_of_nonneg hV0] at hUV1 hUV2
    rw [abs_of_nonneg hV0] at hV
    rcases lt_trichotomy S 0 with hS | hS | hS
    · rw [abs_of_neg hS] at hs hR
      have e1 : |V - S| = V - S := abs_of_nonneg (by linarith)
      have e2 : dvp = V - S := by rw [← e1]; exact hdvp2 (by rw [e1]; linarith)
      have e3 : min dvp a = V - S := by rw [e2]; exact min_eq_left (by linarith)
      rcases le_total U S with hUS | hUS
      · have e4 : |U - S| = S - U := by rw [abs_of_nonpos (by linarith)]; ring
        rw [e4] at hdup1
        constructor <;> linarith
      · have e4 : |U - S| = U - S := abs_of_nonneg (by linarith)
        rw [e4] at hdup1
        constructor <;> linarith
    · rw [hS, abs_zero] at hs; linarith
    · rw [abs_of_pos hS] at hs hR
      have e1 : |U - S| = S - U := by rw [abs_of_nonpos (by linarith)]; ring
      have e2 : dup = S - U := by rw [← e1]; exact hdup2 (by rw [e1]; linarith)
      have e3 : min dup a = S - U := by rw [e2]; exact min_eq_left (by linarith)
      rcases le_total V S with hVS | hVS
      · have e4 : |V - S| = S - V := by rw [abs_of_nonpos (by linarith)]; ring
        rw [e4] at hdvp1
        constructor <;> linarith
      · have e4 : |V - S| = V - S := abs_of_nonneg (by linarith)
        rw [e4] at hdvp1
        constructor <;> linarith
  · rw [abs_of_nonpos hU, abs_of_nonpos hV0] at hUV1 hUV2
    constructor <;> linarith

variable {n : ℕ} [NeZero n]

theorem circDist_le_of_two_refs {a : ℕ} (han : 2 * a ≤ n) (p p' u v : ZMod n) (δ R : ℤ) (hδ : 0 ≤ δ)
    (hv : circDist n v p ≤ R) (h1 : |truncDist n a u p - truncDist n a v p| ≤ δ)
    (h2 : |truncDist n a u p' - truncDist n a v p'| ≤ δ) (hs : 2 * δ < circDist n p p')
    (hR : R + circDist n p p' + δ < a) :
    circDist n u v ≤ δ := by
  obtain ⟨U, hU⟩ : ∃ U, U = lift n (u - p) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = lift n (v - p) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = lift n (p' - p) := ⟨_, rfl⟩
  have hdUp : circDist n u p = |U| := by rw [hU]; rfl
  have hdVp : circDist n v p = |V| := by rw [hV]; rfl
  have hdS : circDist n p p' = |S| := by rw [hS, circDist_comm]; rfl
  have cU : (U : ZMod n) = u - p := by rw [hU, lift_cast]
  have cV : (V : ZMod n) = v - p := by rw [hV, lift_cast]
  have cS : (S : ZMod n) = p' - p := by rw [hS, lift_cast]
  have hpp := circDist_nonneg (n := n) p p'
  have mvp : truncDist n a v p = |V| := by
    unfold truncDist; rw [hdVp]; exact min_eq_left (by rw [← hdVp]; linarith)
  have mup : truncDist n a u p = |U| := by
    have hlt : truncDist n a u p < a := by
      have h1' := (abs_le.mp h1).2
      rw [mvp] at h1'
      rw [hdVp] at hv
      linarith
    unfold truncDist at hlt ⊢
    rw [hdUp] at hlt ⊢
    rcases min_cases |U| (a : ℤ) with ⟨e, _⟩ | ⟨e, _⟩
    · exact e
    · rw [e] at hlt; exact absurd hlt (lt_irrefl _)
  rw [mup, mvp] at h1
  have huv : circDist n u v ≤ |U - V| :=
    circDist_le_of_cast u v (U - V) (by push_cast; rw [cU, cV]; ring)
  have hup1 : circDist n u p' ≤ |U - S| :=
    circDist_le_of_cast u p' (U - S) (by push_cast; rw [cU, cS]; ring)
  have hup2 : 2 * |U - S| ≤ n → circDist n u p' = |U - S| := fun h =>
    circDist_eq_of_cast u p' (U - S) (by push_cast; rw [cU, cS]; ring) h
  have hvp1 : circDist n v p' ≤ |V - S| :=
    circDist_le_of_cast v p' (V - S) (by push_cast; rw [cV, cS]; ring)
  have hvp2 : 2 * |V - S| ≤ n → circDist n v p' = |V - S| := fun h =>
    circDist_eq_of_cast v p' (V - S) (by push_cast; rw [cV, cS]; ring) h
  have han' : 2 * (a : ℤ) ≤ n := by exact_mod_cast han
  rw [hdVp] at hv
  rw [hdS] at hs hR
  exact huv.trans (abs_sub_le_of_two_refs U V S δ R a n (circDist n u p') (circDist n v p') hδ hv
    h1 hs hR han' hup1 hup2 hvp1 hvp2 h2)

end B0035
