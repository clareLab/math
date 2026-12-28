module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

namespace B0174

open Finset Module

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def orthogonalStep (u : E) : E →ₗ[ℝ] E := LinearMap.id - (innerₗ E u).smulRight u

theorem orthogonalStep_apply (u x : E) : orthogonalStep u x = x - inner ℝ u x • u := rfl

theorem inner_orthogonalStep {u : E} (hu : ‖u‖ = 1) (x : E) :
    inner ℝ u (orthogonalStep u x) = 0 := by
  rw [orthogonalStep_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hu]
  ring

theorem norm_orthogonalStep_sq {u : E} (hu : ‖u‖ = 1) (x : E) :
    ‖orthogonalStep u x‖ ^ 2 = ‖x‖ ^ 2 - inner ℝ u x ^ 2 := by
  rw [orthogonalStep_apply, norm_sub_sq_real, real_inner_smul_right, norm_smul, hu,
    real_inner_comm u x, Real.norm_eq_abs, mul_one, sq_abs]
  ring

theorem norm_orthogonalStep_le {u : E} (hu : ‖u‖ = 1) (x : E) :
    ‖orthogonalStep u x‖ ≤ ‖x‖ := by
  have h := norm_orthogonalStep_sq hu x
  have h0 : 0 ≤ inner ℝ u x ^ 2 := sq_nonneg _
  nlinarith [norm_nonneg (orthogonalStep u x), norm_nonneg x]

theorem orthogonalStep_eq_zero_iff {u : E} (x : E) :
    orthogonalStep u x = 0 ↔ x = inner ℝ u x • u := by
  rw [orthogonalStep_apply, sub_eq_zero]

theorem orthogonalStep_self {u : E} (hu : ‖u‖ = 1) : orthogonalStep u u = 0 := by
  rw [orthogonalStep_apply, real_inner_self_eq_norm_sq, hu, one_pow, one_smul, sub_self]

theorem factorial_bound_succ (a : ℕ) :
    (2 : ℝ) ^ (a + 1) * (a + 1).factorial = 2 * (a + 1) * (2 ^ a * a.factorial) := by
  rw [Nat.factorial_succ]
  push_cast
  ring

theorem exists_dual_basis [FiniteDimensional ℝ E] (a : ℕ) :
    ∀ (W : Submodule ℝ E), finrank ℝ W = a → ∀ (L : AddSubgroup E) (G : ℝ), 0 < G →
      (∀ x ∈ L, x ∈ W) → Submodule.span ℝ (L : Set E) = W →
      (∀ x ∈ L, x ≠ 0 → G ≤ ‖x‖) →
      ∃ (β : Fin a → E) (s : Fin a → E →ₗ[ℝ] ℝ), (∀ k, β k ∈ L) ∧
        (∀ j k, s j (β k) = if j = k then 1 else 0) ∧
        (∀ x ∈ L, x = ∑ k, s k x • β k) ∧
        (∀ x ∈ L, ∀ k, ∃ n : ℤ, s k x = n) ∧
        (∀ k v, |s k v| ≤ 2 ^ a * a.factorial * ‖v‖ / G) := by
  induction a with
  | zero =>
    intro W hW L G _ hLW _ _
    have hW0 : W = ⊥ := Submodule.finrank_eq_zero.mp hW
    refine ⟨Fin.elim0, Fin.elim0, fun k => k.elim0, fun j => j.elim0, fun x hx => ?_,
      fun x _ k => k.elim0, fun k => k.elim0⟩
    have := hLW x hx
    rw [hW0, Submodule.mem_bot] at this
    rw [this, Fin.sum_univ_zero]
  | succ a ih =>
    intro W hW L G hG hLW hspan hgap
    have hne : ∃ x ∈ L, x ≠ 0 := by
      by_contra hcon
      have hsub : (L : Set E) ⊆ (⊥ : Submodule ℝ E) := fun x hx => by
        rw [SetLike.mem_coe, Submodule.mem_bot]
        by_contra hx0
        exact hcon ⟨x, hx, hx0⟩
      have hbot : W = ⊥ := by
        rw [← hspan]
        exact le_bot_iff.mp (Submodule.span_le.mpr hsub)
      rw [hbot, finrank_bot] at hW
      exact Nat.succ_ne_zero a hW.symm
    set S : Set ℝ := {t | ∃ x ∈ L, x ≠ 0 ∧ ‖x‖ = t} with hS
    have hSne : S.Nonempty := by
      obtain ⟨x, hx, hx0⟩ := hne
      exact ⟨‖x‖, x, hx, hx0, rfl⟩
    have hSbdd : BddBelow S := ⟨G, by rintro t ⟨x, hx, hx0, rfl⟩; exact hgap x hx hx0⟩
    set m := sInf S with hm
    have hGm : G ≤ m := le_csInf hSne (by rintro t ⟨x, hx, hx0, rfl⟩; exact hgap x hx hx0)
    have hmin : ∀ x ∈ L, x ≠ 0 → m ≤ ‖x‖ := fun x hx hx0 => csInf_le hSbdd ⟨x, hx, hx0, rfl⟩
    have hm0 : 0 < m := lt_of_lt_of_le hG hGm
    obtain ⟨t, ⟨β₁, hβ₁L, hβ₁0, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt hSne (show sInf S < 11 / 10 * m by rw [← hm]; linarith)
    set b := ‖β₁‖ with hb
    have hb0 : 0 < b := norm_pos_iff.mpr hβ₁0
    have hGb : G ≤ b := hgap β₁ hβ₁L hβ₁0
    set u : E := b⁻¹ • β₁ with hu
    have hu1 : ‖u‖ = 1 := by
      rw [hu, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb0), ← hb,
        inv_mul_cancel₀ hb0.ne']
    have hβu : β₁ = b • u := by
      rw [hu, smul_smul, mul_inv_cancel₀ hb0.ne', one_smul]
    have huβ : inner ℝ u β₁ = b := by
      rw [hβu, real_inner_smul_right, real_inner_self_eq_norm_sq, hu1]
      ring
    set π := orthogonalStep u with hπ
    have hπβ : π β₁ = 0 := by
      rw [hβu, map_smul, hπ, orthogonalStep_self hu1, smul_zero]
    have huW : u ∈ W := W.smul_mem _ (hLW β₁ hβ₁L)
    have hπW : ∀ x ∈ W, π x ∈ W := fun x hx => by
      rw [hπ, orthogonalStep_apply]
      exact W.sub_mem hx (W.smul_mem _ huW)
    have hround : ∀ x : E, ∃ k : ℤ, |inner ℝ u (x - (k : ℝ) • β₁)| ≤ b / 2 ∧
        π (x - (k : ℝ) • β₁) = π x := by
      intro x
      refine ⟨round (inner ℝ u x / b), ?_, ?_⟩
      · rw [inner_sub_right, real_inner_smul_right, huβ]
        have h := abs_sub_round (inner ℝ u x / b)
        have e : inner ℝ u x - (round (inner ℝ u x / b) : ℝ) * b =
            b * (inner ℝ u x / b - round (inner ℝ u x / b)) := by
          field_simp
        rw [e, abs_mul, abs_of_pos hb0]
        nlinarith
      · rw [map_sub, map_smul, hπβ, smul_zero, sub_zero]
    have hmemsub : ∀ x ∈ L, ∀ k : ℤ, x - (k : ℝ) • β₁ ∈ L := fun x hx k => by
      rw [Int.cast_smul_eq_zsmul]
      exact L.sub_mem hx (L.zsmul_mem hβ₁L k)
    set W' := W.map π with hW'
    set L' := L.map π.toAddMonoidHom with hL'
    have hL'W' : ∀ y ∈ L', y ∈ W' := by
      rintro y ⟨x, hx, rfl⟩
      exact Submodule.mem_map_of_mem (hLW x hx)
    have hspan' : Submodule.span ℝ (L' : Set E) = W' := by
      rw [hW', ← hspan, Submodule.map_span]
      congr 1
    have hfin' : finrank ℝ W' = a := by
      have hker : LinearMap.ker (π.domRestrict W) = ℝ ∙ (⟨u, huW⟩ : W) := by
        ext x
        rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mem_span_singleton]
        constructor
        · intro h
          refine ⟨inner ℝ u (x : E), Subtype.ext ?_⟩
          rw [Submodule.coe_smul, Submodule.coe_mk]
          exact ((orthogonalStep_eq_zero_iff (x : E)).mp h).symm
        · rintro ⟨c, rfl⟩
          rw [Submodule.coe_smul, Submodule.coe_mk, map_smul, hπ, orthogonalStep_self hu1,
            smul_zero]
      have hu0 : (⟨u, huW⟩ : W) ≠ 0 := by
        intro h
        have h' : u = 0 := congrArg Subtype.val h
        rw [h', norm_zero] at hu1
        exact zero_ne_one hu1
      have h1 := LinearMap.finrank_range_add_finrank_ker (π.domRestrict W)
      rw [LinearMap.range_domRestrict, hker, finrank_span_singleton hu0, hW] at h1
      rw [hW']
      omega
    have hgap' : ∀ y ∈ L', y ≠ 0 → 3 / 4 * G ≤ ‖y‖ := by
      rintro y ⟨x, hx, rfl⟩ hy0
      obtain ⟨k, hk1, hk2⟩ := hround x
      set x' := x - (k : ℝ) • β₁ with hx'
      have hx'L : x' ∈ L := hmemsub x hx k
      have hx'0 : x' ≠ 0 := by
        intro h
        apply hy0
        show π x = 0
        rw [← hk2, h, map_zero]
      have hnx' : m ≤ ‖x'‖ := hmin x' hx'L hx'0
      have hsq := norm_orthogonalStep_sq hu1 x'
      have hsq' : ‖π x‖ ^ 2 = ‖x'‖ ^ 2 - inner ℝ u x' ^ 2 := by
        rw [← hk2]
        exact hsq
      have hi2 : inner ℝ u x' ^ 2 ≤ (b / 2) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hk1 2
      have hbm : b ≤ 11 / 10 * m := hlt.le
      have hlow : (3 / 4 * G) ^ 2 ≤ ‖π x‖ ^ 2 := by
        have h1 : (10 / 11 * b) ^ 2 ≤ ‖x'‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        nlinarith
      show 3 / 4 * G ≤ ‖π x‖
      nlinarith [norm_nonneg (π x)]
    obtain ⟨β', s', hβ'L, hδ', hrep', hint', hbd'⟩ :=
      ih W' hfin' L' (3 / 4 * G) (by positivity) hL'W' hspan' hgap'
    have hlift : ∀ k, ∃ x ∈ L, π x = β' k ∧ |inner ℝ u x| ≤ b / 2 := by
      intro k
      obtain ⟨x, hx, hxk⟩ := (AddSubgroup.mem_map.mp (hβ'L k))
      obtain ⟨n, hn1, hn2⟩ := hround x
      exact ⟨x - (n : ℝ) • β₁, hmemsub x hx n, by rw [hn2]; exact hxk, hn1⟩
    choose β'' hβ''L hβ''π hβ''u using hlift
    let s₀ : E →ₗ[ℝ] ℝ := b⁻¹ • (innerₗ E u - ∑ k, inner ℝ u (β'' k) • (s' k).comp π)
    have hs₀ : ∀ v, s₀ v = b⁻¹ * (inner ℝ u v - ∑ k, inner ℝ u (β'' k) * s' k (π v)) := by
      intro v
      simp [s₀, LinearMap.sum_apply]
    have hs₀β : s₀ β₁ = 1 := by
      rw [hs₀, hπβ]
      simp only [map_zero, mul_zero, sum_const_zero, sub_zero, huβ]
      exact inv_mul_cancel₀ hb0.ne'
    have hs₀β'' : ∀ k, s₀ (β'' k) = 0 := by
      intro k
      rw [hs₀, hβ''π]
      simp only [hδ', mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true, sub_self,
        mul_zero]
    have hdecomp : ∀ x ∈ L, ∃ N₀ : ℤ, s₀ x = N₀ ∧
        x = (N₀ : ℝ) • β₁ + ∑ k, s' k (π x) • β'' k := by
      intro x hx
      have hπx : π x ∈ L' := AddSubgroup.mem_map_of_mem _ hx
      choose n hn using hint' (π x) hπx
      set y := x - ∑ k, (n k : ℝ) • β'' k with hy
      have hyL : y ∈ L := by
        rw [hy]
        refine L.sub_mem hx (L.sum_mem fun k _ => ?_)
        rw [Int.cast_smul_eq_zsmul]
        exact L.zsmul_mem (hβ''L k) _
      have hπy : π y = 0 := by
        rw [hy, map_sub, map_sum]
        simp only [map_smul, hβ''π]
        rw [sub_eq_zero]
        conv_lhs => rw [hrep' (π x) hπx]
        exact sum_congr rfl fun k _ => by rw [hn k]
      set c := inner ℝ u y / b with hc
      have hyc : y = c • β₁ := by
        have h := (orthogonalStep_eq_zero_iff y).mp hπy
        rw [hc, hβu, smul_smul, div_mul_cancel₀ _ hb0.ne']
        exact h
      have hcint : c = round c := by
        by_contra hne'
        have hz : y - (round c : ℝ) • β₁ ∈ L := hmemsub y hyL _
        have hz0 : y - (round c : ℝ) • β₁ ≠ 0 := by
          rw [hyc, ← sub_smul]
          exact smul_ne_zero (sub_ne_zero.mpr hne') hβ₁0
        have h1 := hmin _ hz hz0
        rw [hyc, ← sub_smul, norm_smul, Real.norm_eq_abs, ← hb] at h1
        have h2 := abs_sub_round c
        nlinarith
      have hxrep : x = (round c : ℝ) • β₁ + ∑ k, (n k : ℝ) • β'' k := by
        rw [← hcint, ← hyc, hy, sub_add_cancel]
      refine ⟨round c, ?_, ?_⟩
      · conv_lhs => rw [hxrep]
        rw [map_add, map_smul, map_sum, hs₀β]
        simp only [map_smul, hs₀β'', sum_const_zero, add_zero, smul_eq_mul, mul_one,
          mul_zero]
      · conv_lhs => rw [hxrep]
        congr 1
        exact sum_congr rfl fun k _ => by rw [hn k]
    have hC : (1 : ℝ) ≤ 2 ^ a * a.factorial := by
      have h1 : (1 : ℝ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ a.factorial := Nat.one_le_cast.mpr (Nat.factorial_pos a)
      nlinarith
    set C : ℝ := 2 ^ a * a.factorial with hCdef
    have hbdπ : ∀ k v, |s' k (π v)| ≤ 4 / 3 * C * (‖v‖ / G) := by
      intro k v
      refine (hbd' k (π v)).trans ?_
      have e : C * ‖π v‖ / (3 / 4 * G) = 4 / 3 * C * (‖π v‖ / G) := by
        field_simp
      rw [e]
      have h1 : ‖π v‖ / G ≤ ‖v‖ / G := div_le_div_of_nonneg_right (norm_orthogonalStep_le hu1 v)
        hG.le
      have h2 : 0 ≤ C := by linarith
      nlinarith
    refine ⟨Fin.cons β₁ β'', Fin.cons s₀ fun k => (s' k).comp π, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      refine Fin.cases ?_ (fun k => ?_) k
      · simpa using hβ₁L
      · simpa using hβ''L k
    · intro j k
      refine Fin.cases ?_ (fun j => ?_) j <;> refine Fin.cases ?_ (fun k => ?_) k
      · simpa using hs₀β
      · simpa [(Fin.succ_ne_zero k).symm] using hs₀β'' k
      · simp only [Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero j, ite_false,
          LinearMap.comp_apply, hπβ, map_zero]
      · simp only [Fin.cons_succ, LinearMap.comp_apply, hβ''π, hδ', Fin.succ_inj]
    · intro x hx
      obtain ⟨N₀, h1, h2⟩ := hdecomp x hx
      rw [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_zero, h1]
      simpa using h2
    · intro x hx k
      refine Fin.cases ?_ (fun k => ?_) k
      · obtain ⟨N₀, h1, _⟩ := hdecomp x hx
        exact ⟨N₀, by simpa using h1⟩
      · simpa using hint' (π x) (AddSubgroup.mem_map_of_mem _ hx) k
    · intro k v
      rw [factorial_bound_succ, ← hCdef]
      have hX : 0 ≤ ‖v‖ / G := div_nonneg (norm_nonneg v) hG.le
      have e : 2 * (a + 1 : ℝ) * C * ‖v‖ / G = 2 * (a + 1) * C * (‖v‖ / G) := by ring
      rw [e]
      refine Fin.cases ?_ (fun k => ?_) k
      · simp only [Fin.cons_zero]
        rw [hs₀, abs_mul, abs_of_pos (inv_pos.mpr hb0)]
        have h1 : |inner ℝ u v| ≤ ‖v‖ := by
          have := abs_real_inner_le_norm u v
          rwa [hu1, one_mul] at this
        have h2 : ∀ k, |inner ℝ u (β'' k) * s' k (π v)| ≤ b / 2 * (4 / 3 * C * (‖v‖ / G)) :=
          fun k => by
            rw [abs_mul]
            exact mul_le_mul (hβ''u k) (hbdπ k v) (abs_nonneg _) (by positivity)
        have h3 : |∑ k, inner ℝ u (β'' k) * s' k (π v)| ≤
            a * (b / 2 * (4 / 3 * C * (‖v‖ / G))) := by
          refine (abs_sum_le_sum_abs _ _).trans ?_
          refine (sum_le_sum fun k _ => h2 k).trans ?_
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h4 : |inner ℝ u v - ∑ k, inner ℝ u (β'' k) * s' k (π v)| ≤
            ‖v‖ + a * (b / 2 * (4 / 3 * C * (‖v‖ / G))) :=
          (abs_sub _ _).trans (add_le_add h1 h3)
        have h5 : b⁻¹ * ‖v‖ ≤ ‖v‖ / G := by
          rw [inv_mul_eq_div]
          exact div_le_div_of_nonneg_left (norm_nonneg v) hG hGb
        have h6 : b⁻¹ * (a * (b / 2 * (4 / 3 * C * (‖v‖ / G)))) =
            2 / 3 * a * C * (‖v‖ / G) := by
          field_simp; ring
        calc b⁻¹ * |inner ℝ u v - ∑ k, inner ℝ u (β'' k) * s' k (π v)|
            ≤ b⁻¹ * (‖v‖ + a * (b / 2 * (4 / 3 * C * (‖v‖ / G)))) :=
              mul_le_mul_of_nonneg_left h4 (inv_nonneg.mpr hb0.le)
          _ = b⁻¹ * ‖v‖ + 2 / 3 * a * C * (‖v‖ / G) := by rw [mul_add, h6]
          _ ≤ ‖v‖ / G + 2 / 3 * a * C * (‖v‖ / G) := by linarith
          _ ≤ 2 * (a + 1) * C * (‖v‖ / G) := by
            have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
            nlinarith [mul_nonneg ha0 (mul_nonneg (by linarith : (0 : ℝ) ≤ C) hX)]
      · simp only [Fin.cons_succ, LinearMap.comp_apply]
        refine (hbdπ k v).trans ?_
        have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ C) hX,
          mul_nonneg ha0 (mul_nonneg (by linarith : (0 : ℝ) ≤ C) hX)]

end

end B0174
