module

public import B0105.Gowers.PhaseApproximation

@[expose] public section

namespace B0105

open B0055 B0055.Statements
open B0057 hiding toCircle toCircle_add toCircle_zero toCircleHom toCircleHom_apply
  mixedDiff_comp_add
  mixedDiff_comp_hom mixedDiff_single cubeDiff_eq_mixedDiff

open Finset Function
open scoped BigOperators ComplexConjugate

noncomputable section

def cumulativeExponent (C c r : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cumulativeExponent C c r k + polyBound C (r + c + cumulativeExponent C c r k)

theorem cumulativeExponent_eq_sum (C c r : ℕ) : ∀ k, cumulativeExponent C c r k =
    ∑ i ∈ range k, polyBound C (r + c + cumulativeExponent C c r i)
  | 0 => rfl
  | k + 1 => by
    rw [sum_range_succ, ← cumulativeExponent_eq_sum C c r k]
    rfl

theorem exists_cumulativeExponent_le (C c : ℕ) :
    ∀ k, ∃ C', ∀ r, cumulativeExponent C c r k ≤ polyBound C' r
  | 0 => ⟨0, fun _ => Nat.zero_le _⟩
  | k + 1 => by
    obtain ⟨Ck, hCk⟩ := exists_cumulativeExponent_le C c k
    refine ⟨Ck + (C * (1 + (1 + c + Ck)) ^ C + (1 + c + Ck) * C), fun r => ?_⟩
    have hr : r ≤ polyBound 1 r := by
      unfold polyBound
      rw [pow_one, one_mul]
      omega
    have h1 : r + c + cumulativeExponent C c r k ≤ polyBound (1 + c + Ck) r :=
      polyBound_add (polyBound_add hr (le_polyBound_const c r)) (hCk r)
    exact polyBound_add (hCk r) (polyBound_comp (C₂ := C) h1)

theorem sum_comp_le_sum_range {α : Type*} (S : Finset α) {idx : α → ℕ} (hidx : Injective idx)
    (b : ℕ → ℕ) {k : ℕ} (hS : ∀ x ∈ S, idx x < k) :
    ∑ x ∈ S, b (idx x) ≤ ∑ i ∈ range k, b i := by
  classical
  rw [← sum_image (by intro x _ y _ h; exact hidx h)]
  refine sum_le_sum_of_subset fun i hi => ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hi
  exact mem_range.2 (hS x hx)

theorem exists_phaseInverse (hG : Statements.GowersNormRankBound) (s d : ℕ) :
    ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (n r : ℕ) (P : (Fin n → ZMod p) → UnitAddCircle),
      IsNonclassicalPoly d P →
      ((p : ℝ) ^ r)⁻¹ ≤ ‖gowersAvg (s + 1) (fun x => (AddCircle.toCircle (P x) : ℂ))‖ →
      ∃ Q : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly s Q ∧
        ((p : ℝ) ^ (C * (1 + r) ^ C))⁻¹ ≤ ‖𝔼 x, (AddCircle.toCircle (P x - Q x) : ℂ)‖ := by
  obtain ⟨CR, hCR⟩ := exists_phaseApproximation hG s d
  obtain ⟨CK, hCK⟩ :=
    exists_cumulativeExponent_le CR (s + 2) (Fintype.card (Fin (s + 1) → Bool))
  refine ⟨1 + 1 + CK, fun p hp n r P hP hPr => ?_⟩
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  let ω0 : Fin (s + 1) → Bool := fun _ => false
  let idx : (Fin (s + 1) → Bool) → ℕ := fun ω =>
    (Fintype.equivFin (Fin (s + 1) → Bool) ω : ℕ)
  have hidx : Injective idx := Fin.val_injective.comp (Fintype.equivFin _).injective
  have hidxK : ∀ ω, idx ω < Fintype.card (Fin (s + 1) → Bool) := fun ω =>
    (Fintype.equivFin _ ω).isLt
  choose J hJ a Qω hQdeg hW hsm using fun ω : Fin (s + 1) → Bool =>
    hCR p n (r + (s + 2) + cumulativeExponent CR (s + 2) r (idx ω)) P hP
  let _ : ∀ ω, Fintype (J ω) := hJ
  have hpow : ∀ k (S : Finset (Fin (s + 1) → Bool)), (∀ ω ∈ S, idx ω < k) →
      ∏ ω ∈ S, (p : ℝ) ^ polyBound CR (r + (s + 2) + cumulativeExponent CR (s + 2) r (idx ω)) ≤
        (p : ℝ) ^ cumulativeExponent CR (s + 2) r k := by
    intro k S hS
    rw [prod_pow_eq_pow_sum]
    refine pow_le_pow_right₀ hp1 ?_
    rw [cumulativeExponent_eq_sum CR (s + 2) r k]
    exact sum_comp_le_sum_range S hidx
      (fun i => polyBound CR (r + (s + 2) + cumulativeExponent CR (s + 2) r i)) hS
  have hprod : ∀ k (S : Finset (Fin (s + 1) → Bool)), (∀ ω ∈ S, idx ω < k) →
      ∏ ω ∈ S, ∑ j, ‖a ω j‖ ≤ (p : ℝ) ^ cumulativeExponent CR (s + 2) r k := by
    intro k S hS
    refine le_trans ?_ (hpow k S hS)
    clear hS
    induction S using Finset.induction_on with
    | empty => simp
    | insert ω S hω ih =>
      rw [prod_insert hω, prod_insert hω]
      exact mul_le_mul (hW ω) ih (prod_nonneg fun ω _ => sum_nonneg fun j _ => norm_nonneg _)
        (pow_pos hp0 _).le
  let Fk : ℕ → (Fin (s + 1) → Bool) → (Fin n → ZMod p) → ℂ := fun k ω x =>
    if ω ≠ ω0 ∧ idx ω < k then ∑ j, a ω j * (AddCircle.toCircle (Qω ω j x) : ℂ)
    else (AddCircle.toCircle (P x) : ℂ)
  have hstep : ∀ k, ‖gowersInner (s + 1) (Fk k) - gowersInner (s + 1) (Fk (k + 1))‖ ≤
      ((p : ℝ) ^ (r + (s + 2)))⁻¹ := by
    intro k
    by_cases hk : ∃ ω, ω ≠ ω0 ∧ idx ω = k
    · obtain ⟨ωk, hωk0, hωkk⟩ := hk
      have e1 : Fk k = update (Fk k) ωk fun x => (AddCircle.toCircle (P x) : ℂ) := by
        refine eq_update_of_apply_eq fun x => ?_
        show (if ωk ≠ ω0 ∧ idx ωk < k then _ else _) = _
        rw [ite_eq_right (show ¬(ωk ≠ ω0 ∧ idx ωk < k) from fun h =>
          absurd h.2 (by rw [hωkk]; exact lt_irrefl k))]
      have e2 : Fk (k + 1) = update (Fk k) ωk
          fun x => ∑ j, a ωk j * (AddCircle.toCircle (Qω ωk j x) : ℂ) := by
        funext ω x
        by_cases hω : ω = ωk
        · subst hω
          rw [update_self]
          show (if ω ≠ ω0 ∧ idx ω < k + 1 then _ else _) = _
          rw [ite_eq_left (show ω ≠ ω0 ∧ idx ω < k + 1 from ⟨hωk0, by omega⟩)]
        · rw [update_of_ne hω]
          have hne : idx ω ≠ k := fun h => hω (hidx (h.trans hωkk.symm))
          show (if ω ≠ ω0 ∧ idx ω < k + 1 then _ else _) =
            (if ω ≠ ω0 ∧ idx ω < k then _ else _)
          by_cases hc : ω ≠ ω0 ∧ idx ω < k
          · rw [ite_eq_left (show ω ≠ ω0 ∧ idx ω < k + 1 from ⟨hc.1, Nat.lt_succ_of_lt hc.2⟩),
              ite_eq_left hc]
          · rw [ite_eq_right (show ¬(ω ≠ ω0 ∧ idx ω < k + 1) from fun h =>
                hc ⟨h.1, lt_of_le_of_ne (Nat.lt_succ_iff.1 h.2) hne⟩), ite_eq_right hc]
      have e3 : gowersInner (s + 1) (Fk k) - gowersInner (s + 1) (Fk (k + 1)) =
          gowersInner (s + 1) (update (Fk k) ωk fun x => (AddCircle.toCircle (P x) : ℂ) -
            ∑ j, a ωk j * (AddCircle.toCircle (Qω ωk j x) : ℂ)) := by
        rw [gowersInner_update_sub, ← e1, ← e2]
      have hS : ωk ∉ univ.filter fun ω => ω ≠ ω0 ∧ idx ω < k := fun h =>
        absurd (mem_filter.1 h).2.2 (by rw [hωkk]; exact lt_irrefl k)
      rw [e3]
      refine (norm_gowersInner_le_of_expansion (hsm ωk) a
        (fun ω j x => (AddCircle.toCircle (Qω ω j x) : ℂ)) (fun ω j x => (norm_toCircle _).le)
        (univ.filter fun ω => ω ≠ ω0 ∧ idx ω < k) hS
        (update (Fk k) ωk fun x => (AddCircle.toCircle (P x) : ℂ) -
          ∑ j, a ωk j * (AddCircle.toCircle (Qω ωk j x) : ℂ)) (update_self _ _ _) ?_ ?_).trans ?_
      · intro ω hω x
        have hω' := (mem_filter.1 hω).2
        have hne : ω ≠ ωk := fun h => absurd hω'.2 (by rw [h, hωkk]; exact lt_irrefl k)
        rw [update_of_ne hne]
        exact ite_eq_left hω'
      · intro ω hω hωS x
        rw [update_of_ne hω]
        have hc : ¬(ω ≠ ω0 ∧ idx ω < k) := fun h => hωS (mem_filter.2 ⟨mem_univ _, h⟩)
        rw [show Fk k ω x = (AddCircle.toCircle (P x) : ℂ) from ite_eq_right hc]
        exact (norm_toCircle _).le
      · have h1 := hprod k (univ.filter fun ω => ω ≠ ω0 ∧ idx ω < k)
          fun ω hω => (mem_filter.1 hω).2.2
        rw [hωkk, pow_add (p : ℝ) (r + (s + 2)) (cumulativeExponent CR (s + 2) r k), mul_inv,
          mul_assoc]
        calc ((p : ℝ) ^ (r + (s + 2)))⁻¹ * (((p : ℝ) ^ cumulativeExponent CR (s + 2) r k)⁻¹ *
              ∏ ω ∈ univ.filter (fun ω => ω ≠ ω0 ∧ idx ω < k), ∑ j, ‖a ω j‖) ≤
            ((p : ℝ) ^ (r + (s + 2)))⁻¹ * (((p : ℝ) ^ cumulativeExponent CR (s + 2) r k)⁻¹ *
              (p : ℝ) ^ cumulativeExponent CR (s + 2) r k) := by gcongr
          _ = ((p : ℝ) ^ (r + (s + 2)))⁻¹ := by
            rw [inv_mul_cancel₀ (pow_pos hp0 _).ne', mul_one]
    · have e : Fk (k + 1) = Fk k := by
        funext ω x
        show (if ω ≠ ω0 ∧ idx ω < k + 1 then _ else _) = (if ω ≠ ω0 ∧ idx ω < k then _ else _)
        by_cases hc : ω ≠ ω0 ∧ idx ω < k
        · rw [ite_eq_left (show ω ≠ ω0 ∧ idx ω < k + 1 from ⟨hc.1, Nat.lt_succ_of_lt hc.2⟩),
            ite_eq_left hc]
        · rw [ite_eq_right (show ¬(ω ≠ ω0 ∧ idx ω < k + 1) from fun h => hc ⟨h.1,
              lt_of_le_of_ne (Nat.lt_succ_iff.1 h.2) fun h' => hk ⟨ω, h.1, h'⟩⟩), ite_eq_right hc]
      rw [e, sub_self, norm_zero]
      positivity
  have htel : ∀ k : ℕ, ‖gowersAvg (s + 1) (fun x => (AddCircle.toCircle (P x) : ℂ)) -
      gowersInner (s + 1) (Fk k)‖ ≤ k * ((p : ℝ) ^ (r + (s + 2)))⁻¹ := by
    intro k
    induction k with
    | zero =>
      have e : Fk 0 = fun _ x => (AddCircle.toCircle (P x) : ℂ) := by
        funext ω x
        show (if ω ≠ ω0 ∧ idx ω < 0 then _ else _) = _
        rw [ite_eq_right (show ¬(ω ≠ ω0 ∧ idx ω < 0) from fun h => Nat.not_lt_zero _ h.2)]
      rw [e, gowersAvg_eq_gowersInner, sub_self, norm_zero]
      simp
    | succ k ih =>
      calc _ ≤ ‖gowersAvg (s + 1) (fun x => (AddCircle.toCircle (P x) : ℂ)) -
              gowersInner (s + 1) (Fk k)‖ +
            ‖gowersInner (s + 1) (Fk k) - gowersInner (s + 1) (Fk (k + 1))‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ k * ((p : ℝ) ^ (r + (s + 2)))⁻¹ + ((p : ℝ) ^ (r + (s + 2)))⁻¹ :=
            add_le_add ih (hstep k)
        _ = ((k + 1 : ℕ) : ℝ) * ((p : ℝ) ^ (r + (s + 2)))⁻¹ := by
            push_cast
            ring
  have hKe : Fintype.card (Fin (s + 1) → Bool) = 2 ^ (s + 1) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hK : (Fintype.card (Fin (s + 1) → Bool) : ℝ) * ((p : ℝ) ^ (r + (s + 2)))⁻¹ ≤
      ((p : ℝ) ^ (r + 1))⁻¹ := by
    have hKp : (Fintype.card (Fin (s + 1) → Bool) : ℝ) ≤ (p : ℝ) ^ (s + 1) := by
      rw [hKe]
      push_cast
      exact pow_le_pow_left₀ (by norm_num) hp2 _
    rw [show r + (s + 2) = (r + 1) + (s + 1) by ring, pow_add (p : ℝ) (r + 1) (s + 1), mul_inv]
    calc (Fintype.card (Fin (s + 1) → Bool) : ℝ) *
          (((p : ℝ) ^ (r + 1))⁻¹ * ((p : ℝ) ^ (s + 1))⁻¹) =
          ((p : ℝ) ^ (r + 1))⁻¹ *
            ((Fintype.card (Fin (s + 1) → Bool) : ℝ) * ((p : ℝ) ^ (s + 1))⁻¹) := by ring
      _ ≤ ((p : ℝ) ^ (r + 1))⁻¹ * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc _ ≤ (p : ℝ) ^ (s + 1) * ((p : ℝ) ^ (s + 1))⁻¹ :=
                mul_le_mul_of_nonneg_right hKp (by positivity)
            _ = 1 := mul_inv_cancel₀ (pow_pos hp0 _).ne'
      _ = _ := mul_one _
  have hlow : ((p : ℝ) ^ (r + 1))⁻¹ ≤
      ‖gowersInner (s + 1) (Fk (Fintype.card (Fin (s + 1) → Bool)))‖ := by
    have h1 := htel (Fintype.card (Fin (s + 1) → Bool))
    have h2 := norm_sub_norm_le (gowersAvg (s + 1) (fun x => (AddCircle.toCircle (P x) : ℂ)))
      (gowersInner (s + 1) (Fk (Fintype.card (Fin (s + 1) → Bool))))
    have h3 : ((p : ℝ) ^ r)⁻¹ = p * ((p : ℝ) ^ (r + 1))⁻¹ := by
      rw [pow_succ, mul_inv, ← mul_assoc, mul_comm (p : ℝ), mul_assoc,
        mul_inv_cancel₀ hp0.ne', mul_one]
    have h4 : 2 * ((p : ℝ) ^ (r + 1))⁻¹ ≤ p * ((p : ℝ) ^ (r + 1))⁻¹ :=
      mul_le_mul_of_nonneg_right hp2 (by positivity)
    linarith
  obtain ⟨Φ, hΦS, hΦF, hΦ⟩ := exists_le_norm_gowersInner_choice a
    (fun ω j x => (AddCircle.toCircle (Qω ω j x) : ℂ))
    (fun ω => (p : ℝ) ^ polyBound CR (r + (s + 2) + cumulativeExponent CR (s + 2) r (idx ω)))
    hW (fun ω => pow_pos hp0 _) (univ.erase ω0) (Fk (Fintype.card (Fin (s + 1) → Bool)))
    (fun ω hω x => ite_eq_left (show ω ≠ ω0 ∧ idx ω < Fintype.card (Fin (s + 1) → Bool) from
      ⟨(mem_erase.1 hω).1, hidxK ω⟩)) _
    (inv_pos.2 (pow_pos hp0 _)) hlow
  have hR : ∀ ω, ∃ R : (Fin n → ZMod p) → UnitAddCircle, (ω ≠ ω0 → IsNonclassicalPoly s R) ∧
      (ω = ω0 → R = P) ∧ ∀ x, Φ ω x = (AddCircle.toCircle (R x) : ℂ) := by
    intro ω
    by_cases h : ω = ω0
    · refine ⟨P, fun h' => absurd h h', fun _ => rfl, fun x => ?_⟩
      rw [h]
      rw [hΦF _ (notMem_erase _ _)]
      show (if ω0 ≠ ω0 ∧ idx ω0 < Fintype.card (Fin (s + 1) → Bool) then _ else _) = _
      rw [ite_eq_right (show ¬(ω0 ≠ ω0 ∧ idx ω0 < Fintype.card (Fin (s + 1) → Bool)) from
        fun h' => h'.1 rfl)]
    · obtain ⟨j, hj⟩ := hΦS ω (mem_erase.2 ⟨h, mem_univ _⟩)
      exact ⟨Qω ω j, fun _ => hQdeg ω j, fun h' => absurd h' h, fun x => congrFun hj x⟩
  choose Rv hRvdeg hRv0 hRvΦ using hR
  have hΦR : Φ = fun ω x => (AddCircle.toCircle (Rv ω x) : ℂ) :=
    funext fun ω => funext fun x => hRvΦ ω x
  obtain ⟨Qh, hQh⟩ : ∃ Qh : (Fin (s + 1) → Fin n → ZMod p) → (Fin n → ZMod p) → UnitAddCircle,
      ∀ h x, Qh h x = (-1 : ℤ) •
        ∑ ω ∈ univ.erase ω0, ((-1 : ℤ) ^ #{i | ω i}) • Rv ω (x + cubeSum ω h) :=
    ⟨_, fun _ _ => rfl⟩
  have hsum : ∀ (x : Fin n → ZMod p) (h : Fin (s + 1) → Fin n → ZMod p),
      ∑ ω, ((-1 : ℤ) ^ #{i | ω i}) • Rv ω (x + cubeSum ω h) = P x - Qh h x := by
    intro x h
    rw [hQh, neg_one_zsmul, sub_neg_eq_add, ← add_sum_erase univ _ (mem_univ ω0),
      hRv0 ω0 rfl]
    congr 1
    simp [ω0, cubeSum]
  rw [hΦR, gowersInner_toCircle] at hΦ
  simp only [hsum] at hΦ
  obtain ⟨h₀, -, hh₀⟩ := exists_max_image univ
    (fun h => ‖𝔼 x, (AddCircle.toCircle (P x - Qh h x) : ℂ)‖) univ_nonempty
  have hmax : ‖𝔼 x, 𝔼 h : Fin (s + 1) → Fin n → ZMod p,
      (AddCircle.toCircle (P x - Qh h x) : ℂ)‖ ≤
      ‖𝔼 x, (AddCircle.toCircle (P x - Qh h₀ x) : ℂ)‖ := by
    rw [expect_comm]
    calc _ ≤ 𝔼 h : Fin (s + 1) → Fin n → ZMod p,
          ‖𝔼 x, (AddCircle.toCircle (P x - Qh h x) : ℂ)‖ := RCLike.norm_expect_le (K := ℝ)
      _ ≤ 𝔼 _h : Fin (s + 1) → Fin n → ZMod p,
          ‖𝔼 x, (AddCircle.toCircle (P x - Qh h₀ x) : ℂ)‖ :=
          expect_le_expect fun h _ => hh₀ h (mem_univ _)
      _ = _ := Finset.expect_const univ_nonempty _
  refine ⟨Qh h₀, ?_, ?_⟩
  · rw [show Qh h₀ = fun x => _ from funext (hQh h₀)]
    exact (IsNonclassicalPoly.sum (univ.erase ω0) fun ω hω =>
      (IsNonclassicalPoly.comp_addMonoidHom (hRvdeg ω (mem_erase.1 hω).1)
        (AddMonoidHom.id _) (cubeSum ω h₀)).zsmul ((-1 : ℤ) ^ #{i | ω i})).zsmul (-1)
  · have hY : ((p : ℝ) ^ (r + 1))⁻¹ ≤ (p : ℝ) ^ cumulativeExponent CR (s + 2) r
        (Fintype.card (Fin (s + 1) → Bool)) *
          ‖𝔼 x, (AddCircle.toCircle (P x - Qh h₀ x) : ℂ)‖ :=
      hΦ.trans (mul_le_mul (hpow _ _ fun ω _ => hidxK ω) hmax (norm_nonneg _)
        (pow_pos hp0 _).le)
    have hr : r ≤ polyBound 1 r := by
      unfold polyBound
      rw [pow_one, one_mul]
      omega
    have hexp : r + 1 + cumulativeExponent CR (s + 2) r (Fintype.card (Fin (s + 1) → Bool)) ≤
        polyBound (1 + 1 + CK) r :=
      polyBound_add (polyBound_add hr (le_polyBound_const 1 r)) (hCK r)
    calc ((p : ℝ) ^ ((1 + 1 + CK) * (1 + r) ^ (1 + 1 + CK)))⁻¹ ≤
          ((p : ℝ) ^ (r + 1 + cumulativeExponent CR (s + 2) r
            (Fintype.card (Fin (s + 1) → Bool))))⁻¹ :=
          inv_anti₀ (pow_pos hp0 _) (pow_le_pow_right₀ hp1 hexp)
      _ = ((p : ℝ) ^ (r + 1))⁻¹ * ((p : ℝ) ^ cumulativeExponent CR (s + 2) r
            (Fintype.card (Fin (s + 1) → Bool)))⁻¹ := by
          rw [pow_add (p : ℝ) (r + 1), mul_inv]
      _ ≤ ((p : ℝ) ^ cumulativeExponent CR (s + 2) r (Fintype.card (Fin (s + 1) → Bool)) *
            ‖𝔼 x, (AddCircle.toCircle (P x - Qh h₀ x) : ℂ)‖) *
            ((p : ℝ) ^ cumulativeExponent CR (s + 2) r
              (Fintype.card (Fin (s + 1) → Bool)))⁻¹ :=
          mul_le_mul_of_nonneg_right hY (by positivity)
      _ = ‖𝔼 x, (AddCircle.toCircle (P x - Qh h₀ x) : ℂ)‖ := by
          rw [mul_comm ((p : ℝ) ^ _) _, mul_inv_cancel_right₀ (pow_pos hp0 _).ne']


theorem polynomialPhaseInverse_of_gowersNormRankBound (hG : Statements.GowersNormRankBound) :
    Statements.PolynomialPhaseInverse := by
  intro d
  choose C hC using fun s => exists_phaseInverse hG s d
  refine ⟨∑ s ∈ range d, C s, fun p hp s n r P hP hPr => ?_⟩
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  rcases lt_or_ge s d with hs | hs
  · obtain ⟨Q, hQ, hQP⟩ := hC s p n r P hP hPr
    refine ⟨Q, hQ, le_trans ?_ hQP⟩
    have hle : C s ≤ ∑ s ∈ range d, C s :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 hs)
    exact inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ hp1
      (Nat.mul_le_mul hle (Nat.pow_le_pow_right (by omega) hle)))
  · refine ⟨P, hP.mono hs, ?_⟩
    simp only [sub_self, AddCircle.toCircle_zero, Circle.coe_one, Fintype.expect_const,
      norm_one]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hp1)

end

end B0105
