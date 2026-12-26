module

public import B0046.Parity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0046

variable {n : ℕ}

def moment (k : ℕ) (r : Weighting n) : {A : Finset (Fin n) // A.card < k} → ℤ :=
  fun A => r A.1 fun _ => true

def momentSet (k : ℕ) (S : Family n) : Set ({A : Finset (Fin n) // A.card < k} → ℤ) :=
  {y | ∃ r, Compatible k r ∧ Supported S r ∧ moment k r = y}

theorem add_flipAt_eq {k : ℕ} {r : Weighting n} (hr : Compatible k r) {U : Finset (Fin n)}
    (hU : U.card ≤ k) (i : {x // x ∈ U}) (u : Partial U) :
    r U u + r U (flipAt i u) = r (U.erase i.1) (restrict (Finset.erase_subset i.1 U) u) := by
  rw [← marginal_erase, hr _ _ _ hU]

theorem dvd_of_moment {k : ℕ} {r : Weighting n} (hr : Compatible k r) {c : ℤ}
    (hm : ∀ A, c ∣ moment k r A) : ∀ U : Finset (Fin n), U.card < k → ∀ u, c ∣ r U u := by
  suffices key : ∀ m, ∀ U : Finset (Fin n), U.card = m → m < k → ∀ u, c ∣ r U u from
    fun U hU => key _ U rfl hU
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro U hUm hmk
    apply dvd_of_flipAt (r U) (fun _ => true) (hm ⟨U, hUm ▸ hmk⟩)
    intro i u
    rw [add_flipAt_eq hr (by omega) i u]
    have hcard : (U.erase i.1).card = m - 1 := by rw [Finset.card_erase_of_mem i.2, hUm]
    have hpos : 0 < m := hUm ▸ Finset.card_pos.2 ⟨i.1, i.2⟩
    exact ih (m - 1) (by omega) _ hcard (by omega) _

theorem eq_of_moment_eq {k : ℕ} {r r' : Weighting n} (hr : Compatible k r)
    (hr' : Compatible k r') (hm : moment k r = moment k r') :
    ∀ U : Finset (Fin n), U.card < k → r U = r' U := by
  intro U hU
  have h := dvd_of_moment (hr.sub hr') (c := 0) (fun A => by
    have e := congrFun hm A
    simp only [moment] at e
    simp [moment, e]) U hU
  funext u
  exact sub_eq_zero.1 (zero_dvd_iff.1 (h u))

theorem card_lt_of_ssubset {k : ℕ} {U W : Finset (Fin n)} (h : U ⊆ W) (hne : U ≠ W)
    (hW : W.card ≤ k) : U.card < k :=
  lt_of_lt_of_le (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨h, hne⟩)) hW

theorem mem_momentSet_of_smul {k : ℕ} {S : Family n} {c : ℤ} (hc : c ≠ 0)
    {y : {A : Finset (Fin n) // A.card < k} → ℤ} (hy : c • y ∈ momentSet k S) :
    y ∈ momentSet k S := by
  classical
  obtain ⟨r, hr, hs, hm⟩ := hy
  have hmy : ∀ A, r A.1 (fun _ => true) = c * y A := fun A => by
    have e := congrFun hm A
    simpa [moment] using e
  have hlow := dvd_of_moment hr fun A => ⟨y A, hmy A⟩
  obtain ⟨z, hz0, hzf, hzr⟩ : ∃ z : Weighting n, (∀ U, k < U.card → z U = 0) ∧
      (∀ U, U.card = k → (∀ t, S U t) →
        z U = fun u => r U u - r U (fun _ => true) * parity U u) ∧
      (∀ U, U.card ≤ k → ¬ (U.card = k ∧ ∀ t, S U t) → z U = r U) := by
    refine ⟨fun U => if k < U.card then 0 else if U.card = k ∧ ∀ t, S U t then
        fun u => r U u - r U (fun _ => true) * parity U u else r U, ?_, ?_, ?_⟩
    · intro U hU
      simp [hU]
    · intro U hU hf
      simp [hU, hf]
    · intro U hU hn
      simp only [show ¬ k < U.card by omega, ite_false]
      exact ite_eq_right hn
  have hflip : ∀ U : Finset (Fin n), U.card = k → ∀ i u, c ∣ r U u + r U (flipAt i u) := by
    intro U hU i u
    rw [add_flipAt_eq hr hU.le i u]
    have hpos : 0 < U.card := Finset.card_pos.2 ⟨i.1, i.2⟩
    exact hlow _ (by rw [Finset.card_erase_of_mem i.2]; omega) _
  have hzd : ∀ U u, c ∣ z U u := by
    intro U
    rcases lt_trichotomy U.card k with hlt | heq | hgt
    · rw [hzr U hlt.le fun e => (Nat.ne_of_lt hlt) e.1]
      exact hlow U hlt
    · by_cases hf : ∀ t, S U t
      · rw [hzf U heq hf]
        apply dvd_of_flipAt _ (fun _ => true)
        · simp [parity_top]
        · intro i u
          rw [parity_flipAt]
          have e : r U u - r U (fun _ => true) * parity U u +
              (r U (flipAt i u) - r U (fun _ => true) * -parity U u) =
              r U u + r U (flipAt i u) := by ring
          rw [e]
          exact hflip U heq i u
      · rw [hzr U heq.le fun e => hf e.2]
        push Not at hf
        obtain ⟨t₀, ht₀⟩ := hf
        apply dvd_of_flipAt _ t₀
        · have h0 : r U t₀ = 0 := by
            by_contra h
            exact ht₀ (hs U t₀ h)
          rw [h0]
          exact dvd_zero c
        · exact hflip U heq
    · rw [hz0 U hgt]
      intro u
      exact dvd_zero c
  let r' : Weighting n := fun U u => z U u / c
  have hz : ∀ U u, z U u = c * r' U u := fun U u => (Int.mul_ediv_cancel' (hzd U u)).symm
  have hzc : Compatible k z := by
    intro U W h hW
    by_cases hUW : U = W
    · subst hUW
      exact marginal_self h _
    · have hlt := card_lt_of_ssubset h hUW hW
      rw [hzr U hlt.le fun e => (Nat.ne_of_lt hlt) e.1]
      by_cases hf : W.card = k ∧ ∀ t, S W t
      · rw [hzf W hf.1 hf.2]
        have e : (fun u => r W u - r W (fun _ => true) * parity W u) =
            r W - fun u => r W (fun _ => true) * parity W u := rfl
        rw [e, marginal_sub, marginal_const_mul, marginal_parity h hUW, hr U W h hW]
        funext u
        simp
      · rw [hzr W hW hf, hr U W h hW]
  have hrc : Compatible k r' := by
    intro U W h hW
    funext u
    apply mul_left_cancel₀ hc
    calc c * marginal h (r' W) u = marginal h (fun w => c * r' W w) u := by
          rw [marginal_const_mul]
      _ = marginal h (z W) u := by
          congr 1
          funext w
          exact (hz W w).symm
      _ = z U u := by rw [hzc U W h hW]
      _ = c * r' U u := hz U u
  have hrs : Supported S r' := by
    intro U t ht
    have hzt : z U t ≠ 0 := by
      rw [hz]
      exact mul_ne_zero hc ht
    rcases lt_or_ge k U.card with hgt | hle
    · rw [hz0 U hgt] at hzt
      exact absurd rfl hzt
    · by_cases hf : U.card = k ∧ ∀ t, S U t
      · exact hf.2 t
      · rw [hzr U hle hf] at hzt
        exact hs U t hzt
  refine ⟨r', hrc, hrs, ?_⟩
  funext A
  have hA : z A.1 = r A.1 := hzr A.1 A.2.le fun e => (Nat.ne_of_lt A.2) e.1
  show z A.1 (fun _ => true) / c = y A
  rw [hA, hmy A, Int.mul_ediv_cancel_left _ hc]

theorem integerExtendable_lift {k : ℕ} {S T : Family n} (hL : momentSet k S ⊆ momentSet k T)
    {C : Finset (Fin n)} {s : Partial C} (hC : T C s) (he : IntegerExtendable k S C s) :
    IntegerExtendable k T C s := by
  classical
  obtain ⟨r, hs, hp, hr⟩ := integerExtendable_iff.1 he
  obtain ⟨r', hr', hs', hm⟩ := hL ⟨r, hr, hs, rfl⟩
  have heq := eq_of_moment_eq hr' hr hm
  refine integerExtendable_iff.2 ⟨Function.update r' C (r C), ?_, ?_, ?_⟩
  · intro U t ht
    by_cases hU : U = C
    · subst hU
      rw [Function.update_self, hp] at ht
      split_ifs at ht with h
      · subst h
        exact hC
      · exact absurd rfl ht
    · rw [Function.update_of_ne hU] at ht
      exact hs' U t ht
  · intro t
    rw [Function.update_self]
    exact hp t
  · intro U W h hW
    by_cases hWC : W = C
    · subst hWC
      by_cases hUW : U = W
      · subst hUW
        exact marginal_self h _
      · rw [Function.update_self, Function.update_of_ne hUW, hr U W h hW,
          heq U (card_lt_of_ssubset h hUW hW)]
    · rw [Function.update_of_ne hWC]
      by_cases hUC : U = C
      · subst hUC
        have hne : U ≠ W := fun e => hWC e.symm
        rw [Function.update_self, hr' U W h hW, heq U (card_lt_of_ssubset h hne hW)]
      · rw [Function.update_of_ne hUC]
        exact hr' U W h hW

end B0046
