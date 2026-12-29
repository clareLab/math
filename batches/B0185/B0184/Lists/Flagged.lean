module

public import B0184.Lists.Block

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {m : ℕ}

def complement (u : Bits m) : Bits m := fun i => !(u i)

def subsetCode (a : ℕ) (u : Bits m) : ℕ := Nat.pair 0 (Nat.pair a (code u))

def fullCode (u : Bits m) : ℕ := Nat.pair 1 (code u)

theorem subsetCode_inj {a a' : ℕ} {u u' : Bits m} (h : subsetCode a u = subsetCode a' u') :
    a = a' ∧ u = u' := by
  unfold subsetCode at h
  obtain ⟨-, h2⟩ := Nat.pair_eq_pair.1 h
  obtain ⟨h3, h4⟩ := Nat.pair_eq_pair.1 h2
  exact ⟨h3, code_injective h4⟩

theorem fullCode_inj {u u' : Bits m} (h : fullCode u = fullCode u') : u = u' :=
  code_injective (Nat.pair_eq_pair.1 h).2

theorem subsetCode_ne_fullCode (a : ℕ) (u u' : Bits m) : subsetCode a u ≠ fullCode u' :=
  pair_tag_ne (by norm_num)

theorem fullCode_ne_subsetCode (a : ℕ) (u u' : Bits m) : fullCode u' ≠ subsetCode a u :=
  fun h => subsetCode_ne_fullCode a u u' h.symm

theorem complement_ne_partner (x : Bits m) {s : Fin m} (hx : x s = false) :
    complement x ≠ partner x s := by
  intro h
  have := congrFun h s
  rw [partner_same, hx] at this
  simp [complement, hx] at this

theorem power_complement (ε : ℝ) (x : Bits m) :
    power (erasure ε) m (x, complement x) = ((1 - ε) / 2) ^ m := by
  simp only [power, complement, erasure_not, prod_const, card_univ, Fintype.card_fin]

def erasureCount (z : Bits m × Bits m) : ℕ :=
  (univ.filter fun i => z.1 i = false ∧ z.2 i = false).card

theorem erasureCount_complement (x : Bits m) : erasureCount (x, complement x) = 0 := by
  unfold erasureCount
  rw [card_eq_zero, filter_eq_empty_iff]
  intro i _ h
  simp [complement] at h

theorem power_of_erasureCount_zero (ε : ℝ) {x y : Bits m} (h : erasureCount (x, y) = 0)
    (hy : y ≠ complement x) : power (erasure ε) m (x, y) = 0 := by
  unfold erasureCount at h
  rw [card_eq_zero, filter_eq_empty_iff] at h
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ complement x i := by
    by_contra hc
    push Not at hc
    exact hy (funext hc)
  have hxy : x i = true ∧ y i = true := by
    have := h (mem_univ i)
    simp only [complement] at hi
    cases hx : x i <;> cases hy' : y i <;> simp_all
  simp only [power]
  exact prod_eq_zero (mem_univ i) (by rw [hxy.1, hxy.2]; rfl)

section Flags

variable (g : PositionLists m)

abbrev FlagSpace := (g.Ω × Bits m) ⊕ ((g.Ω × Bits m) ⊕ ((g.Ω × Bits m) ⊕ Bits m))

def flagWeight (e d q : ℝ) : FlagSpace g → ℝ :=
  sumWeight (fun z => e * parityWeight g true z)
    (sumWeight (fun z => d * q * (g.μ z.1 / 2 ^ m))
      (sumWeight (fun z => d * q * (g.μ z.1 / 2 ^ m)) (fun _ => d * (1 - 2 * q) / 2 ^ m)))

def flagX : FlagSpace g → Bits m :=
  Sum.elim (fun z => z.2) (Sum.elim (fun z => z.2) (Sum.elim (fun z => z.2) id))

def flagY : FlagSpace g → Bits m :=
  Sum.elim (fun z => partner z.2 (g.S z.1))
    (Sum.elim (fun z => complement z.2) (Sum.elim (fun z => complement z.2) complement))

def flagC : FlagSpace g → ℕ :=
  Sum.elim (fun z => subsetCode (g.A z.1) (outside z.2 (g.left (g.A z.1))))
    (Sum.elim (fun z => subsetCode (g.A z.1) (outside z.2 (g.left (g.A z.1))))
      (Sum.elim (fun z => fullCode z.2) fullCode))

def flagD : FlagSpace g → ℕ :=
  Sum.elim (fun z => subsetCode (g.B z.1) (outside (flipAt z.2 (g.S z.1)) (g.right (g.B z.1))))
    (Sum.elim (fun z => fullCode z.2)
      (Sum.elim (fun z => subsetCode (g.B z.1) (outside z.2 (g.right (g.B z.1)))) fullCode))

theorem law_smul_weight {Ω α : Type} [Fintype Ω] (c : ℝ) (w : Ω → ℝ) (f : Ω → α) (x : α) :
    law (fun ω => c * w ω) f x = c * law w f x := by
  rw [law_def, law_def, mul_sum]

theorem law_slice {α : Type} (c : ℝ) (F : Bits m → α) (x : α) :
    law (fun z : g.Ω × Bits m => c * (g.μ z.1 / 2 ^ m)) (fun z => F z.2) x =
      c * law (fun _ : Bits m => 1 / 2 ^ m) F x := by
  simp only [law_def, sum_filter, Fintype.sum_prod_type]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : F u = x
  · simp only [h, ite_true]
    rw [← mul_sum, ← sum_div, g.isLaw.2]
  · simp [h]

theorem law_uniform_complement (c : ℝ) (x y : Bits m) :
    law (fun _ : Bits m => c) (fun u => (u, complement u)) (x, y) =
      if y = complement x then c else 0 := by
  rw [law_def, sum_filter, Fintype.sum_eq_single x fun u hu => by simp [Prod.mk.injEq, hu]]
  by_cases h : y = complement x
  · subst h
    simp
  · have h' : complement x ≠ y := fun e => h e.symm
    simp [h, h']

theorem erasureCount_eq_one_iff (z : Bits m × Bits m) : erasureCount z = 1 ↔ OneErasure z :=
  Iff.rfl

theorem law_flag_cell (hm : 0 < m) (ε κ q : ℝ) (x y : Bits m) :
    law (flagWeight g (κ * oneErasureProb ε m) (κ * (1 - ε) ^ m) q)
        (fun ω => (flagX g ω, flagY g ω)) (x, y) =
      κ * (if erasureCount (x, y) ≤ 1 then power (erasure ε) m (x, y) else 0) := by
  rw [flagWeight, law_sumWeight, law_sumWeight, law_sumWeight]
  simp only [flagX, flagY, Sum.elim_inl, Sum.elim_inr, id]
  have hE : law (fun z => κ * oneErasureProb ε m * parityWeight g true z)
      (fun z => (z.2, partner z.2 (g.S z.1))) (x, y) =
      κ * (if OneErasure (x, y) then power (erasure ε) m (x, y) else 0) := by
    rw [← law_block_left g ε hm, ← law_smul_weight]
    simp only [mul_assoc]
  have hL := law_slice g (κ * (1 - ε) ^ m * q) (fun u => (u, complement u)) (x, y)
  have hN : law (fun _ : Bits m => κ * (1 - ε) ^ m * (1 - 2 * q) / 2 ^ m)
      (fun u => (u, complement u)) (x, y) =
      if y = complement x then κ * (1 - ε) ^ m * (1 - 2 * q) / 2 ^ m else 0 :=
    law_uniform_complement _ x y
  rw [law_uniform_complement] at hL
  rw [hE, hL, hN]
  have hpow : ((1 - ε) / 2) ^ m = (1 - ε) ^ m / 2 ^ m := div_pow _ _ _
  by_cases h1 : OneErasure (x, y)
  · have h1' : erasureCount (x, y) = 1 := h1
    have hy : y ≠ complement x := by
      intro hy
      rw [hy, erasureCount_complement] at h1'
      exact absurd h1' (by norm_num)
    have hc : erasureCount (x, y) ≤ 1 := h1'.le
    rw [ite_eq_left h1, ite_eq_right hy, ite_eq_right hy, ite_eq_left hc]
    ring
  · by_cases hy : y = complement x
    · subst hy
      have hc : erasureCount (x, complement x) ≤ 1 := by rw [erasureCount_complement]; norm_num
      rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left hc, power_complement, hpow]
      field_simp
      ring
    · rw [ite_eq_right h1, ite_eq_right hy, ite_eq_right hy]
      split_ifs with hc
      · have h1' : erasureCount (x, y) ≠ 1 := h1
        have h0 : erasureCount (x, y) = 0 := by omega
        rw [power_of_erasureCount_zero ε h0 hy]
        ring
      · ring

theorem flagWeight_nonneg {e d q : ℝ} (he : 0 ≤ e) (hd : 0 ≤ d) (hq : 0 ≤ q) (hq2 : 2 * q ≤ 1)
    (ω : FlagSpace g) : 0 ≤ flagWeight g e d q ω := by
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have hs : ∀ z : g.Ω × Bits m, 0 ≤ d * q * (g.μ z.1 / 2 ^ m) := fun z =>
    mul_nonneg (mul_nonneg hd hq) (div_nonneg (g.isLaw.1 z.1) h2.le)
  exact sumWeight_nonneg (fun z => mul_nonneg he ((isLaw_parityWeight g true).1 z))
    (sumWeight_nonneg hs (sumWeight_nonneg hs
      (fun _ => div_nonneg (mul_nonneg hd (by linarith)) h2.le))) ω

theorem sum_flagWeight (e d q : ℝ) : ∑ ω, flagWeight g e d q ω = e + d := by
  have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
  have h1 : ∑ z : g.Ω × Bits m, g.μ z.1 / 2 ^ m = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [sum_const, card_univ, card_bits, nsmul_eq_mul]
    have : ∀ ω, ((2 ^ m : ℕ) : ℝ) * (g.μ ω / 2 ^ m) = g.μ ω := fun ω => by
      push_cast
      field_simp
    rw [sum_congr rfl fun ω _ => this ω, g.isLaw.2]
  have h3 : ∑ _u : Bits m, d * (1 - 2 * q) / 2 ^ m = d * (1 - 2 * q) := by
    rw [sum_const, card_univ, card_bits, nsmul_eq_mul]
    push_cast
    field_simp
  simp only [flagWeight, sum_sumWeight, ← mul_sum, (isLaw_parityWeight g true).2, h1, h3]
  ring

end Flags

end B0184
