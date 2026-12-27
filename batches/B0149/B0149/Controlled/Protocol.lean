module

public import B0059.Basic.Chars
public import B0059.Basic.ColumnMonomial
public import B0059.Basic.Resource
public import B0149.Controlled.Witness
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace B0149

open Matrix B0059 B0059.Statements Statements
open scoped Kronecker

noncomputable section

variable {J B : Type} [Fintype J] [DecidableEq J] [Fintype B] [DecidableEq B] {n : ℕ} [NeZero n]

def aliceFirst (e : J ≃ ZMod n) (r : ZMod n) : ColumnMonomial (J × ZMod n) (J × ZMod n) :=
  ⟨fun ξ => (ξ.1, 0), fun ξ => if ξ.2 - e ξ.1 = r then 1 else 0⟩

def aliceThird (e : J ≃ ZMod n) (s : ZMod n) : ColumnMonomial (J × ZMod n) (J × ZMod n) :=
  ⟨id, fun ξ => ZMod.stdAddChar (s * e ξ.1)⟩

def bobAmplitude (n : ℕ) [NeZero n] (s t : ZMod n) : ℂ :=
  (((Real.sqrt n)⁻¹ : ℝ) : ℂ) * ZMod.stdAddChar (-(s * t))

def bobSecond (V : J → Matrix B B ℂ) (e : J ≃ ZMod n) (r s : ZMod n) :
    Matrix (B × ZMod n) (B × ZMod n) ℂ :=
  fun ξ ζ => if ξ.2 = 0 then bobAmplitude n s (ζ.2 - r) * V (e.symm (ζ.2 - r)) ξ.1 ζ.1 else 0

omit [Fintype J] [DecidableEq J] [Fintype B] [DecidableEq B] in
theorem bobSecond_apply_zero (V : J → Matrix B B ℂ) (e : J ≃ ZMod n) (r s : ZMod n) (y w : B)
    (u : ZMod n) :
    bobSecond V e r s (y, 0) (w, u) = bobAmplitude n s (u - r) * V (e.symm (u - r)) y w :=
  ite_eq_left rfl

omit [Fintype J] [DecidableEq J] [Fintype B] [DecidableEq B] in
theorem bobSecond_apply_ne (V : J → Matrix B B ℂ) (e : J ≃ ZMod n) (r s : ZMod n) (y : B)
    {b : ZMod n} (hb : b ≠ 0) (ζ : B × ZMod n) : bobSecond V e r s (y, b) ζ = 0 :=
  ite_eq_right hb

theorem aliceFirst_complete (e : J ≃ ZMod n) :
    ∑ r, (aliceFirst e r).matᴴ * (aliceFirst e r).mat = 1 := by
  refine ColumnMonomial.complete_of_tgt _ (aliceFirst e 0).tgt (fun _ => rfl) ?_
  rintro ⟨j, t⟩ ⟨j', t'⟩ h
  have hj : j = j' := congrArg Prod.fst h
  subst hj
  simp only [aliceFirst]
  rw [Finset.sum_eq_single (t - e j)]
  · by_cases ht : t = t'
    · subst ht
      simp
    · have ht' : ¬(t' - e j = t - e j) := fun h' => ht (sub_left_injective h').symm
      rw [ite_eq_right ht', mul_zero, ite_eq_right]
      intro h'
      exact ht (congrArg Prod.snd h')
  · intro b _ hb
    rw [ite_eq_right (Ne.symm hb), star_zero, zero_mul]
  · intro h'
    exact absurd (Finset.mem_univ _) h'

theorem aliceThird_unitary (e : J ≃ ZMod n) (s : ZMod n) :
    (aliceThird e s).matᴴ * (aliceThird e s).mat = 1 :=
  ColumnMonomial.unitary_of _ Function.injective_id fun _ => norm_stdAddChar _

theorem bobAmplitude_orthogonal (t t' : ZMod n) :
    ∑ s, star (bobAmplitude n s t) * bobAmplitude n s t' = if t = t' then 1 else 0 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hsq : (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ = (n : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hn.le]
  have e : ∀ s : ZMod n, star (bobAmplitude n s t) * bobAmplitude n s t' =
      (((n : ℝ)⁻¹ : ℝ) : ℂ) * ZMod.stdAddChar (s * (t - t')) := by
    intro s
    rw [bobAmplitude, bobAmplitude, star_scale_mul, hsq]
    congr 2
    ring
  rw [Finset.sum_congr rfl fun s _ => e s, ← Finset.mul_sum, sum_stdAddChar_mul]
  by_cases h : t = t'
  · rw [ite_eq_left (sub_eq_zero.mpr h), ite_eq_left h]
    push_cast
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n))
  · rw [ite_eq_right (fun h' => h (sub_eq_zero.mp h')), ite_eq_right h, mul_zero]

omit [Fintype J] [DecidableEq J] [DecidableEq B] in
theorem bobSecond_gram_apply (V : J → Matrix B B ℂ) (e : J ≃ ZMod n) (r s : ZMod n)
    (w w' : B) (u u' : ZMod n) :
    ((bobSecond V e r s)ᴴ * bobSecond V e r s) (w, u) (w', u') =
      star (bobAmplitude n s (u - r)) * bobAmplitude n s (u' - r) *
        ((V (e.symm (u - r)))ᴴ * V (e.symm (u' - r))) w w' := by
  rw [Matrix.mul_apply (M := (bobSecond V e r s)ᴴ), Fintype.sum_prod_type, Finset.sum_comm,
    Finset.sum_eq_single (0 : ZMod n)]
  · rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [conjTranspose_apply, conjTranspose_apply, bobSecond_apply_zero, bobSecond_apply_zero,
      star_mul']
    ring
  · intro b _ hb
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [conjTranspose_apply, bobSecond_apply_ne V e r s y hb, star_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [Fintype J] [DecidableEq J] in
theorem bobSecond_complete (V : J → Matrix B B ℂ) (e : J ≃ ZMod n)
    (hV1 : ∀ j, (V j)ᴴ * V j = 1) (r : ZMod n) :
    ∑ s, (bobSecond V e r s)ᴴ * bobSecond V e r s = 1 := by
  ext ⟨w, u⟩ ⟨w', u'⟩
  rw [Matrix.sum_apply]
  simp only [bobSecond_gram_apply]
  rw [← Finset.sum_mul, bobAmplitude_orthogonal]
  by_cases hu : u = u'
  · subst hu
    rw [ite_eq_left rfl, one_mul, hV1, Matrix.one_apply, Matrix.one_apply]
    simp only [Prod.mk.injEq, and_true]
  · rw [ite_eq_right (fun h => hu (sub_left_injective h)), zero_mul, Matrix.one_apply, ite_eq_right]
    intro h
    exact hu (congrArg Prod.snd h)

omit [Fintype J] [Fintype B] [DecidableEq B] in
theorem protocol_outcome (V : J → Matrix B B ℂ) (e : J ≃ ZMod n) (ρ : ZMod n × ZMod n) (x : J)
    (y : B) (ξA : J × ZMod n) (ξB : B × ZMod n) :
    (Real.sqrt (Fintype.card (ZMod n)) : ℂ)⁻¹ *
        ∑ u : ZMod n, ((aliceThird e ρ.2).comp (aliceFirst e ρ.1)).mat ξA (x, u) *
          bobSecond V e ρ.1 ρ.2 ξB (y, u) =
      (1 / n : ℂ) * controlledUnitary V (ξA.1, ξB.1) (x, y) *
        (if ξA.2 = 0 ∧ ξB.2 = 0 then 1 else 0) := by
  set q : ℂ := (((Real.sqrt n)⁻¹ : ℝ) : ℂ) with hq
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hs : (Real.sqrt (Fintype.card (ZMod n)) : ℂ)⁻¹ = q := by
    rw [ZMod.card, hq, Complex.ofReal_inv]
  have hqq : q * q = 1 / n := by
    rw [hq, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hn.le]
    push_cast
    ring
  have hA : ∀ u, ((aliceThird e ρ.2).comp (aliceFirst e ρ.1)).mat ξA (x, u) =
      if (x, (0 : ZMod n)) = ξA then
        ZMod.stdAddChar (ρ.2 * e x) * (if u - e x = ρ.1 then 1 else 0) else 0 :=
    fun _ => rfl
  simp only [hA]
  rw [hs, Finset.sum_eq_single (ρ.1 + e x)]
  · rw [ite_eq_left (show ρ.1 + e x - e x = ρ.1 by ring), mul_one]
    have hB : bobSecond V e ρ.1 ρ.2 ξB (y, ρ.1 + e x) =
        if ξB.2 = 0 then bobAmplitude n ρ.2 (e x) * V x ξB.1 y else 0 := by
      obtain ⟨yB, bB⟩ := ξB
      by_cases hb : bB = 0
      · subst hb
        rw [bobSecond_apply_zero, ite_eq_left rfl, show ρ.1 + e x - ρ.1 = e x by ring,
          Equiv.symm_apply_apply]
      · rw [bobSecond_apply_ne V e ρ.1 ρ.2 yB hb, ite_eq_right hb]
    rw [hB]
    by_cases h1 : (x, (0 : ZMod n)) = ξA
    · subst h1
      by_cases h2 : ξB.2 = 0
      · rw [ite_eq_left rfl, ite_eq_left h2,
          ite_eq_left (show (x, (0 : ZMod n)).2 = 0 ∧ ξB.2 = 0 from ⟨rfl, h2⟩),
          controlledUnitary_apply, ite_eq_left rfl, mul_one, bobAmplitude, ← hq]
        have h3 := stdAddChar_neg_mul (ρ.2 * e x)
        linear_combination (q * q * V x ξB.1 y) * h3 + V x ξB.1 y * hqq
      · rw [ite_eq_left rfl, ite_eq_right h2,
          ite_eq_right (show ¬((x, (0 : ZMod n)).2 = 0 ∧ ξB.2 = 0) from fun h => h2 h.2)]
        ring
    · rw [ite_eq_right h1]
      by_cases h3 : ξA.2 = 0 ∧ ξB.2 = 0
      · have h4 : ξA.1 ≠ x := fun h => h1 (Prod.ext h.symm h3.1.symm)
        rw [ite_eq_left h3, controlledUnitary_apply, ite_eq_right h4]
        ring
      · rw [ite_eq_right h3]
        ring
  · intro u _ hu
    rw [ite_eq_right (show ¬(u - e x = ρ.1) from fun h' => hu (by rw [← h']; ring)), mul_zero,
      ite_self,
      zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem controlled_upper [Nonempty J] (V : J → Matrix B B ℂ) (hV1 : ∀ j, (V j)ᴴ * V j = 1) :
    ∃ (m : ℕ) (c : Fin m → ℝ) (Λ : Fin m → Op (J × B)),
      (∀ t, IsLOCCChannel (Λ t)) ∧
      (∀ X, controlledUnitary V * X * (controlledUnitary V)ᴴ = ∑ t, (c t : ℂ) • Λ t X) ∧
      ∑ t, |c t| = 2 * (Fintype.card J : ℝ) - 1 := by
  have : NeZero (Fintype.card J) := ⟨Fintype.card_ne_zero⟩
  set N := Fintype.card J with hN
  let e : J ≃ ZMod N := Fintype.equivOfCardEq (ZMod.card N).symm
  obtain ⟨Λ, hΛ, hK⟩ := isLOCC_threeRound (fun r => (aliceFirst e r).mat)
    (fun r s => bobSecond V e r s) (fun s => (aliceThird e s).mat) (aliceFirst_complete e)
    (bobSecond_complete V e hV1) (aliceThird_unitary e)
  have hK' : ∀ X, Λ X = ∑ ρ : ZMod N × ZMod N,
      Ad (((aliceThird e ρ.2).comp (aliceFirst e ρ.1)).mat ⊗ₖ bobSecond V e ρ.1 ρ.2) X := by
    intro X
    rw [hK]
    simp only [ColumnMonomial.mat_comp]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hc : ∑ _ρ : ZMod N × ZMod N, ‖(1 / N : ℂ)‖ ^ 2 = 1 := by
    have h1 : ‖(1 / N : ℂ)‖ = 1 / N := by
      rw [norm_div, norm_one, Complex.norm_natCast]
    rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
    push_cast
    field_simp
  obtain ⟨m, c, Λ', hΛ', hdec, hsum⟩ := resource_decomposition Λ hΛ
    (fun ρ : ZMod N × ZMod N => ((aliceThird e ρ.2).comp (aliceFirst e ρ.1)).mat)
    (fun ρ => bobSecond V e ρ.1 ρ.2) hK' id id Function.injective_id Function.injective_id 0 0
    (controlledUnitary V) (fun _ => 1 / N) hc
    (fun ρ x y ξA ξB => protocol_outcome V e ρ x y ξA ξB)
  refine ⟨m, c, Λ', hΛ', hdec, ?_⟩
  rw [hsum, ZMod.card]

end

end B0149
