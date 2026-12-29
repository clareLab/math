module

public import B0184.Lists.Flags
public import B0184.Lists.SphereBound

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

namespace PositionLists

variable {m : ℕ} (g : PositionLists m) {p : ℝ}

def label (L : g.Ω → ℕ) (z : g.Sample) : ℕ := if z.1 then L z.2.2.1 + 1 else 0

def bits (s : ℕ → Finset (Fin m)) (a : ℕ) (x : Bits m) :=
  if a = 0 then x else outside x (s (a - 1))

def record (L : g.Ω → ℕ) (s : ℕ → Finset (Fin m)) (z : g.Sample) : ℕ :=
  Nat.pair (g.label L z) (code (bits s (g.label L z) (g.u z)))

theorem record_on (L : g.Ω → ℕ) (s : ℕ → Finset (Fin m)) (b : Bool) (z : g.Ω × Bits m) :
    g.record L s (true, b, z) =
      Nat.pair (L z.1 + 1) (code (outside z.2 (s (L z.1)))) := by
  simp [record, label, bits, u]

theorem record_off (L : g.Ω → ℕ) (s : ℕ → Finset (Fin m)) (b : Bool) (z : g.Ω × Bits m) :
    g.record L s (false, b, z) = Nat.pair 0 (code z.2) := rfl

theorem entropy_label (hp : p ∈ Set.Icc (0 : ℝ) 1) (L : g.Ω → ℕ) :
    entropy (g.flagWeight p) (g.label L) = binEntropy p + p * entropy g.μ L := by
  have ht := isLaw_parityWeight g true
  have hf := isLaw_parityWeight g false
  rw [flagWeight, entropy_binaryMix hp (isLaw_binaryMix hp ht hf)
    (isLaw_binaryMix hp hf hf) _ (fun a b => by simp [label])]
  simp only [label, ite_true, Bool.false_eq_true, ite_false,
    entropy_const (isLaw_binaryMix hp hf hf), mul_zero, add_zero]
  rw [entropy_congr (isLaw_binaryMix hp ht hf).1 (g := fun z => L z.2.1)
    (fun _ _ _ _ => by simp)]
  congr 2
  apply entropy_eq_of_law_eq (isLaw_binaryMix hp ht hf).1 g.isLaw.1
  intro a
  rw [law_binaryMix, parityWeight_true, parityWeight_false,
    law_kernelWeight_fst isLaw_directedKernel L,
    law_kernelWeight_fst isLaw_uniformKernel L]
  ring

theorem entropy_string_record_le (hp : p ∈ Set.Icc (0 : ℝ) 1) (L : g.Ω → ℕ)
    (s : ℕ → Finset (Fin m)) (f : g.Sample → Bits m)
    (hf : ∀ z, 0 < g.flagWeight p z →
      bits s (g.label L z) (g.u z) = bits s (g.label L z) (f z)) :
    entropy (g.flagWeight p) (fun z => (f z, g.record L s z)) ≤
      m * log 2 + (binEntropy p + p * entropy g.μ L) := by
  have hw := g.isLaw_flagWeight hp
  have he := entropy_le_log_fintype hw f
  rw [card_bits, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at he
  rw [← g.entropy_label hp L]
  refine le_trans (entropy_congr hw.1 (g := fun z => (f z, g.label L z)) ?_).le
    ((entropy_pair_le hw f _).trans (add_le_add_left he _))
  intro z w hz hw'
  simp only [record, hf z hz, hf w hw', Prod.mk.injEq, Nat.pair_eq_pair]
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  · rintro ⟨a, b⟩
    rw [a, b]
    exact ⟨rfl, rfl, rfl⟩

theorem entropy_v_record_le (hp : p ∈ Set.Icc (0 : ℝ) 1) (L : g.Ω → ℕ)
    (s : ℕ → Finset (Fin m)) (hs : ∀ ω, 0 < g.μ ω → g.S ω ∈ s (L ω)) :
    entropy (g.flagWeight p) (fun z => (g.v z, g.record L s z)) ≤
      m * log 2 + (binEntropy p + p * entropy g.μ L) := by
  apply g.entropy_string_record_le hp
  rintro ⟨_ | _, _ | _, z⟩ hz
  · rfl
  · rfl
  · rfl
  have hz' : 0 < parityWeight g true z := by
    change 0 < p * (p * parityWeight g true z) at hz
    exact pos_of_mul_pos_right (pos_of_mul_pos_right hz hp.1) hp.1
  simp [v, directed, label, bits, u, outside_flipAt _ (hs _ (pos_of_parityWeight g hz'))]

theorem entropy_strings_record (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (L : g.Ω → ℕ) (s : ℕ → Finset (Fin m)) :
    entropy (g.flagWeight p) (fun z => (g.u z, g.v z, g.record L s z)) =
      binEntropy p + p * binEntropy p + m * log 2 +
        p * (1 - p) * entropy g.μ L +
        p ^ 2 * (entropy g.μ (fun ω => (g.S ω, L ω)) - log 2) := by
  have ht := isLaw_parityWeight g true
  have hf := isLaw_parityWeight g false
  let f := fun z => (g.u z, g.v z, g.record L s z)
  have he : ∀ a b, f (true, a) ≠ f (false, b) := by
    rintro ⟨b, z⟩ ⟨c, w⟩ e
    have := (Prod.mk.inj (Prod.mk.inj e).2).2
    simp [record_on, record_off, Nat.pair_eq_pair] at this
  have hn : ∀ a b, f (true, true, a) ≠ f (true, false, b) := by
    intro a b e
    have e' : flipAt a.2 (g.S a.1) = a.2 :=
      (Prod.mk.inj (Prod.mk.inj e).2).1.trans (Prod.mk.inj e).1.symm
    have := congrFun e' (g.S a.1)
    simp [flipAt_same] at this
  have e0 : entropy (parityWeight g false) (fun z => f (false, false, z)) = m * log 2 := by
    rw [← g.entropy_uniform_string]
    exact entropy_congr hf.1 fun _ _ _ _ => by
      simp [f, u, v, directed, record_off, Nat.pair_eq_pair, code_injective.eq_iff]
  have e1 : entropy (parityWeight g false) (fun z => f (true, false, z)) =
      entropy g.μ L + m * log 2 := by
    rw [← entropy_parity_pair_false g L]
    apply entropy_congr hf.1
    intro z w _ _
    simp only [f, v, directed, Bool.true_and, Bool.false_eq_true, ite_false, u, record_on,
      Prod.mk.injEq, Nat.pair_eq_pair, Nat.add_right_cancel_iff]
    constructor
    · exact fun h => ⟨h.2.2.1, h.1⟩
    · rintro ⟨a, b⟩
      simp [a, b]
  have e2 : entropy (parityWeight g true) (fun z => f (true, true, z)) =
      entropy g.μ (fun ω => (g.S ω, L ω)) + (m - 1 : ℝ) * log 2 := by
    rw [← entropy_parity_pair_true g (fun ω => (g.S ω, L ω))
      (fun _ _ _ _ h => (Prod.mk.inj h).1)]
    apply entropy_congr ht.1
    intro z w _ _
    simp only [f, v, directed, Bool.true_and, ite_true, u, record_on, Prod.mk.injEq,
      Nat.pair_eq_pair, Nat.add_right_cancel_iff]
    constructor
    · rintro ⟨a, b, c, _⟩
      rw [a] at b
      exact ⟨⟨eq_of_flipAt_eq b, c⟩, a⟩
    · rintro ⟨⟨a, b⟩, c⟩
      simp [a, b, c]
  change entropy (g.flagWeight p) f = _
  rw [flagWeight, entropy_binaryMix hp (isLaw_binaryMix hp ht hf)
    (isLaw_binaryMix hp hf hf) f he, entropy_binaryMix hp ht hf _ hn,
    entropy_binaryMix_same hp hf _ (fun _ => rfl), e0, e1, e2]
  ring

end PositionLists

end B0184
