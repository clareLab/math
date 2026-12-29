module

public import B0184.Lists.Block
public import B0184.Finite.Binary

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

namespace PositionLists

variable {m : ℕ} (g : PositionLists m) {p : ℝ}

abbrev Sample := Bool × Bool × g.Ω × Bits m

def flagWeight (p : ℝ) : g.Sample → ℝ :=
  binaryMix p (binaryMix p (parityWeight g true) (parityWeight g false))
    (binaryMix p (parityWeight g false) (parityWeight g false))

theorem isLaw_flagWeight (hp : p ∈ Set.Icc (0 : ℝ) 1) : IsLaw (g.flagWeight p) :=
  isLaw_binaryMix hp (isLaw_binaryMix hp (isLaw_parityWeight g _) (isLaw_parityWeight g _))
    (isLaw_binaryMix hp (isLaw_parityWeight g _) (isLaw_parityWeight g _))

def exchange : g.Sample ≃ g.Sample where
  toFun z := (z.2.1, z.1, z.2.2)
  invFun z := (z.2.1, z.1, z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem entropy_exchange {α : Type} (hp : p ∈ Set.Icc (0 : ℝ) 1) (f : g.Sample → α) :
    entropy (g.flagWeight p) f = entropy (g.flagWeight p) (fun z => f (g.exchange z)) := by
  have e : (fun z => g.flagWeight p (g.exchange z)) = g.flagWeight p := by
    funext z
    rcases z with ⟨_ | _, _ | _, z⟩ <;> simp [flagWeight, binaryMix, exchange] <;> ring
  have h := entropy_equiv (g.isLaw_flagWeight hp).1 g.exchange f
  rw [e] at h
  exact h

def directed (z : g.Sample) := z.1 && z.2.1

def u (z : g.Sample) : Bits m := z.2.2.2

def v (z : g.Sample) : Bits m :=
  if g.directed z then flipAt (g.u z) (g.S z.2.2.1) else g.u z

theorem v_exchange (z : g.Sample) : g.v (g.exchange z) = g.v z := by
  simp [exchange, v, directed, u, Bool.and_comm]

theorem law_directed {α : Type} (p : ℝ) (f : Bool × g.Ω × Bits m → α) (a : α) :
    law (g.flagWeight p) (fun z => f (g.directed z, z.2.2)) a =
      law (binaryMix (p ^ 2) (parityWeight g true) (parityWeight g false)) f a := by
  simp only [flagWeight, law_binaryMix, directed, Bool.true_and, Bool.false_and]
  ring

theorem entropy_directed {α : Type} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (f : Bool × g.Ω × Bits m → α) :
    entropy (g.flagWeight p) (fun z => f (g.directed z, z.2.2)) =
      entropy (binaryMix (p ^ 2) (parityWeight g true) (parityWeight g false)) f := by
  have hp2 : p ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨sq_nonneg _, pow_le_one₀ hp.1 hp.2⟩
  exact entropy_eq_of_law_eq (g.isLaw_flagWeight hp).1
    (isLaw_binaryMix hp2 (isLaw_parityWeight g _) (isLaw_parityWeight g _)).1 _ _
    (g.law_directed p f)

theorem entropy_uniform_string :
    entropy (parityWeight g false) Prod.snd = m * log 2 := by
  have e := entropy_parity_pair_false g (fun _ => ())
  rw [entropy_const g.isLaw, zero_add] at e
  rw [← e]
  exact entropy_congr (isLaw_parityWeight g false).1 fun _ _ _ _ => by simp

theorem entropy_pair_strings (hp : p ∈ Set.Icc (0 : ℝ) 1) (hm : 0 < m) :
    entropy (g.flagWeight p) (fun z => (g.u z, g.v z)) =
      binEntropy (p ^ 2) + m * log 2 + p ^ 2 * (log m - log 2) := by
  let f : Bool × g.Ω × Bits m → Bits m × Bits m :=
    fun z => (z.2.2, if z.1 then flipAt z.2.2 (g.S z.2.1) else z.2.2)
  have hf : ∀ a b, f (true, a) ≠ f (false, b) := by
    intro a b e
    simp only [f, ite_true, Bool.false_eq_true, ite_false, Prod.mk.injEq] at e
    have h := congrFun (e.2.trans e.1.symm) (g.S a.1)
    simp [flipAt_same] at h
  have hp2 : p ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨sq_nonneg _, pow_le_one₀ hp.1 hp.2⟩
  change entropy (g.flagWeight p) (fun z => f (g.directed z, z.2.2)) = _
  rw [g.entropy_directed hp f, entropy_binaryMix hp2 (isLaw_parityWeight g _)
    (isLaw_parityWeight g _) f hf]
  simp only [f, ite_true, Bool.false_eq_true, ite_false]
  rw [entropy_parity_UV, entropy_parity_pair_true g g.S (fun _ _ _ _ h => h),
    entropy_uniform_fin hm g.uniform,
    entropy_congr (isLaw_parityWeight g false).1 (g := Prod.snd) (fun _ _ _ _ => by simp),
    g.entropy_uniform_string]
  ring

theorem entropy_strings_ge (hp : p ∈ Set.Icc (0 : ℝ) 1) (hm : 0 < m) :
    2 * ((m : ℝ) * log 2 - p ^ 2 * log 2) ≤
      entropy (g.flagWeight p) g.u + entropy (g.flagWeight p) g.v := by
  let f : Bool × g.Ω × Bits m → Bits m :=
    fun z => if z.1 then flipAt z.2.2 (g.S z.2.1) else z.2.2
  have hp2 : p ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨sq_nonneg _, pow_le_one₀ hp.1 hp.2⟩
  have h := isLaw_parityWeight g true
  have h' := isLaw_parityWeight g false
  have hu := entropy_binaryMix_ge hp2 h h' (fun z => z.2.2)
  have hv := entropy_binaryMix_ge hp2 h h' f
  rw [← g.entropy_directed hp f] at hv
  rw [← g.entropy_directed hp (fun z => z.2.2)] at hu
  have hsu := entropy_pair_le h (fun z => g.S z.1) (fun z => z.2)
  have hsv := entropy_pair_le h (fun z => g.S z.1) (fun z => flipAt z.2 (g.S z.1))
  have he : entropy (parityWeight g true) (fun z => (g.S z.1, flipAt z.2 (g.S z.1))) =
      entropy (parityWeight g true) (fun z => (g.S z.1, z.2)) := by
    apply entropy_congr h.1
    intro z z' _ _
    simp only [Prod.mk.injEq]
    exact and_congr_right fun e => by rw [e, (flipAt_injective _).eq_iff]
  rw [he] at hsv
  rw [entropy_parity_pair_true g g.S (fun _ _ _ _ h => h), entropy_parity_fst g true g.S,
    entropy_uniform_fin hm g.uniform] at hsu hsv
  simp only [f, Bool.false_eq_true, ite_false, ite_true] at hv
  have e : entropy (parityWeight g false) (fun z => z.2) = m * log 2 :=
    g.entropy_uniform_string
  rw [e] at hu hv
  unfold u v
  unfold u
  linarith only [hu, hv, mul_le_mul_of_nonneg_left hsu hp2.1,
    mul_le_mul_of_nonneg_left hsv hp2.1]

end PositionLists

end B0184
