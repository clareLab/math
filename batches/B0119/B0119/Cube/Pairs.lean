module

public import B0119.Cube.Degree
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

namespace B0119

open Finset Function B0058 B0063

def Pairs : ℕ → Type
  | 0 => Empty
  | m + 1 => Fin 2 ⊕ Pairs m

instance instFintypePairs : (m : ℕ) → Fintype (Pairs m)
  | 0 => inferInstanceAs (Fintype Empty)
  | m + 1 => letI := instFintypePairs m; inferInstanceAs (Fintype (Fin 2 ⊕ Pairs m))

instance instDecidableEqPairs : (m : ℕ) → DecidableEq (Pairs m)
  | 0 => inferInstanceAs (DecidableEq Empty)
  | m + 1 => letI := instDecidableEqPairs m; inferInstanceAs (DecidableEq (Fin 2 ⊕ Pairs m))

instance instIsEmptyPairsZero : IsEmpty (Pairs 0) :=
  inferInstanceAs (IsEmpty Empty)

def pairSum : (m : ℕ) → (Pairs m → Fin 2) → ℕ
  | 0, _ => 0
  | m + 1, v => (v (Sum.inl 0) : ℕ) * (v (Sum.inl 1) : ℕ) + pairSum m (fun x => v (Sum.inr x))

theorem card_pairs (m : ℕ) : Fintype.card (Pairs m) = 2 * m := by
  induction m with
  | zero => exact Fintype.card_eq_zero
  | succ m ih =>
    show Fintype.card (Fin 2 ⊕ Pairs m) = 2 * (m + 1)
    rw [Fintype.card_sum, Fintype.card_fin, ih]
    ring

theorem mobius_pairSum {A : Type*} [AddCommGroup A] (m : ℕ) (Φ : ℕ → A) (s : ℕ) :
    mobius (fun v : Pairs m → Fin 2 => Φ (s + pairSum m v)) univ = (fwdDiff 1)^[m] Φ s := by
  induction m generalizing Φ s with
  | zero =>
    rw [mobius_univ_eq_sum, Fintype.sum_eq_single (fun _ => 0)
      (fun v hv => absurd (funext fun x => isEmptyElim x) hv)]
    simp [vertexSign, pairSum]
  | succ m ih =>
    refine ((?_ : _ = _).trans (mobius_univ_ite_inl (α := Fin 2)
      (fun y => Φ (s + 1 + pairSum m y)) (fun y => Φ (s + pairSum m y)))).trans ?_
    · show mobius (fun v : Fin 2 ⊕ Pairs m → Fin 2 => Φ (s + pairSum (m + 1) v)) univ = _
      congr 1
      funext v
      show Φ (s + ((v (Sum.inl 0) : ℕ) * (v (Sum.inl 1) : ℕ) +
        pairSum m (fun x => v (Sum.inr x)))) = _
      by_cases h : ∀ a, v (Sum.inl a) = 1
      · rw [ite_eq_left h, h 0, h 1]
        simp [add_assoc]
      · rw [ite_eq_right h]
        rw [Fin.forall_fin_two] at h
        rcases fin_two_cases (v (Sum.inl 0)) with h0 | h0
        · rw [h0]
          simp
        · rcases fin_two_cases (v (Sum.inl 1)) with h1 | h1
          · rw [h1]
            simp
          · exact absurd ⟨h0, h1⟩ h
    · rw [Function.iterate_succ_apply, ← ih]
      congr 1
      funext y
      simp only [fwdDiff]
      rw [add_right_comm]

theorem mobius_pairSum_zero {A : Type*} [AddCommGroup A] (m : ℕ) (Φ : ℕ → A) :
    mobius (fun v : Pairs m → Fin 2 => Φ (pairSum m v)) univ = (fwdDiff 1)^[m] Φ 0 := by
  simpa only [zero_add] using mobius_pairSum m Φ 0

theorem fwdDiff_iter_prime_apply_zero {p : ℕ} [hp : Fact p.Prime] (Φ : ℕ → ZMod p) :
    (fwdDiff 1)^[p] Φ 0 = Φ p - Φ 0 := by
  rw [fwdDiff_iter_eq_sum_shift, Finset.sum_range_succ, Finset.sum_eq_single 0]
  · simp [ZMod.pow_card]
    ring
  · intro k hk hk0
    have hkp := Finset.mem_range.1 hk
    have hc : ((p.choose k : ℕ) : ZMod p) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact hp.out.dvd_choose_self hk0 hkp
    rw [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, hc, mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_range.2 hp.out.pos) h

end B0119
